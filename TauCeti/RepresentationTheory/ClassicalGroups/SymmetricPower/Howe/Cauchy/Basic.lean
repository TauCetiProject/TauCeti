/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.TensorProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Antipode
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character

/-!
# The Cauchy decomposition over a field of characteristic zero

Let `k` be a field of characteristic zero. The group `GL_m(k) × GL_n(k)` acts on the degree-`d`
forms in the entries of an `m × n` matrix by `P(Z) ↦ P(gᵀ * Z * h)`
(`TauCeti.rectangularHomogeneousMatrixRep`). This file constructs the **Cauchy decomposition**

`⨁_{μ ⊢ d, ℓ(μ) ≤ min(m, n)} 𝕊^μ(kᵐ) ⊗ 𝕊^μ(kⁿ) ≅ k[Mat_{m × n}]_d`

(`TauCeti.cauchyDecomposition`), an equivalence of representations of `GL_m(k) × GL_n(k)` from
the external tensor products of the Weyl modules (`TauCeti.weylModuleOfShape`) of each shape.
A shape with more than `min m n` rows would contribute a zero summand, since one of its two Weyl
modules vanishes (`TauCeti.weylModuleOfShape_eq_bot_iff`). The map is explicit and defined
over `k` itself: a pair of tensors `v = ⨂ᵢ vᵢ`, `w = ⨂ᵢ wᵢ` of the two Weyl modules, read in
`(kᵐ)^{⊗d}` and `(kⁿ)^{⊗d}`, goes to the form `Z ↦ ∏ᵢ vᵢᵀ Z wᵢ`, extended linearly.

## The argument

The pairing `(⨂ᵢ vᵢ) ⊗ (⨂ᵢ wᵢ) ↦ ∏ᵢ vᵢᵀ Z wᵢ` is `SymmetricPower.tmulTensorPower` followed by the
identification of `Sym^d(kᵐ ⊗ kⁿ)` with the forms. It is onto and equivariant, and it is unchanged
when the same permutation is applied to both tensor factors. So an element `a` of `k[S_d]` moves
across it as its antipode `S(a)`, the linear extension of `σ ↦ σ⁻¹`
(`SymmetricPower.tmulTensorPower_asAlgebraHom_tmul`).

Write `c` for the Young symmetrizer `c_μ` (`Nat.Partition.youngSymmetrizer`), so that the Weyl
module of `μ` is `c (kᵐ)^{⊗d}` (`TauCeti.weylRepOfShapeEquivRange`). Every tensor of `(kᵐ)^{⊗d}` is
a sum of tensors `a · c x` (`Representation.youngSymmetrizerEval_surjective`), and `a` moves to the
second factor. On the first factor `c² = κ c` with `κ = d! / f^μ` a unit, and on the second
`S(c) = S(c) c r` for an element `r` of `k[S_d]`
(`Nat.Partition.exists_antipode_youngSymmetrizer_mul_youngSymmetrizer_mul_eq`). Hence

`κ · ⟨c x, y⟩ = ⟨c x, S(c) y⟩ = ⟨c x, S(c) c r y⟩ = ⟨c c x, c r y⟩`,

so every value of the pairing is a value on a pair of Weyl modules of the same shape: the sum
map out of `⨁_μ c (kᵐ)^{⊗d} ⊗ c (kⁿ)^{⊗d}` is onto. Both sides have the same dimension by the
Cauchy identity for characters, evaluated at the identity
(`TauCeti.char_rectangularHomogeneousMatrixRep_diagGL_eq_sum`), so the map is bijective.

The identity `S(c) = S(c) c r` is checked on the row-superstandard tableau, where `c = a b` is the
product of the row symmetrizer and the column antisymmetrizer: `S(c) = b a`, `a² = |R| a` and
`(b a)² = κ (b a)` give `(b a)(a b) a = |R| κ (b a)`.

## Main definitions

* `TauCeti.cauchyDecomposition`: the Cauchy decomposition of the degree-`d` forms on `m × n`
  matrices, as an equivalence of representations of `GL_m(k) × GL_n(k)`.

## Main results

* `TauCeti.cauchyDecomposition_lof_tmul`: the decomposition on a pair of Weyl module vectors is the
  pairing `SymmetricPower.tmulTensorPower` followed by the identification with forms.
* `TauCeti.cauchyDecomposition_lof_tmul_ne_zero`: the decomposition sends a tensor product of
  nonzero Weyl module vectors to a nonzero form.
* `TauCeti.coe_cauchyDecomposition_lof_tmul_of_eq_tprod`: on a pair of pure tensors `⨂ᵢ xᵢ` and
  `⨂ᵢ yᵢ`, the decomposition is the form `Z ↦ ∏ᵢ xᵢᵀ Z yᵢ`.

## References

* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991),
  Lecture 6.
* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), Lemma 4.4.8.
-/

public section

open Module Representation
open scoped TensorProduct DirectSum

namespace TauCeti

section Cauchy

variable (k : Type*) [Field k] [CharZero k] (m n d : ℕ)

/-- The image `c_μ (kᵐ)^{⊗d}` of the Young symmetrizer of `μ` in the tensor power. -/
private noncomputable abbrev youngSymmetrizerRange (μ : d.Partition) :
    Submodule k (⨂[k]^d (Fin m → k)) :=
  LinearMap.range ((permTensorAction k m d).asAlgebraHom (μ.youngSymmetrizer k))

/-- The image of a Young symmetrizer is a free module. Instance search does not find this through
the additive group of the tensor power, so supply the additive group coming from the field of
scalars, which extends the existing additive monoid structure. -/
private local instance free_youngSymmetrizerRange (μ : d.Partition) :
    Module.Free k (youngSymmetrizerRange k m d μ) :=
  let := Module.addCommMonoidToAddCommGroup k (M := youngSymmetrizerRange k m d μ)
  Module.Free.of_divisionRing k _

/-- The image of a Young symmetrizer is finite-dimensional. -/
private local instance finite_youngSymmetrizerRange (μ : d.Partition) :
    Module.Finite k (youngSymmetrizerRange k m d μ) :=
  Module.Finite.range _

/-- The action of `GL_m(k)` on the image `c_μ (kᵐ)^{⊗d}` of the Young symmetrizer. -/
private noncomputable abbrev youngSymmetrizerRangeRep (μ : d.Partition) :
    Representation k (GL (Fin m) k) (youngSymmetrizerRange k m d μ) :=
  (tensorPowerRep k m d).subrepresentation _ (range_asAlgebraHom_permTensorAction_le_comap k m d _)

/-- The pairing of `(kᵐ)^{⊗d}` and `(kⁿ)^{⊗d}` into `Sym^d(kᵐ ⊗ kⁿ)`, on the sum over the
shapes `μ` of the pairs of images of `c_μ`. -/
private noncomputable def cauchyMap :
    (⨁ μ : d.Partition, youngSymmetrizerRange k m d μ ⊗[k] youngSymmetrizerRange k n d μ) →ₗ[k]
      Sym[k]^d ((Fin m → k) ⊗[k] (Fin n → k)) :=
  DirectSum.toModule k d.Partition _ fun _ =>
    SymmetricPower.tmulTensorPower k (Fin d) (Fin m → k) (Fin n → k) ∘ₗ
      TensorProduct.map (Submodule.subtype _) (Submodule.subtype _)

variable {k m n d}

private theorem cauchyMap_lof_tmul (μ : d.Partition) (v : youngSymmetrizerRange k m d μ)
    (w : youngSymmetrizerRange k n d μ) :
    cauchyMap k m n d (DirectSum.lof k _ _ μ (v ⊗ₜ w)) =
      SymmetricPower.tmulTensorPower k (Fin d) (Fin m → k) (Fin n → k) ((v : _) ⊗ₜ (w : _)) := by
  simp [cauchyMap]

omit [CharZero k] in
/-- `tmulTensorPower_asAlgebraHom_tmul` for the symmetric-group actions on `(kᵐ)^{⊗d}` and
`(kⁿ)^{⊗d}`. -/
private theorem tmulTensorPower_permTensorAction_tmul (a : MonoidAlgebra k (Equiv.Perm (Fin d)))
    (x : ⨂[k]^d (Fin m → k)) (y : ⨂[k]^d (Fin n → k)) :
    SymmetricPower.tmulTensorPower k (Fin d) (Fin m → k) (Fin n → k)
        ((permTensorAction k m d).asAlgebraHom a x ⊗ₜ y) =
      SymmetricPower.tmulTensorPower k (Fin d) (Fin m → k) (Fin n → k)
        (x ⊗ₜ (permTensorAction k n d).asAlgebraHom (HopfAlgebra.antipode k a) y) := by
  rw [permTensorAction_def, permTensorAction_def]
  exact SymmetricPower.tmulTensorPower_asAlgebraHom_tmul a x y

/-- The pairing of a vector of `c_μ (kᵐ)^{⊗d}` with any vector of `(kⁿ)^{⊗d}` is a value of the
pairing on `c_μ (kᵐ)^{⊗d} ⊗ c_μ (kⁿ)^{⊗d}`. -/
private theorem tmulTensorPower_youngSymmetrizer_tmul_mem_range (μ : d.Partition)
    (x : ⨂[k]^d (Fin m → k)) (y : ⨂[k]^d (Fin n → k)) :
    SymmetricPower.tmulTensorPower k (Fin d) (Fin m → k) (Fin n → k)
        ((permTensorAction k m d).asAlgebraHom (μ.youngSymmetrizer k) x ⊗ₜ y) ∈
      LinearMap.range (cauchyMap k m n d) := by
  set P := SymmetricPower.tmulTensorPower k (Fin d) (Fin m → k) (Fin n → k)
  set c := μ.youngSymmetrizer k
  set Am := (permTensorAction k m d).asAlgebraHom
  set An := (permTensorAction k n d).asAlgebraHom
  obtain ⟨r, hr⟩ := μ.exists_antipode_youngSymmetrizer_mul_youngSymmetrizer_mul_eq k
  have hκ := μ.isUnit_algebraMap_factorial_div_finrank_spechtModule k
  -- `⟨c c x, c r y⟩ = ⟨c x, S(c) c r y⟩`: move one `c` to the second factor.
  have h₁ : P (Am c (Am c x) ⊗ₜ An c (An r y)) =
      P (Am c x ⊗ₜ An (HopfAlgebra.antipode k c * c * r) y) := by
    rw [tmulTensorPower_permTensorAction_tmul, map_mul, map_mul, mul_apply_eq_comp,
      mul_apply_eq_comp]
  -- `⟨c x, S(c) c r y⟩ = ⟨c x, S(c) y⟩`.
  have h₂ : P (Am c x ⊗ₜ An (HopfAlgebra.antipode k c * c * r) y) =
      P (Am c x ⊗ₜ An (HopfAlgebra.antipode k c) y) := by
    rw [hr]
  -- `⟨c x, S(c) y⟩ = ⟨c c x, y⟩ = κ ⟨c x, y⟩`: move `c` back and use `c² = κ c`.
  have h₃ : P (Am c x ⊗ₜ An (HopfAlgebra.antipode k c) y) =
      algebraMap ℚ k ((d.factorial : ℚ) / finrank ℚ (spechtModule (R := ℚ) μ)) •
        P (Am c x ⊗ₜ y) := by
    rw [← tmulTensorPower_permTensorAction_tmul, ← mul_apply_eq_comp, ← map_mul,
      μ.youngSymmetrizer_mul_self k]
    simp only [map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul', P, Am, c]
  rw [← Submodule.smul_mem_iff _ hκ.ne_zero, ← h₃, ← h₂, ← h₁]
  exact ⟨DirectSum.lof k _ _ μ (⟨_, LinearMap.mem_range_self _ _⟩ ⊗ₜ
    ⟨_, LinearMap.mem_range_self _ _⟩), cauchyMap_lof_tmul _ _ _⟩

/-- The pairing restricted to the pairs of images of the Young symmetrizers is onto. -/
private theorem cauchyMap_surjective : Function.Surjective (cauchyMap k m n d) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro z -
  obtain ⟨t, rfl⟩ := SymmetricPower.tmulTensorPower_surjective z
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add]; exact add_mem hs ht
  | tmul x y =>
    obtain ⟨s, rfl⟩ := (permTensorAction k m d).youngSymmetrizerEval_surjective x
    induction s using DirectSum.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, TensorProduct.add_tmul, map_add]; exact add_mem hs ht
    | of μ s =>
      induction s using TensorProduct.inductionOn with
      | add s t hs ht =>
        rw [map_add, map_add, TensorProduct.add_tmul, map_add]; exact add_mem hs ht
      | tmul a w =>
        obtain ⟨_, x, rfl⟩ := w
        rw [← DirectSum.lof_eq_of k, Representation.youngSymmetrizerEval_lof_tmul,
          tmulTensorPower_permTensorAction_tmul]
        exact tmulTensorPower_youngSymmetrizer_tmul_mem_range μ x _

variable (k m n d)

/-- A shape with more than `min m n` rows has a zero Weyl module on `kᵐ` or on `kⁿ`. -/
private theorem weylModuleOfShape_eq_bot_or_eq_bot {μ : d.Partition}
    (hμ : ¬μ.parts.card ≤ min m n) :
    weylModuleOfShape k m (YoungDiagram.ofPartition μ) = ⊥ ∨
      weylModuleOfShape k n (YoungDiagram.ofPartition μ) = ⊥ := by
  simp_rw [weylModuleOfShape_eq_bot_iff, YoungDiagram.colLen_zero_ofPartition]
  exact min_lt_iff.mp (not_le.mp hμ)

/-- A summand whose shape has more than `min m n` rows is zero, since one of its two Weyl modules
is. -/
private theorem subsingleton_weylModuleOfShape_tensorProduct {μ : d.Partition}
    (hμ : ¬μ.parts.card ≤ min m n) :
    Subsingleton ((weylModuleOfShape k m (YoungDiagram.ofPartition μ)).toSubmodule ⊗[k]
      (weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule) := by
  rcases weylModuleOfShape_eq_bot_or_eq_bot k m n d hμ with h | h <;>
    rw [h, Subrepresentation.toSubmodule_bot] <;> infer_instance

/-- **The Cauchy dimension count**: `dim k[Mat_{m × n}]_d = ∑_{μ ⊢ d} dim 𝕊^μ(kᵐ) dim 𝕊^μ(kⁿ)`. -/
private theorem finrank_cauchySource :
    finrank k
        (⨁ μ : d.Partition, youngSymmetrizerRange k m d μ ⊗[k] youngSymmetrizerRange k n d μ) =
      finrank k (Sym[k]^d ((Fin m → k) ⊗[k] (Fin n → k))) := by
  have hweyl (m : ℕ) (μ : d.Partition) : finrank k (youngSymmetrizerRange k m d μ) =
      finrank k (weylModuleOfShape k m (YoungDiagram.ofPartition μ)).toSubmodule :=
    (weylRepOfShapeEquivRange k m d μ).toLinearEquiv.finrank_eq.symm
  have hzero (μ : d.Partition) (hμ : ¬μ.parts.card ≤ min m n) :
      finrank k (weylModuleOfShape k m (YoungDiagram.ofPartition μ)).toSubmodule *
        finrank k (weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule = 0 := by
    rcases weylModuleOfShape_eq_bot_or_eq_bot k m n d hμ with h | h <;>
      simp [h, Subrepresentation.toSubmodule_bot]
  have hchar := char_rectangularHomogeneousMatrixRep_diagGL_eq_sum (k := k) (m := m) (n := n) d 1 1
  rw [_root_.map_one, _root_.map_one, Prod.mk_one_one, char_one] at hchar
  simp_rw [_root_.FDRep.char_one] at hchar
  rw [(symmetricPowerExternalTensorStdEquivMatrixForms k m n d).toLinearEquiv.finrank_eq,
    finrank_directSum]
  simp_rw [Module.finrank_tensorProduct, hweyl]
  have hsum : ∑ μ : {μ : d.Partition // ¬μ.parts.card ≤ min m n},
      finrank k (weylModuleOfShape k m (YoungDiagram.ofPartition μ.val)).toSubmodule *
        finrank k (weylModuleOfShape k n (YoungDiagram.ofPartition μ.val)).toSubmodule = 0 :=
    Finset.sum_eq_zero fun μ _ => hzero _ μ.property
  apply Nat.cast_injective (R := k)
  rw [hchar, ← Fintype.sum_subtype_add_sum_subtype (fun μ : d.Partition =>
    μ.parts.card ≤ min m n), hsum, add_zero]
  push_cast
  -- The two sides differ only in reading the Weyl modules through the underlying modules of
  -- their `FDRep`s, which is definitional.
  rfl

/-- The pairing of the images of the Young symmetrizers is a linear equivalence onto
`Sym^d(kᵐ ⊗ kⁿ)`. -/
private noncomputable def cauchyLinearEquiv :
    (⨁ μ : d.Partition, youngSymmetrizerRange k m d μ ⊗[k] youngSymmetrizerRange k n d μ) ≃ₗ[k]
      Sym[k]^d ((Fin m → k) ⊗[k] (Fin n → k)) :=
  LinearEquiv.ofBijective (cauchyMap k m n d) <| by
    refine ⟨?_, cauchyMap_surjective⟩
    -- Rank-nullity needs additive group structures on the source and the target; supply the ones
    -- coming from the field of scalars, which extend the existing additive monoid structures.
    let := Module.addCommMonoidToAddCommGroup k (M := ⨁ μ : d.Partition,
      youngSymmetrizerRange k m d μ ⊗[k] youngSymmetrizerRange k n d μ)
    let := Module.addCommMonoidToAddCommGroup k (M := Sym[k]^d ((Fin m → k) ⊗[k] (Fin n → k)))
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := cauchyMap k m n d)
      (finrank_cauchySource k m n d)).mpr cauchyMap_surjective

private theorem cauchyLinearEquiv_apply
    (x : ⨁ μ : d.Partition, youngSymmetrizerRange k m d μ ⊗[k] youngSymmetrizerRange k n d μ) :
    cauchyLinearEquiv k m n d x = cauchyMap k m n d x :=
  LinearEquiv.ofBijective_apply _ _

/-- The pairing of the images of the Young symmetrizers intertwines the actions of
`GL_m(k) × GL_n(k)`. -/
private theorem cauchyLinearEquiv_comp (g : GL (Fin m) k × GL (Fin n) k) :
    (cauchyLinearEquiv k m n d).toLinearMap ∘ₗ
        Representation.directSum (fun μ : d.Partition =>
          (youngSymmetrizerRangeRep k m d μ).externalTensor (youngSymmetrizerRangeRep k n d μ)) g =
      ((stdRep k m).externalTensor (stdRep k n)).symmetricPower d g ∘ₗ
        (cauchyLinearEquiv k m n d).toLinearMap := by
  refine DirectSum.linearMap_ext k fun μ => TensorProduct.ext' fun v w => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cauchyLinearEquiv_apply,
    Representation.directSum_apply, DirectSum.lmap_lof, externalTensor_apply,
    subrepresentation_apply, tensorPowerRep, tensorPower_apply, symmetricPower_apply]
  rw [TensorProduct.map_tmul, cauchyMap_lof_tmul, cauchyMap_lof_tmul,
    LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply]
  exact SymmetricPower.tmulTensorPower_map_tmul_map _ _ _ _

/-- The Cauchy decomposition with every partition of `d` as an index, the summands of the shapes
with more than `min m n` rows being zero. -/
private noncomputable def cauchyDecompositionAll :
    (Representation.directSum fun μ : d.Partition =>
      (weylRepOfShape k m (YoungDiagram.ofPartition μ)).externalTensor
        (weylRepOfShape k n (YoungDiagram.ofPartition μ))).Equiv
      (rectangularHomogeneousMatrixRep (m := Fin m) (n := Fin n) (R := k) d) :=
  ((directSumEquivCongr fun μ => (weylRepOfShapeEquivRange k m d μ).externalTensor
      (weylRepOfShapeEquivRange k n d μ)).trans
    (.mk (cauchyLinearEquiv k m n d) (cauchyLinearEquiv_comp k m n d))).trans
    (symmetricPowerExternalTensorStdEquivMatrixForms k m n d)

/-- **The Cauchy decomposition.** Over a field `k` of characteristic zero, the degree-`d` forms
in the entries of an `m × n` matrix, with `GL_m(k) × GL_n(k)` acting by `P(Z) ↦ P(gᵀ * Z * h)`,
are the direct sum over the partitions `μ` of `d` with at most `min m n` rows of the external
tensor products `𝕊^μ(kᵐ) ⊗ 𝕊^μ(kⁿ)` of the Weyl modules of shape `μ`.

The map sends `v ⊗ w` in the summand of `μ`, with `v = ⨂ᵢ vᵢ` and `w = ⨂ᵢ wᵢ` read in the
tensor powers, to the form `Z ↦ ∏ᵢ vᵢᵀ Z wᵢ` (`TauCeti.cauchyDecomposition_lof_tmul`,
`TauCeti.coe_cauchyDecomposition_lof_tmul_of_eq_tprod`). -/
noncomputable def cauchyDecomposition :
    (Representation.directSum fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} =>
      (weylRepOfShape k m (YoungDiagram.ofPartition μ.val)).externalTensor
        (weylRepOfShape k n (YoungDiagram.ofPartition μ.val))).Equiv
      (rectangularHomogeneousMatrixRep (m := Fin m) (n := Fin n) (R := k) d) :=
  (Representation.Equiv.mk (DirectSum.restrictSubtypeLinearEquiv (R := k)
      (fun μ : d.Partition => (weylModuleOfShape k m (YoungDiagram.ofPartition μ)).toSubmodule ⊗[k]
        (weylModuleOfShape k n (YoungDiagram.ofPartition μ)).toSubmodule)
      (fun μ => μ.parts.card ≤ min m n)
      fun _ hμ => subsingleton_weylModuleOfShape_tensorProduct k m n d hμ).symm
    fun g => DirectSum.linearMap_ext k fun μ => LinearMap.ext fun x => by
      simp [Representation.directSum_apply]).trans
    (cauchyDecompositionAll k m n d)

/-- The Cauchy decomposition pairs the factors of the two Weyl module vectors, read in the tensor
powers, and identifies the resulting symmetric tensor with a form. -/
@[simp]
theorem cauchyDecomposition_lof_tmul (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (v : (weylModuleOfShape k m (YoungDiagram.ofPartition μ.val)).toSubmodule)
    (w : (weylModuleOfShape k n (YoungDiagram.ofPartition μ.val)).toSubmodule) :
    cauchyDecomposition k m n d (DirectSum.lof k _ _ μ (v ⊗ₜ w)) =
      symmetricPowerExternalTensorStdEquivMatrixForms k m n d
        (SymmetricPower.tmulTensorPower k (Fin d) (Fin m → k) (Fin n → k)
          (PiTensorProduct.reindex k (fun _ => Fin m → k)
              (finCongr (YoungDiagram.card_ofPartition μ.val)) v ⊗ₜ
            PiTensorProduct.reindex k (fun _ => Fin n → k)
              (finCongr (YoungDiagram.card_ofPartition μ.val)) w)) := by
  simp [cauchyDecomposition, cauchyDecompositionAll, cauchyLinearEquiv_apply, cauchyMap_lof_tmul]

variable {k m n d} in
/-- The image of a tensor product of nonzero vectors of `𝕊^μ(kᵐ)` and `𝕊^μ(kⁿ)` is nonzero. -/
theorem cauchyDecomposition_lof_tmul_ne_zero {μ : {μ : d.Partition // μ.parts.card ≤ min m n}}
    {v : (weylModuleOfShape k m (YoungDiagram.ofPartition μ.val)).toSubmodule}
    {w : (weylModuleOfShape k n (YoungDiagram.ofPartition μ.val)).toSubmodule}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    cauchyDecomposition k m n d (DirectSum.lof k _ _ μ (v ⊗ₜ w)) ≠ 0 := by
  intro h
  have h0 := congrArg (DirectSum.component k _ _ μ)
    ((LinearEquiv.map_eq_zero_iff (cauchyDecomposition k m n d).toLinearEquiv).mp h)
  rw [DirectSum.component.lof_self, map_zero] at h0
  -- Pass to the ambient tensor powers, which are free modules.
  have h1 := congrArg (TensorProduct.map
    (weylModuleOfShape k m (YoungDiagram.ofPartition μ.val)).toSubmodule.subtype
    (weylModuleOfShape k n (YoungDiagram.ofPartition μ.val)).toSubmodule.subtype) h0
  rw [TensorProduct.map_tmul, map_zero] at h1
  exact tmul_ne_zero (by simpa using hv) (by simpa using hw) h1

/-- **The Cauchy pairing on pure tensors.** When the two Weyl module vectors are pure tensors
`v = ⨂ᵢ xᵢ` and `w = ⨂ᵢ yᵢ` of the tensor powers, the Cauchy decomposition sends `v ⊗ w` to the
form `Z ↦ ∏ᵢ xᵢᵀ Z yᵢ`. -/
theorem coe_cauchyDecomposition_lof_tmul_of_eq_tprod
    (μ : {μ : d.Partition // μ.parts.card ≤ min m n})
    (v : (weylModuleOfShape k m (YoungDiagram.ofPartition μ.val)).toSubmodule)
    (w : (weylModuleOfShape k n (YoungDiagram.ofPartition μ.val)).toSubmodule)
    {x : Fin (YoungDiagram.ofPartition μ.val).card → Fin m → k}
    {y : Fin (YoungDiagram.ofPartition μ.val).card → Fin n → k}
    (hv : (v : ⨂[k]^(YoungDiagram.ofPartition μ.val).card (Fin m → k)) = ⨂ₜ[k] i, x i)
    (hw : (w : ⨂[k]^(YoungDiagram.ofPartition μ.val).card (Fin n → k)) = ⨂ₜ[k] i, y i) :
    (cauchyDecomposition k m n d (DirectSum.lof k _ _ μ (v ⊗ₜ w)) :
        MvPolynomial (Fin m × Fin n) k) =
      ∏ i, ∑ a, ∑ b, MvPolynomial.C (x i a * y i b) * MvPolynomial.X (a, b) := by
  simp only [cauchyDecomposition_lof_tmul, hv, hw, PiTensorProduct.reindex_tprod,
    SymmetricPower.tmulTensorPower_tprod_tmul_tprod,
    coe_symmetricPowerExternalTensorStdEquivMatrixForms_tprod_tmul]
  exact Fintype.prod_equiv (finCongr (YoungDiagram.card_ofPartition μ.val)).symm _ _ fun _ => rfl

end Cauchy

end TauCeti
