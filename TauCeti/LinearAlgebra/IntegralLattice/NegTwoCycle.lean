/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Saturation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic

import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation

/-!
# Cycles of `(-2)`-vectors in integral lattices

A `NegTwoCycle` of length `n ≥ 1` in an integral lattice `L` is a cyclic family `D : ZMod n → L`
satisfying `D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]` (so `D_0² = 0` for `n = 1` and
`D_0 · D_1 = 2` for `n = 2`) whose sum `δ = ∑ i, D_i` is primitive in `L`.

In surface geometry, this models nef square-zero anticanonical cycles with primitive class in
the Picard lattice of a Looijenga pair. For a reducible cycle, each component has
self-intersection `-2`. Let
`M = ∑ ℤ D_i`, `K = M^⊥`, and `E = L.isotropicQuotient δ` (the radical quotient of `δ^⊥`, which
identifies with `δ^⊥ / ℤδ` when `L` is nondegenerate). This module proves:

* `ℤ`-linear independence of `D` (`linearIndependent_comp`) so `rank M = n`;
* unimodularity of `E` when `L` is unimodular (`isUnimodular_quotientLattice`) and rank
  `rank L - 2` when `L` is nondegenerate (`finrank_quotientLattice_add_two`);
* an isometry `Mbar ≅ -A_{n-1}` for the cycle image `Mbar` in `E`, giving `rank Mbar = n - 1`
  and `disc(Mbar) = n`;
* nondegeneracy of `R = Mbar^⊥` (the image of `K` in `E`, identifying with `K / ℤδ` when `L` is
  nondegenerate);
* for `s = [Mbar^sat : Mbar]`, the identities `disc(Mbar^sat) · s² = n` and `s² ∣ n`.
  The order of `Tor(L / M)` divides `s` and equals it when `L` is nondegenerate;
* concrete cycle witnesses of length `1` in `U` and length `2` in `U ⊕ U`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. (2) 114 (1981),
  267–322.
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560 (2015).
* M. Gross, P. Hacking, and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Compos. Math. 151 (2015), 265–291.
-/

public section

open Module Submodule TensorProduct

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M]

/-- The quadratic form of a cycle with `D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]`
is `-∑ i, (c i - c (i + 1)) ^ 2`. -/
theorem apply_sum_cycle_eq_neg_sum_sq {R : Type*} [CommRing R] [Module R M]
    (B : LinearMap.BilinForm R M) {n : ℕ} [NeZero n]
    {D : ZMod n → M}
    (hD : ∀ i j : ZMod n, B (D i) (D j) =
      -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0))
    (c : ZMod n → R) :
    B (∑ i, c i • D i) (∑ i, c i • D i) =
      -∑ i : ZMod n, (c i - c (i + 1)) ^ 2 := by
  classical
  have hB : B (∑ i, c i • D i) (∑ j, c j • D j) =
      ∑ i : ZMod n, (-2 * c i ^ 2 + c i * c (i + 1) + c i * c (i - 1)) := by
    rw [map_sum B, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul B, LinearMap.smul_apply, smul_eq_mul, map_sum]
    simp only [map_smul, smul_eq_mul, hD, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hshift : ∑ i : ZMod n, c i * c (i - 1) = ∑ i : ZMod n, c (i + 1) * c i := by
    simpa [add_sub_cancel_right] using
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i : ZMod n ↦ c i * c (i - 1)).symm
  have hsq : ∑ i : ZMod n, c (i + 1) ^ 2 = ∑ i : ZMod n, c i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i : ZMod n ↦ c i ^ 2
  have hcomm : ∑ i : ZMod n, c (i + 1) * c i = ∑ i : ZMod n, c i * c (i + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [hB, Finset.sum_add_distrib, sub_sq, Finset.sum_sub_distrib, hshift, hcomm, hsq,
    ← Finset.mul_sum, mul_assoc]; ring

/-- A combination of the cycle vectors of square zero has constant coefficients. -/
theorem eq_at_zero_and_sum_of_cycle_sq_eq_zero {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [Module R M] (B : LinearMap.BilinForm R M)
    {n : ℕ} [NeZero n]
    {D : ZMod n → M}
    (hD : ∀ i j : ZMod n, B (D i) (D j) =
      -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0))
    (c : ZMod n → R) (hc : B (∑ i, c i • D i) (∑ i, c i • D i) = 0) :
    (∀ i, c i = c 0) ∧ ∑ i, c i • D i = c 0 • ∑ i, D i := by
  have hq := B.apply_sum_cycle_eq_neg_sum_sq hD c
  rw [hc, eq_comm, neg_eq_zero] at hq
  have hall := ZMod.eq_at_zero_of_sum_cycle_sq_eq_zero hq
  refine ⟨hall, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hall i]

/-- A cycle of vectors with `D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]` whose sum has
injective scalar multiplication is linearly independent over `R`. -/
theorem linearIndependent_of_cycle {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [Module R M] (B : LinearMap.BilinForm R M)
    {n : ℕ} [NeZero n]
    {D : ZMod n → M}
    (hD : ∀ i j : ZMod n, B (D i) (D j) =
      -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0))
    (hsum : Function.Injective (fun k : R ↦ k • ∑ i : ZMod n, D i)) :
    LinearIndependent R D := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  obtain ⟨hall, hline⟩ := B.eq_at_zero_and_sum_of_cycle_sq_eq_zero hD c (by rw [hc, map_zero])
  have hsmul := hline.symm.trans hc
  intro i
  rw [hall i, hsum (hsmul.trans (zero_smul _ _).symm)]

end LinearMap.BilinForm

namespace TauCeti.IntegralLattice

universe u

/-! ## The bundled `(-2)`-cycle structure -/

/-- A cyclic family of `n ≥ 1` vectors `D_i` in an integral lattice `L` with
`D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]` (meaning `D_0² = 0` for `n = 1` and
`D_0 · D_1 = 2` for `n = 2`) and primitive sum `δ = ∑ i, D_i`. This models a nef square-zero
anticanonical cycle with primitive class in the Picard lattice of a Looijenga pair. -/
@[ext]
structure NegTwoCycle {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (n : ℕ) [NeZero n] where
  /-- The components `D_i` indexed cyclically by `ZMod n`. -/
  comp : ZMod n → L
  /-- The cycle intersection pairing. -/
  integralForm_comp : ∀ i j : ZMod n, L.integralForm (comp i) (comp j) =
    -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
      (if j = i - 1 then 1 else 0)
  /-- The sum of the cycle components is primitive in `L`. -/
  isPrimitive_sum : IsPrimitive (∑ i : ZMod n, comp i)

namespace NegTwoCycle

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V} {n : ℕ} [NeZero n]

/-- Construct a `NegTwoCycle` from the rational pairing formula and primitivity. -/
def ofRationalForm (D : ZMod n → L)
    (hD : ∀ i j : ZMod n, L (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i : ZMod n, D i) = k • y → IsUnit k) :
    NegTwoCycle L n where
  comp := D
  integralForm_comp i j := Int.cast_injective (α := ℚ) <| by
    rw [L.integralForm_cast]; simpa [coe_form_apply] using hD i j
  isPrimitive_sum := by
    have hne : (∑ i : ZMod n, D i) ≠ 0 := fun h0 ↦ by simpa using hprim 0 0 (by simp [h0])
    obtain ⟨d, p, _, hp, hdp⟩ := exists_eq_zsmul_isPrimitive hne
    simpa [hdp, (Int.isUnit_iff.mp (hprim d p hdp)).resolve_right (by omega)] using hp

@[simp] theorem ofRationalForm_comp (D : ZMod n → L)
    (hD : ∀ i j : ZMod n, L (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0) +
      (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i : ZMod n, D i) = k • y → IsUnit k) :
    (ofRationalForm D hD hprim).comp = D := by rw [ofRationalForm]

variable (C : NegTwoCycle L n)

/-- The null vector `δ = ∑ i, D_i` of the cycle. -/
def nullVector : L := ∑ i : ZMod n, C.comp i

-- Keep `C.nullVector` as the `simp` normal form used by the `nullVector` simp lemmas below.
theorem nullVector_eq_sum : C.nullVector = ∑ i : ZMod n, C.comp i := by rw [nullVector]

/-- The null vector is primitive by the defining hypothesis on the component sum. -/
theorem isPrimitive_nullVector : IsPrimitive C.nullVector := by
  rw [C.nullVector_eq_sum]
  exact C.isPrimitive_sum

/-- The sublattice `M = ∑ ℤ D_i` spanned by the cycle components. -/
def cycleSubmodule : Submodule ℤ L := Submodule.span ℤ (Set.range C.comp)

/-- The cycle sublattice is the span of the component vectors. -/
theorem cycleSubmodule_eq_span :
    C.cycleSubmodule = Submodule.span ℤ (Set.range C.comp) := (rfl)

@[simp] theorem comp_mem_cycleSubmodule (i : ZMod n) : C.comp i ∈ C.cycleSubmodule :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The orthogonal complement `K = M^⊥` of the cycle sublattice in `L`. -/
noncomputable def orthogonalSubmodule : Submodule ℤ L := L.integralForm.orthogonal C.cycleSubmodule

/-- The orthogonal complement defining `orthogonalSubmodule`. -/
theorem orthogonalSubmodule_eq_orthogonal : C.orthogonalSubmodule =
    L.integralForm.orthogonal C.cycleSubmodule := by unfold orthogonalSubmodule; rfl

/-- The orthogonal complement `δ^⊥` of the null vector in `L`. -/
@[expose] noncomputable def nullOrthogonal : Submodule ℤ L :=
  L.integralForm.orthogonal (ℤ ∙ C.nullVector)

theorem nullOrthogonal_eq :
    C.nullOrthogonal = L.integralForm.orthogonal (ℤ ∙ C.nullVector) := (rfl)

@[simp] theorem mem_nullOrthogonal_iff (x : L) :
    x ∈ C.nullOrthogonal ↔ L.integralForm C.nullVector x = 0 := by
  simp [nullOrthogonal_eq, LinearMap.BilinForm.orthogonal]

@[simp] theorem mem_orthogonalSubmodule_iff (x : L) :
    x ∈ C.orthogonalSubmodule ↔ ∀ i : ZMod n, L.integralForm (C.comp i) x = 0 := by
  simp [orthogonalSubmodule, cycleSubmodule, LinearMap.BilinForm.orthogonal,
    Submodule.mem_orthogonalBilin_span]

@[simp] theorem integralForm_comp_nullVector (i : ZMod n) :
    L.integralForm (C.comp i) C.nullVector = 0 := by
  rw [nullVector_eq_sum, map_sum]
  simp only [C.integralForm_comp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

@[simp] theorem integralForm_nullVector_comp (i : ZMod n) :
    L.integralForm C.nullVector (C.comp i) = 0 := by
  rw [L.isSymm_integralForm.eq, C.integralForm_comp_nullVector]

@[simp] theorem integralForm_nullVector_self : L.integralForm C.nullVector C.nullVector = 0 := by
  rw [nullVector_eq_sum, LinearMap.map_sum₂]
  exact Finset.sum_eq_zero fun _ _ ↦ C.integralForm_comp_nullVector _

@[simp] theorem integralNorm_nullVector : L.integralNorm C.nullVector = 0 := by
  rw [integralNorm_apply, C.integralForm_nullVector_self]

@[simp] theorem nullVector_mem_cycleSubmodule : C.nullVector ∈ C.cycleSubmodule :=
  Submodule.sum_mem _ fun i _ ↦ C.comp_mem_cycleSubmodule i

theorem comp_mem_nullOrthogonal (i : ZMod n) : C.comp i ∈ C.nullOrthogonal :=
  (C.mem_nullOrthogonal_iff _).mpr (C.integralForm_nullVector_comp i)

/-- `M ≤ δ^⊥`. -/
theorem cycleSubmodule_le_nullOrthogonal : C.cycleSubmodule ≤ C.nullOrthogonal :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr C.comp_mem_nullOrthogonal)

theorem nullVector_mem_orthogonalSubmodule : C.nullVector ∈ C.orthogonalSubmodule :=
  (C.mem_orthogonalSubmodule_iff _).mpr C.integralForm_comp_nullVector

theorem nullVector_mem_nullOrthogonal : C.nullVector ∈ C.nullOrthogonal :=
  C.cycleSubmodule_le_nullOrthogonal C.nullVector_mem_cycleSubmodule

/-- `K ≤ δ^⊥`. -/
theorem orthogonalSubmodule_le_nullOrthogonal : C.orthogonalSubmodule ≤ C.nullOrthogonal :=
  fun x hx ↦ (C.mem_nullOrthogonal_iff x).mpr <| by
    rw [nullVector_eq_sum, LinearMap.map_sum₂]
    exact Finset.sum_eq_zero fun i _ ↦ (C.mem_orthogonalSubmodule_iff x).mp hx i

/-- The components `D_i` are linearly independent over `ℤ`. -/
theorem linearIndependent_comp : LinearIndependent ℤ C.comp :=
  L.integralForm.linearIndependent_of_cycle C.integralForm_comp
    C.isPrimitive_sum.zsmul_left_injective

/-- The cycle sublattice `M` has rank `n`. -/
@[simp] theorem finrank_cycleSubmodule : Module.finrank ℤ C.cycleSubmodule = n := by
  rw [cycleSubmodule, Module.finrank_eq_card_basis (Basis.span C.linearIndependent_comp),
    ZMod.card]

/-! ## The radical quotient `E` of `δ^⊥` (identifying with `δ^⊥ / ℤδ` when `L` is nondegenerate) -/

/-- The radical quotient `E` of `L.restrict C.nullOrthogonal`. When `L` is nondegenerate
(`ker_quotientMap`), `E` identifies with `δ^⊥ / ℤδ`. -/
noncomputable abbrev quotientLattice :
    IntegralLattice ((ℚ ⊗[ℤ] C.nullOrthogonal) ⧸ (L.restrict C.nullOrthogonal).radical) :=
  L.isotropicQuotient C.nullVector

/-- The canonical projection `δ^⊥ →ₗ[ℤ] E`, whose kernel is `ℤδ` when `L` is nondegenerate. -/
noncomputable def quotientMap : C.nullOrthogonal →ₗ[ℤ] C.quotientLattice :=
  L.isotropicQuotientMap C.nullVector

/-- The cycle projection is the isotropic quotient map of the null vector. -/
theorem quotientMap_eq : C.quotientMap = L.isotropicQuotientMap C.nullVector := (rfl)

theorem quotientMap_surjective : Function.Surjective C.quotientMap :=
  L.isotropicQuotientMap_surjective C.nullVector

@[simp] theorem integralForm_quotientMap (x y : C.nullOrthogonal) :
    C.quotientLattice.integralForm (C.quotientMap x) (C.quotientMap y) = L.integralForm x y :=
  L.integralForm_isotropicQuotientMap C.nullVector x y

@[simp] theorem integralNorm_quotientMap (x : C.nullOrthogonal) :
    C.quotientLattice.integralNorm (C.quotientMap x) = L.integralNorm x :=
  L.integralNorm_isotropicQuotientMap C.nullVector x

@[simp] theorem quotientMap_nullVector :
    C.quotientMap ⟨C.nullVector, C.nullVector_mem_nullOrthogonal⟩ = 0 := by
  rw [C.quotientMap_eq]
  exact L.isotropicQuotientMap_self C.integralForm_nullVector_self

instance instIsNondegenerateQuotientLattice : C.quotientLattice.IsNondegenerate :=
  L.instIsNondegenerateIsotropicQuotient C.nullVector

/-- If every vector in `δ^⊥` has even norm in `L`, then `E` is even. -/
theorem isEven_quotientLattice (heven : ∀ x ∈ C.nullOrthogonal, Even (L.integralNorm x)) :
    C.quotientLattice.IsEven :=
  L.isEven_isotropicQuotient C.nullVector heven

/-- When `L` is nondegenerate, the kernel of `quotientMap : δ^⊥ → E` is `ℤ δ`. -/
theorem ker_quotientMap [L.IsNondegenerate] :
    LinearMap.ker C.quotientMap = (ℤ ∙ C.nullVector).comap C.nullOrthogonal.subtype := by
  rw [C.quotientMap_eq]
  exact L.ker_isotropicQuotientMap C.isPrimitive_nullVector

/-- In a nondegenerate lattice, a vector of `δ^⊥` maps to zero in `E` if and only if it is an
integer multiple of `δ`. -/
theorem quotientMap_eq_zero_iff [L.IsNondegenerate] (x : C.nullOrthogonal) :
    C.quotientMap x = 0 ↔ (x : L) ∈ ℤ ∙ C.nullVector :=
  L.isotropicQuotientMap_eq_zero_iff C.isPrimitive_nullVector x

/-- When `L` is unimodular, the quotient lattice `E = δ^⊥ / ℤδ` is unimodular. -/
theorem isUnimodular_quotientLattice (hL : L.IsUnimodular) : C.quotientLattice.IsUnimodular :=
  L.isUnimodular_isotropicQuotient hL C.integralForm_nullVector_self

/-- When `L` is nondegenerate, `rank E + 2 = rank L`. -/
theorem finrank_quotientLattice_add_two [L.IsNondegenerate] :
    Module.finrank ℤ C.quotientLattice + 2 = Module.finrank ℤ L :=
  L.finrank_isotropicQuotient_add_two C.isPrimitive_nullVector.ne_zero
    C.integralForm_nullVector_self

/-! ## The cycle sublattice `Mbar ≅ -A_{n-1}` and the image `R` of `K = M^⊥` in `E` -/

/-- The image `Dbar_i` of the `i`-th cycle component in `E`. -/
noncomputable def quotientComp (i : ZMod n) : C.quotientLattice :=
  C.quotientMap ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩

theorem quotientComp_def (i : ZMod n) :
    C.quotientComp i = C.quotientMap ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ := by
  rw [quotientComp]

@[simp] theorem sum_quotientComp : ∑ i : ZMod n, C.quotientComp i = 0 := by
  have hsum : (∑ i : ZMod n, (⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ : C.nullOrthogonal)) =
      ⟨C.nullVector, C.nullVector_mem_nullOrthogonal⟩ := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Subtype.coe_mk] using C.nullVector_eq_sum.symm
  simp only [C.quotientComp_def, ← map_sum, hsum, C.quotientMap_nullVector]

@[simp] theorem integralForm_quotientComp (i j : ZMod n) :
    C.quotientLattice.integralForm (C.quotientComp i) (C.quotientComp j) =
      L.integralForm (C.comp i) (C.comp j) := C.integralForm_quotientMap _ _

/-- The sublattice `Mbar = ∑ ℤ Dbar_i` inside `E`. -/
noncomputable def quotientCycle : Submodule ℤ C.quotientLattice :=
  Submodule.span ℤ (Set.range C.quotientComp)

/-- The projected cycle sublattice is the span of the projected component vectors. -/
theorem quotientCycle_eq_span :
    C.quotientCycle = Submodule.span ℤ (Set.range C.quotientComp) := (rfl)

@[simp] theorem quotientComp_mem_quotientCycle (i : ZMod n) :
    C.quotientComp i ∈ C.quotientCycle :=
  Submodule.subset_span ⟨i, rfl⟩

/-- `Mbar` is the image of `M` under `quotientMap`. -/
theorem quotientCycle_eq_map :
    C.quotientCycle = (C.cycleSubmodule.comap C.nullOrthogonal.subtype).map C.quotientMap := by
  have hspan : C.cycleSubmodule.comap C.nullOrthogonal.subtype =
      Submodule.span ℤ (Set.range fun i ↦
        (⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ : C.nullOrthogonal)) := by
    apply Submodule.map_injective_of_injective C.nullOrthogonal.injective_subtype
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr C.cycleSubmodule_le_nullOrthogonal,
      Submodule.map_span, ← Set.range_comp]
    exact C.cycleSubmodule_eq_span
  rw [hspan, Submodule.map_span, ← Set.range_comp]
  exact C.quotientCycle_eq_span

private noncomputable def quotientCycleVec (k : Fin (n - 1)) : C.quotientCycle :=
  ⟨C.quotientComp (k.val : ZMod n), C.quotientComp_mem_quotientCycle _⟩

private theorem gram_quotientCycleVec (i j : Fin (n - 1)) :
    (C.quotientLattice.restrict C.quotientCycle).integralForm
        ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec i))
        ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec j)) =
      (-CartanMatrix.A (n - 1)) i j := by
  rw [integralForm_restrictCarrierEquiv, quotientCycleVec, quotientCycleVec,
    C.integralForm_quotientComp, C.integralForm_comp]
  have hi : i.val < n := by omega
  have hj : j.val < n := by omega
  have hiSucc : i.val + 1 < n := by omega
  have hjSucc : j.val + 1 < n := by omega
  have hcast := CharP.natCast_injOn_Iio (ZMod n) n
  have heq : ((i.val : ZMod n) = (j.val : ZMod n)) ↔ i = j := by
    rw [hcast.eq_iff hi hj, Fin.ext_iff]
  have hsucc : ((j.val : ZMod n) = (i.val : ZMod n) + 1) ↔ i.val + 1 = j.val := by
    rw [← Nat.cast_add_one, hcast.eq_iff hj hiSucc, eq_comm]
  have hpred : ((j.val : ZMod n) = (i.val : ZMod n) - 1) ↔ j.val + 1 = i.val := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add_one, hcast.eq_iff hjSucc hi]
  simp only [Matrix.neg_apply, CartanMatrix.A, Matrix.of_apply, heq, hsucc, hpred]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : i.val + 1 = j.val
    · have h2 : j.val + 1 ≠ i.val := by omega
      simp [hij, h1, h2]
    · by_cases h2 : j.val + 1 = i.val <;> simp [hij, h1, h2]

private theorem linearIndependent_quotientCycleVec :
    LinearIndependent ℤ (fun k : Fin (n - 1) ↦
      (C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec k)) := by
  classical
  refine (C.quotientLattice.restrict C.quotientCycle).integralForm.linearIndependent_of_det_ne_zero
    ?_
  have hmat : (Matrix.of fun x y : Fin (n - 1) ↦
      (C.quotientLattice.restrict C.quotientCycle).integralForm
        ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec x))
        ((C.quotientLattice.restrictCarrierEquiv C.quotientCycle) (C.quotientCycleVec y))) =
      -CartanMatrix.A (n - 1) := by ext i j; exact C.gram_quotientCycleVec i j
  have hn : ((n - 1 : ℕ) : ℤ) + 1 = n := by
    exact_mod_cast Nat.sub_add_cancel (NeZero.pos n)
  rw [hmat, Matrix.det_neg, CartanMatrix.A_det, Fintype.card_fin, hn]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast NeZero.ne n)

private theorem span_quotientCycleVec_eq_top :
    Submodule.span ℤ (Set.range C.quotientCycleVec) = ⊤ := by
  have hcomp : ∀ i : ZMod n,
      (⟨C.quotientComp i, C.quotientComp_mem_quotientCycle i⟩ : C.quotientCycle) ∈
        Submodule.span ℤ (Set.range C.quotientCycleVec) := fun i ↦ by
    by_cases hi : i.val < n - 1
    · exact Submodule.subset_span ⟨⟨i.val, hi⟩, Subtype.ext (by simp [quotientCycleVec])⟩
    · have hlast : i = ((n - 1 : ℕ) : ZMod n) := by
        have hlt : i.val < n := ZMod.val_lt i
        have hi' : i.val = n - 1 := by omega
        rw [← ZMod.natCast_zmod_val i, hi']
      have hsplit := ZMod.sum_eq_add_last C.quotientComp
      rw [C.sum_quotientComp] at hsplit
      have hlastComp :
          (⟨C.quotientComp i, C.quotientComp_mem_quotientCycle i⟩ : C.quotientCycle) =
            -∑ k : Fin (n - 1), C.quotientCycleVec k := by
        apply Subtype.ext
        simpa only [Subtype.coe_mk, Submodule.coe_neg, Submodule.coe_sum,
          quotientCycleVec, hlast] using eq_neg_of_add_eq_zero_right hsplit.symm
      rw [hlastComp]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩)
  apply top_le_iff.mp
  rw [← (Submodule.span_range_subtype_eq_top_iff C.quotientCycle
    C.quotientComp_mem_quotientCycle).mpr C.quotientCycle_eq_span.symm]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hcomp)

/-- The `ℤ`-basis `Dbar_0, …, Dbar_{n-2}` of the restricted lattice `Mbar`. -/
noncomputable def quotientCycleBasis :
    Basis (Fin (n - 1)) ℤ (C.quotientLattice.restrict C.quotientCycle) :=
  Basis.mk C.linearIndependent_quotientCycleVec <| by
    rw [top_le_iff, eq_top_iff']; intro x
    obtain ⟨y, rfl⟩ := (C.quotientLattice.restrictCarrierEquiv C.quotientCycle).surjective x
    have hy := C.span_quotientCycleVec_eq_top ▸ Submodule.mem_top (x := y)
    rw [Submodule.mem_span_range_iff_exists_fun] at hy ⊢; obtain ⟨c, hc⟩ := hy
    refine ⟨c, ?_⟩
    let e := (C.quotientLattice.restrictCarrierEquiv C.quotientCycle).toLinearMap
    have hsum : ∑ i, c i • e (C.quotientCycleVec i) = e y := by
      rw [← hc, map_sum]
      simp only [map_zsmul]
    exact hsum

theorem quotientCycleBasis_apply (k : Fin (n - 1)) :
    C.quotientCycleBasis k =
      (C.quotientLattice.restrictCarrierEquiv C.quotientCycle)
        ⟨C.quotientComp (k.val : ZMod n), C.quotientComp_mem_quotientCycle _⟩ :=
  congrFun (Basis.coe_mk C.linearIndependent_quotientCycleVec _) k

theorem coe_quotientCycleBasis (k : Fin (n - 1)) :
    ((C.quotientCycleBasis k : C.quotientLattice.restrict C.quotientCycle) :
      ℚ ⊗[ℤ] C.quotientCycle) =
      1 ⊗ₜ[ℤ] (⟨C.quotientComp (k.val : ZMod n),
        C.quotientComp_mem_quotientCycle _⟩ : C.quotientCycle) := by
  rw [quotientCycleBasis_apply, coe_restrictCarrierEquiv_apply]

/-- **Isometry `Mbar ≅ -A_{n-1}`.** The cycle image `Mbar` in `E` is isometric to `-A_{n-1}`. -/
noncomputable def quotientCycleIsometry :
    Isometry (-typeARootLattice (n - 1)) (C.quotientLattice.restrict C.quotientCycle) := by
  refine Isometry.ofGramMatrixEq (typeASimpleRootBasis (n - 1)) C.quotientCycleBasis ?_
  rw [gramMatrix_neg, gramMatrix_typeASimpleRootBasis]
  ext i j
  rw [gramMatrix_apply, C.quotientCycleBasis_apply i, C.quotientCycleBasis_apply j]
  exact (C.gram_quotientCycleVec i j).symm

/-- The cycle isometry sends a simple root to the corresponding projected cycle basis vector. -/
@[simp] theorem quotientCycleIsometry_apply_simpleRoot (i : Fin (n - 1)) :
    C.quotientCycleIsometry (typeASimpleRoot (n - 1) i) =
      (C.quotientCycleBasis i : ℚ ⊗[ℤ] C.quotientCycle) := by
  rw [← coe_typeASimpleRootBasis_apply, quotientCycleIsometry, Isometry.ofGramMatrixEq_apply_basis]

/-- The cycle image `Mbar` in `E` is negative definite. -/
theorem isNegDef_restrict_quotientCycle :
    (C.quotientLattice.restrict C.quotientCycle).IsNegDef :=
  C.quotientCycleIsometry.isNegDef_iff.mp
    ((isNegDef_neg_iff _).mpr (isPosDef_typeARootLattice (n - 1)))

/-- The cycle image `Mbar` in `E` has rank `n - 1`. -/
@[simp] theorem finrank_quotientCycle : Module.finrank ℤ C.quotientCycle = n - 1 := by
  rw [(C.quotientLattice.restrictCarrierEquiv C.quotientCycle).finrank_eq,
    ← C.quotientCycleIsometry.finrank_carrier_eq, finrank_neg,
    Module.finrank_eq_card_basis (typeASimpleRootBasis (n - 1)), Fintype.card_fin]

/-- The cycle image `Mbar` in `E` has discriminant `n`. -/
@[simp] theorem discriminant_restrict_quotientCycle :
    (C.quotientLattice.restrict C.quotientCycle).discriminant = n := by
  rw [← C.quotientCycleIsometry.discriminant_eq, discriminant_neg,
    discriminant_typeARootLattice, Nat.sub_add_cancel (NeZero.pos n)]

instance instIsNondegenerateRestrictQuotientCycle :
    (C.quotientLattice.restrict C.quotientCycle).IsNondegenerate :=
  ⟨((C.quotientLattice.restrict C.quotientCycle).isNegDef_iff_isNegSemidef_and_nondegenerate.mp
    C.isNegDef_restrict_quotientCycle).2⟩

/-- The image `R` of `K = M^⊥` in `E`. When `L` is nondegenerate, `R` identifies with `K / ℤδ`. -/
noncomputable def quotientOrthogonal : Submodule ℤ C.quotientLattice :=
  (C.orthogonalSubmodule.comap C.nullOrthogonal.subtype).map C.quotientMap

/-- `R` is the image of `K` under the projection from `δ^⊥` to `E`. -/
theorem quotientOrthogonal_eq_map :
    C.quotientOrthogonal =
      (C.orthogonalSubmodule.comap C.nullOrthogonal.subtype).map C.quotientMap := (rfl)

/-- The image `R` of `K = M^⊥` in `E` equals the orthogonal complement `Mbar^⊥` of `Mbar` in `E`.
When `L` is nondegenerate, this identifies `K / ℤδ` with `Mbar^⊥`. -/
theorem quotientOrthogonal_eq_orthogonal :
    C.quotientOrthogonal = C.quotientLattice.integralForm.orthogonal C.quotientCycle := by
  ext w; rw [C.quotientOrthogonal_eq_map, LinearMap.BilinForm.mem_orthogonal_iff]; constructor
  · rintro ⟨⟨x, hx⟩, hxk, rfl⟩ m hm
    rw [quotientCycle_eq_map] at hm; obtain ⟨⟨y, hy⟩, hym, rfl⟩ := hm
    rw [C.quotientLattice.isSymm_integralForm.eq, C.integralForm_quotientMap]
    exact (L.isSymm_integralForm.eq x y).trans (hxk y hym)
  · intro hw; obtain ⟨⟨x, hx⟩, rfl⟩ := C.quotientMap_surjective w
    refine ⟨⟨x, hx⟩, (C.mem_orthogonalSubmodule_iff x).mpr fun i ↦ ?_, rfl⟩
    rw [← C.integralForm_quotientMap ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ ⟨x, hx⟩]
    exact hw (C.quotientComp i) (C.quotientComp_mem_quotientCycle i)

@[simp] theorem mem_quotientOrthogonal_iff (w : C.quotientLattice) :
    w ∈ C.quotientOrthogonal ↔
      ∀ i : ZMod n, C.quotientLattice.integralForm (C.quotientComp i) w = 0 := by
  simp [C.quotientOrthogonal_eq_orthogonal, quotientCycle, LinearMap.BilinForm.orthogonal,
    Submodule.mem_orthogonalBilin_span]

/-- `Mbar` and `R` are disjoint in `E` because `Mbar` is negative definite. -/
theorem disjoint_quotientCycle_quotientOrthogonal :
    Disjoint C.quotientCycle C.quotientOrthogonal := by
  rw [C.quotientOrthogonal_eq_orthogonal]
  exact C.quotientLattice.disjoint_orthogonal_of_restrict_isNondegenerate C.quotientCycle

/-- `R = Mbar^⊥` is nondegenerate. -/
instance instIsNondegenerateRestrictQuotientOrthogonal :
    (C.quotientLattice.restrict C.quotientOrthogonal).IsNondegenerate := by
  rw [C.quotientOrthogonal_eq_orthogonal]
  exact (C.quotientLattice.isNondegenerate_restrict_orthogonal_iff C.quotientCycle).mpr
    C.instIsNondegenerateRestrictQuotientCycle

/-! ## Saturation and saturation index divisibility -/

/-- The saturation `Mbar^sat = R^⊥` of `Mbar` inside `E`. -/
noncomputable def saturation : Submodule ℤ C.quotientLattice :=
  C.quotientLattice.integralForm.orthogonal C.quotientOrthogonal

/-- The orthogonal complement defining `saturation`. -/
theorem saturation_eq_orthogonal : C.saturation =
    C.quotientLattice.integralForm.orthogonal C.quotientOrthogonal := by unfold saturation; rfl

/-- `Mbar ≤ Mbar^sat`. -/
theorem quotientCycle_le_saturation : C.quotientCycle ≤ C.saturation := fun m hm r hr ↦
  (C.quotientLattice.isSymm_integralForm.eq r m).trans <|
    (LinearMap.BilinForm.mem_orthogonal_iff.mp (C.quotientOrthogonal_eq_orthogonal ▸ hr)) m hm

/-- The orthogonal construction agrees with saturation by nonzero integers. -/
theorem saturation_eq_submodule_saturation :
    C.saturation = Submodule.saturation (nonZeroDivisors ℤ) C.quotientCycle := by
  rw [saturation, C.quotientOrthogonal_eq_orthogonal,
    C.quotientLattice.orthogonal_orthogonal_eq_saturation]

/-- The saturation index `s = [Mbar^sat : Mbar] = #(Mbar^sat / Mbar)`. -/
noncomputable def saturationIndex : ℕ :=
  Nat.card (C.saturation ⧸ C.quotientCycle.submoduleOf C.saturation)

/-- The saturation index counts the classes of the saturation modulo the projected cycle. -/
theorem saturationIndex_def :
    C.saturationIndex = Nat.card (C.saturation ⧸ C.quotientCycle.submoduleOf C.saturation) := (rfl)

/-- When `L` is nondegenerate, `s` equals the order of the torsion subgroup of `L / M`. -/
theorem saturationIndex_eq_natCard_torsion [L.IsNondegenerate] :
    C.saturationIndex = Nat.card (Submodule.torsion ℤ (L ⧸ C.cycleSubmodule)) := by
  rw [saturationIndex, saturation, C.quotientOrthogonal_eq_orthogonal,
    C.quotientLattice.natCard_orthogonal_orthogonal_quotient_eq_natCard_torsion C.quotientCycle,
    C.quotientCycle_eq_map, C.quotientMap_eq]
  exact L.natCard_torsion_quotient_isotropicQuotient C.isPrimitive_nullVector C.cycleSubmodule
    C.nullVector_mem_cycleSubmodule C.cycleSubmodule_le_nullOrthogonal

private theorem mem_cycleSubmodule_of_quotientMap_eq_zero (x : C.nullOrthogonal)
    (hx : C.quotientMap x = 0) {k : ℤ} (hk : k ≠ 0) (hkx : k • (x : L) ∈ C.cycleSubmodule) :
    (x : L) ∈ C.cycleSubmodule := by
  have hnorm : L.integralForm (k • (x : L)) (k • (x : L)) = 0 := by
    rw [← Submodule.coe_smul, ← C.integralForm_quotientMap, map_zsmul, hx, smul_zero, map_zero]
  rw [C.cycleSubmodule_eq_span, Submodule.mem_span_range_iff_exists_fun] at hkx
  obtain ⟨c, hc⟩ := hkx
  have hline : c 0 • C.nullVector = k • (x : L) := by
    rw [C.nullVector_eq_sum]
    exact (L.integralForm.eq_at_zero_and_sum_of_cycle_sq_eq_zero C.integralForm_comp c
      (by rw [hc, hnorm])).2.symm.trans hc
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (C.isPrimitive_nullVector.mem_span_singleton_of_zsmul_mem hk
      (Submodule.mem_span_singleton.mpr ⟨c 0, hline⟩))
  rw [← ha]
  exact C.cycleSubmodule.smul_mem a C.nullVector_mem_cycleSubmodule

private theorem mem_cycleSubmodule_of_torsion_mk (x : C.nullOrthogonal)
    (hx : Submodule.Quotient.mk (p := C.cycleSubmodule.submoduleOf C.nullOrthogonal) x ∈
      Submodule.torsion ℤ (C.nullOrthogonal ⧸ C.cycleSubmodule.submoduleOf C.nullOrthogonal))
    (hzero : C.quotientMap x ∈ C.quotientCycle) :
    x ∈ C.cycleSubmodule.submoduleOf C.nullOrthogonal := by
  let M := C.cycleSubmodule.submoduleOf C.nullOrthogonal
  obtain ⟨k, hk⟩ := (Submodule.mem_torsion_iff _).mp hx
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hk
  rw [C.quotientCycle_eq_map, Submodule.mem_map] at hzero
  obtain ⟨y, hy, hyx⟩ := hzero
  have hsub : C.quotientMap (x - y) = 0 := by rw [map_sub, hyx, sub_self]
  have hmul : (k : ℤ) • (x - y) ∈ M := by rw [smul_sub]; exact M.sub_mem hk (M.smul_mem _ hy)
  have hmem : x - y ∈ M := C.mem_cycleSubmodule_of_quotientMap_eq_zero (x - y) hsub
    (nonZeroDivisors.ne_zero k.property) hmul
  simpa only [sub_add_cancel] using M.add_mem hmem hy

/-- The order of `Tor(L / M)` divides the saturation index of the projected cycle in `E`. -/
theorem natCard_torsion_dvd_saturationIndex :
    Nat.card (Submodule.torsion ℤ (L ⧸ C.cycleSubmodule)) ∣ C.saturationIndex := by
  have : Module.IsTorsionFree ℤ (L ⧸ C.nullOrthogonal) := by
    rw [C.nullOrthogonal_eq]
    infer_instance
  let M := C.cycleSubmodule.submoduleOf C.nullOrthogonal
  have hM : M ≤ C.quotientCycle.comap C.quotientMap := by
    rw [C.quotientCycle_eq_map]
    exact Submodule.le_comap_map _ _
  let f := M.mapQ C.quotientCycle C.quotientMap hM
  let g : Submodule.torsion ℤ (C.nullOrthogonal ⧸ M) →ₗ[ℤ]
      Submodule.torsion ℤ (C.quotientLattice ⧸ C.quotientCycle) :=
    (f.comp (Submodule.torsion ℤ (C.nullOrthogonal ⧸ M)).subtype).codRestrict
      _ fun x ↦ f.le_comap_torsion x.property
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    have hzero : f q.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hq)
    refine (Submodule.mem_bot ℤ).mpr (Subtype.ext ?_)
    have htor := q.property
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective M q.val
    rw [← hx] at hzero htor ⊢
    dsimp only [f] at hzero
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    exact (Submodule.Quotient.mk_eq_zero M).mpr (C.mem_cycleSubmodule_of_torsion_mk x htor hzero)
  rw [saturationIndex_def, saturation, C.quotientOrthogonal_eq_orthogonal,
    C.quotientLattice.natCard_orthogonal_orthogonal_quotient_eq_natCard_torsion,
    Nat.card_congr
      (C.nullOrthogonal.torsionQuotientEquivOfIsTorsionFree
      C.cycleSubmodule C.cycleSubmodule_le_nullOrthogonal).toEquiv]
  exact AddSubgroup.card_dvd_of_injective g.toAddMonoidHom hg

/-- **`disc(Mbar^sat) · s² = n`.** The discriminant of the saturation of the projected cycle,
times the square of the saturation index, equals the cycle length. -/
theorem discriminant_restrict_saturation_mul_sq :
    (C.quotientLattice.restrict C.saturation).discriminant * C.saturationIndex ^ 2 = n := by
  rw [saturationIndex, saturation, C.quotientOrthogonal_eq_orthogonal,
    C.quotientLattice.discriminant_restrict_orthogonal_orthogonal_mul_sq C.quotientCycle,
    C.discriminant_restrict_quotientCycle]

/-- **`s² ∣ n`.** The square of the saturation index divides the cycle length `n`. -/
theorem saturationIndex_sq_dvd : C.saturationIndex ^ 2 ∣ n :=
  ⟨(C.quotientLattice.restrict C.saturation).discriminant,
    by rw [mul_comm]; exact C.discriminant_restrict_saturation_mul_sq.symm⟩

/-- **`s ∣ n`.** The saturation index divides the cycle length `n`. -/
theorem saturationIndex_dvd : C.saturationIndex ∣ n :=
  dvd_trans ⟨C.saturationIndex, sq _⟩ C.saturationIndex_sq_dvd

end NegTwoCycle

/-! ## Concrete witnesses -/

/-- A single vector `e₁` in `U` forms a `(-2)`-cycle of length `1` (`D_0² = 0`). -/
noncomputable def hyperbolicPlaneCycle : NegTwoCycle hyperbolicPlane 1 where
  comp _ := hyperbolicPlaneBasis 0
  integralForm_comp i j := by
    fin_cases i; fin_cases j; rw [← gramMatrix_apply, gramMatrix_hyperbolicPlaneBasis]; decide
  isPrimitive_sum := by simpa using (hyperbolicPlaneBasis.isPrimitive 0)

/-- The sole component of the cycle in `U` is the first hyperbolic basis vector. -/
@[simp] theorem hyperbolicPlaneCycle_comp (i : ZMod 1) :
    hyperbolicPlaneCycle.comp i = hyperbolicPlaneBasis 0 := (rfl)

private theorem doubleHyperbolicPlanePair (a b : Fin 2) :
    hyperbolicPlane.integralForm (hyperbolicPlaneBasis a) (hyperbolicPlaneBasis b) =
      !![0, 1; 1, 0] a b := by
  rw [← gramMatrix_apply, gramMatrix_hyperbolicPlaneBasis]

/-- In `U ⊕ U`, `(0, e₂ - f₂)` and `(e₁, f₂ - e₂)` form a `(-2)`-cycle of length `2`. -/
noncomputable def doubleHyperbolicPlaneCycle :
    NegTwoCycle (hyperbolicPlane.orthogonalSum hyperbolicPlane) 2 :=
  let e := hyperbolicPlaneBasis 0; let f := hyperbolicPlaneBasis 1
  let v0 := orthogonalSumInr hyperbolicPlane hyperbolicPlane (e - f)
  let v1 := orthogonalSumInl hyperbolicPlane hyperbolicPlane e +
    orthogonalSumInr hyperbolicPlane hyperbolicPlane (f - e)
  { comp := fun i ↦ if i = 0 then v0 else v1
    integralForm_comp := fun i j ↦ by
      have h01 : (0 : ZMod 2) + 1 = 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h0m : (0 : ZMod 2) - 1 = 1 := by decide
      have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hZ2 i with rfl | rfl <;> rcases hZ2 j with rfl | rfl <;>
        simp [v0, v1, e, f, h01, h11, h0m, integralForm_orthogonalSum, doubleHyperbolicPlanePair]
    isPrimitive_sum := by
      have hsum : (∑ i : ZMod 2, if i = 0 then v0 else v1) =
          orthogonalSumInl hyperbolicPlane hyperbolicPlane e := by
        have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        have hne : (0 : ZMod 2) ≠ 1 := by decide
        rw [huniv, Finset.sum_pair hne]
        simp only [ite_true, ite_eq_right hne.symm, v0, v1]
        rw [add_left_comm, ← map_add, sub_add_sub_cancel, sub_self, map_zero, add_zero]
      rw [hsum]
      exact isPrimitive_def.mpr
        ⟨(hyperbolicPlaneBasis.coord 0).comp (orthogonalSumFst hyperbolicPlane hyperbolicPlane), by
          simp [e, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]⟩ }

/-- The first component of the cycle in `U ⊕ U` is `(0, e₂ - f₂)`. -/
@[simp] theorem doubleHyperbolicPlaneCycle_comp_zero :
    doubleHyperbolicPlaneCycle.comp 0 =
      orthogonalSumInr hyperbolicPlane hyperbolicPlane
        (hyperbolicPlaneBasis 0 - hyperbolicPlaneBasis 1) := by
  simp [doubleHyperbolicPlaneCycle]

/-- The second component of the cycle in `U ⊕ U` is `(e₁, f₂ - e₂)`. -/
@[simp] theorem doubleHyperbolicPlaneCycle_comp_one :
    doubleHyperbolicPlaneCycle.comp 1 =
      orthogonalSumInl hyperbolicPlane hyperbolicPlane (hyperbolicPlaneBasis 0) +
        orthogonalSumInr hyperbolicPlane hyperbolicPlane
          (hyperbolicPlaneBasis 1 - hyperbolicPlaneBasis 0) := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [doubleHyperbolicPlaneCycle, h]

end TauCeti.IntegralLattice
