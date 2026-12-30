/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.GroupTheory.Perm.KoszulSign
public import TauCeti.LinearAlgebra.PiTensorProduct.SignedDifferential

/-!
# Koszul-signed permutations of tensor factors

Let `G` be a `ℤ`-grading of a module `M` and `ι` a finite linear order. A permutation `σ` of `ι`
acts on the tensor power `⨂[R] _ : ι, M` by moving the factor in the slot `i` to the slot `σ i`,
with the Koszul sign of the exchanges this involves: on homogeneous factors `x i` of degrees `p i`,

```text
koszulReindex G σ (⨂ₜ i, x i) = σ.reindexKoszulSign p • ⨂ₜ i, x (σ⁻¹ i),
```

where `Equiv.Perm.reindexKoszulSign σ p` is the product of the signs `(-1) ^ (p i * p j)` over the
pairs `i < j` whose order `σ` reverses. Since the sign only depends on parities, the operator is
assembled from the parity projections of the factors.

These operators form an action of the permutation group (`koszulReindex_mul`), preserve the total
degree, are natural for factorwise maps of degree zero, and agree with the unsigned reindexing when
`M` is killed by two. Above all they commute with the Koszul-signed tensor differential
`TauCeti.PiTensorProduct.signedDifferential` built from a differential of degree one
(`signedDifferential_comp_koszulReindex`). The unsigned reindexing does not: moving an odd factor
past the differentiated one changes the sign of that summand. This is why the tensor power of a
complex over a ring in which `2 ≠ 0` carries the action of the symmetric group only with these
signs, as in the construction of the Evens norm on even-degree cohomology. On a pure tensor of
even factors the signs disappear (`koszulReindex_tprod_of_even`); in particular a diagonal tensor
of an even element is fixed.

## Main definitions

* `TauCeti.PiTensorProduct.koszulReindex G σ`: the Koszul-signed reindexing along `σ`.
* `TauCeti.PiTensorProduct.koszulReindexRepresentation G`: the resulting representation of
  `Equiv.Perm ι` on the tensor power.

## Main results

* `TauCeti.PiTensorProduct.koszulReindex_tprod_of_mem`: the value on a pure tensor of homogeneous
  factors.
* `TauCeti.PiTensorProduct.koszulReindex_mul` and `TauCeti.PiTensorProduct.koszulReindex_one`:
  the operators form an action of `Equiv.Perm ι`.
* `TauCeti.PiTensorProduct.koszulReindex_comp_map`: naturality for factorwise maps of degree zero.
* `TauCeti.PiTensorProduct.signedDifferential_comp_koszulReindex`: the commutation with the signed
  tensor differential.
* `TauCeti.PiTensorProduct.koszulReindex_eq_reindex`: when `M` is killed by two, the signs
  disappear.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Trans. Amer. Math. Soc. **108** (1963), §§2–5.
-/

public section

open scoped TensorProduct

namespace TauCeti.PiTensorProduct

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [Fintype ι] [LinearOrder ι] (G : InternalGrading R M ℤ)

/-- The **Koszul-signed reindexing** of the factors of a tensor power along a permutation `σ`. On
homogeneous factors `x i` of degrees `p i` it is
`⨂ₜ i, x i ↦ σ.reindexKoszulSign p • ⨂ₜ i, x (σ⁻¹ i)` (`koszulReindex_tprod_of_mem`). Since the
sign only depends on the parities of the degrees, it is the sum over the parity patterns `b` of the
reindexing of the parity components of pattern `b`, weighted by the sign of `b`. -/
noncomputable def koszulReindex (σ : Equiv.Perm ι) : Module.End R (⨂[R] _ : ι, M) :=
  ∑ b : ι → ZMod 2, ((σ.reindexKoszulSign b : ℤ) : R) •
    ((_root_.PiTensorProduct.reindex R (fun _ : ι ↦ M) σ).toLinearMap ∘ₗ
      _root_.PiTensorProduct.map fun i ↦ homogeneousComponent G.parity.piece (b i))

/-- The Koszul-signed reindexing is the sum over the parity patterns of the signed reindexing of
the parity components. -/
theorem koszulReindex_def (σ : Equiv.Perm ι) :
    koszulReindex G σ = ∑ b : ι → ZMod 2, ((σ.reindexKoszulSign b : ℤ) : R) •
      ((_root_.PiTensorProduct.reindex R (fun _ : ι ↦ M) σ).toLinearMap ∘ₗ
        _root_.PiTensorProduct.map fun i ↦ homogeneousComponent G.parity.piece (b i)) :=
  (rfl)

/-- On a pure tensor of homogeneous factors of degrees `p`, the Koszul-signed reindexing moves the
factor in the slot `i` to the slot `σ i`, with the reindexing sign of `p`. -/
theorem koszulReindex_tprod_of_mem (σ : Equiv.Perm ι) {p : ι → ℤ} {x : ι → M}
    (hx : ∀ i, x i ∈ G.piece (p i)) :
    koszulReindex G σ (_root_.PiTensorProduct.tprod R x) =
      σ.reindexKoszulSign p • _root_.PiTensorProduct.tprod R fun i ↦ x (σ.symm i) := by
  classical
  have hxi (i : ι) : x i ∈ G.parity.piece (p i : ZMod 2) := G.mem_coarsen_of_mem _ (hx i)
  -- Only the parity pattern of `x` survives the parity components.
  rw [koszulReindex_def, LinearMap.sum_apply, Finset.sum_eq_single fun i ↦ (p i : ZMod 2)]
  · have hx' : (fun i ↦ homogeneousComponent G.parity.piece (p i : ZMod 2) (x i)) = x :=
      funext fun i ↦ homogeneousComponent_apply_of_mem _ (hxi i)
    rw [LinearMap.smul_apply, LinearMap.comp_apply, _root_.PiTensorProduct.map_tprod, hx',
      LinearEquiv.coe_toLinearMap, _root_.PiTensorProduct.reindex_tprod,
      Int.cast_smul_eq_zsmul, ← Units.smul_def, Equiv.Perm.reindexKoszulSign_intCast]
  · intro b _ hb
    obtain ⟨i, hi⟩ : ∃ i, (p i : ZMod 2) ≠ b i := by
      by_contra! h
      exact hb (funext h).symm
    rw [LinearMap.smul_apply, LinearMap.comp_apply, _root_.PiTensorProduct.map_tprod,
      (_root_.PiTensorProduct.tprod R).map_coord_zero i
        (homogeneousComponent_apply_of_mem_ne _ (hxi i) hi), map_zero, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- On a pure tensor of factors of even degrees, the Koszul-signed reindexing is the unsigned
reindexing. -/
theorem koszulReindex_tprod_of_even (σ : Equiv.Perm ι) {p : ι → ℤ} {x : ι → M}
    (hx : ∀ i, x i ∈ G.piece (p i)) (hp : ∀ i, Even (p i)) :
    koszulReindex G σ (_root_.PiTensorProduct.tprod R x) =
      _root_.PiTensorProduct.tprod R fun i ↦ x (σ.symm i) := by
  rw [koszulReindex_tprod_of_mem G σ hx,
    σ.reindexKoszulSign_eq_one fun i ↦ (Int.negOnePow_even _ (hp i)), one_smul]

/-- The Koszul-signed reindexing along the identity permutation is the identity. -/
@[simp]
theorem koszulReindex_one : koszulReindex G (1 : Equiv.Perm ι) = LinearMap.id := by
  refine InternalGrading.piTensorProduct_ext (fun _ ↦ G) fun q ↦ ?_
  have hx (i : ι) : ((q i).2 : M) ∈ G.piece (q i).1 := (q i).2.property
  rw [koszulReindex_tprod_of_mem G 1 hx, Equiv.Perm.reindexKoszulSign_one, one_smul]
  simp [Equiv.Perm.one_def]

/-- **The Koszul-signed reindexings form an action** of the permutation group: reindexing along
`σ * τ` is reindexing along `τ` and then along `σ`. -/
theorem koszulReindex_mul (σ τ : Equiv.Perm ι) :
    koszulReindex G (σ * τ) = koszulReindex G σ ∘ₗ koszulReindex G τ := by
  refine InternalGrading.piTensorProduct_ext (fun _ ↦ G) fun q ↦ ?_
  have hx (i : ι) : ((q i).2 : M) ∈ G.piece (q i).1 := (q i).2.property
  rw [LinearMap.comp_apply, koszulReindex_tprod_of_mem G τ hx, map_zsmul_unit,
    koszulReindex_tprod_of_mem G σ (p := (fun i ↦ (q i).1) ∘ τ.symm) fun i ↦ hx (τ.symm i),
    koszulReindex_tprod_of_mem G (σ * τ) hx, Equiv.Perm.reindexKoszulSign_mul, smul_smul,
    mul_comm]
  simp [Equiv.Perm.mul_def]

/-- The **Koszul-signed permutation representation** of `Equiv.Perm ι` on the tensor power
`⨂[R] _ : ι, M` of a graded module: `σ` acts by the Koszul-signed reindexing along `σ`. -/
noncomputable def koszulReindexRepresentation :
    Representation R (Equiv.Perm ι) (⨂[R] _ : ι, M) where
  toFun := koszulReindex G
  map_one' := koszulReindex_one G
  map_mul' := koszulReindex_mul G

/-- The Koszul-signed permutation representation acts by `koszulReindex`. -/
@[simp]
theorem koszulReindexRepresentation_apply (σ : Equiv.Perm ι) :
    koszulReindexRepresentation G σ = koszulReindex G σ :=
  (rfl)

/-- The Koszul-signed reindexing preserves the total degree. -/
theorem isHomogeneous_koszulReindex (σ : Equiv.Perm ι) :
    LinearMap.IsHomogeneous (koszulReindex G σ) (totalDegreePiece ι fun _ ↦ G.piece)
      (totalDegreePiece ι fun _ ↦ G.piece) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro n z hz
  rw [add_zero]
  refine (totalDegreePiece_le_iff.2 ?_ : totalDegreePiece ι (fun _ ↦ G.piece) n ≤
    (totalDegreePiece ι (fun _ ↦ G.piece) n).comap (koszulReindex G σ)) hz
  intro p x hx hp
  rw [Submodule.mem_comap, koszulReindex_tprod_of_mem G σ hx, Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [← hp, ← Equiv.sum_comp σ.symm p]
  exact tprod_mem_totalDegreePiece fun i ↦ hx (σ.symm i)

/-- **Naturality.** Factorwise maps of degree zero intertwine the Koszul-signed reindexings, the
map of the slot `i` moving with its factor to the slot `σ i`. -/
theorem koszulReindex_comp_map {N : Type*} [AddCommGroup N] [Module R N]
    (H : InternalGrading R N ℤ) (f : ι → M →ₗ[R] N)
    (hf : ∀ i, LinearMap.IsHomogeneous (f i) G.piece H.piece 0) (σ : Equiv.Perm ι) :
    koszulReindex H σ ∘ₗ _root_.PiTensorProduct.map f =
      _root_.PiTensorProduct.map (fun i ↦ f (σ.symm i)) ∘ₗ koszulReindex G σ := by
  refine InternalGrading.piTensorProduct_ext (fun _ ↦ G) fun q ↦ ?_
  have hx (i : ι) : ((q i).2 : M) ∈ G.piece (q i).1 := (q i).2.property
  have hfx (i : ι) : f i (q i).2 ∈ H.piece (q i).1 := by
    simpa only [add_zero] using (hf i).map_mem (hx i)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, _root_.PiTensorProduct.map_tprod,
    koszulReindex_tprod_of_mem H σ hfx, koszulReindex_tprod_of_mem G σ hx, map_zsmul_unit,
    _root_.PiTensorProduct.map_tprod]

/-- When `M` is killed by two, the Koszul-signed reindexing is the unsigned reindexing. -/
theorem koszulReindex_eq_reindex (hM : ∀ x : M, x + x = 0) (σ : Equiv.Perm ι) :
    koszulReindex G σ = (_root_.PiTensorProduct.reindex R (fun _ : ι ↦ M) σ).toLinearMap := by
  refine InternalGrading.piTensorProduct_ext (fun _ ↦ G) fun q ↦ ?_
  have hx (i : ι) : ((q i).2 : M) ∈ G.piece (q i).1 := (q i).2.property
  rw [koszulReindex_tprod_of_mem G σ hx, LinearEquiv.coe_toLinearMap,
    _root_.PiTensorProduct.reindex_tprod]
  rcases Int.units_eq_one_or (σ.reindexKoszulSign fun i ↦ (q i).1) with h | h
  · rw [h, one_smul]
  -- A sign `-1` needs an inversion, so there is a slot, and that slot kills twice every tensor.
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [Equiv.Perm.reindexKoszulSign_def] at h
  have h2 := _root_.PiTensorProduct.smul_eq_zero_of_forall_smul_eq_zero
    (_root_.PiTensorProduct.tprod R fun i ↦ ((q (σ.symm i)).2 : M)) i (r := (2 : R))
    fun m ↦ by rw [two_smul, hM]
  rw [h, Units.neg_smul, one_smul, neg_eq_iff_add_eq_zero, ← two_smul R, h2]

/-- **The Koszul-signed reindexing commutes with the signed tensor differential** of a
differential of degree one. -/
theorem signedDifferential_comp_koszulReindex (d : Module.End R M)
    (hd : LinearMap.IsHomogeneous d G.piece G.piece 1) (σ : Equiv.Perm ι) :
    signedDifferential (fun _ : ι ↦ G) (fun _ ↦ d) ∘ₗ koszulReindex G σ =
      koszulReindex G σ ∘ₗ signedDifferential (fun _ : ι ↦ G) (fun _ ↦ d) := by
  classical
  refine InternalGrading.piTensorProduct_ext (fun _ ↦ G) fun q ↦ ?_
  set p : ι → ℤ := fun i ↦ (q i).1
  set x : ι → M := fun i ↦ (q i).2
  have hx (i : ι) : x i ∈ G.piece (p i) := (q i).2.property
  clear_value p x
  have hdx (i : ι) : d (x i) ∈ G.piece (p i + 1) := hd.map_mem (hx i)
  -- Differentiating the slot `i` raises the degree of that slot by one.
  have hux (i j : ι) : Function.update x i (d (x i)) j ∈
      G.piece (Function.update p i (p i + 1) j) := by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hdx j
    · simpa [hj] using hx j
  rw [LinearMap.comp_apply, LinearMap.comp_apply, koszulReindex_tprod_of_mem G σ hx,
    map_zsmul_unit, signedDifferential_tprod_of_mem _ _ (p := fun i ↦ p (σ.symm i))
      fun i ↦ hx (σ.symm i),
    signedDifferential_tprod_of_mem _ _ hx, map_sum, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
    Finset.smul_sum, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, koszulReindex_tprod_of_mem G σ (hux i), Units.smul_def,
    ← Int.cast_smul_eq_zsmul R]
  -- The two pure tensors agree: the differentiated factor moves to the slot `σ i`.
  have htprod : (fun j ↦ Function.update x i (d (x i)) (σ.symm j)) =
      Function.update (fun j ↦ x (σ.symm j)) (σ i) (d (x (σ.symm (σ i)))) := by
    have h := Function.update_comp_equiv x σ.symm i (d (x i))
    rw [Equiv.symm_symm] at h
    rw [Equiv.symm_apply_apply]
    exact h
  rw [htprod]
  -- The signs agree by `Equiv.Perm.reindexKoszulSign_update_add_one_mul`, read in `R`.
  have hsign := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R))
    (σ.reindexKoszulSign_update_add_one_mul p i)
  have hprod : ∏ j with j < σ i, (((p (σ.symm j)).negOnePow : ℤ) : R) =
      ∏ j with σ j < σ i, (((p j).negOnePow : ℤ) : R) :=
    (Finset.prod_equiv σ (by simp) (by simp)).symm
  rw [hprod, smul_smul, smul_smul, mul_comm (∏ j with j < i, _)]
  congr 1
  simpa [Int.negOnePow_def] using hsign.symm

end TauCeti.PiTensorProduct
