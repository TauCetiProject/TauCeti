/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Decomposition
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.ScalarAut
public import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Point actions on weight spaces and character values

Let `H` be a coalgebra and algebra over a commutative semiring `k`, `M` an `H`-comodule and `K` a
commutative `k`-algebra. A `K`-valued point `f : H →ₐ[k] K` acts on `K ⊗[k] M` by
`TauCeti.Comodule.endOfPoint`. After base change, `K ⊗[k] M` is a comodule over the coalgebra
`K ⊗[k] H`, and the group-like elements `χ` of `K ⊗[k] H` are the characters of the group
defined over `K`. This file shows that `f` acts on the `χ`-weight space of `K ⊗[k] M` by
multiplication by the value `f(χ)` of `χ` at `f`, that is, by the image of `χ` under the
`K`-linear extension `K ⊗[k] H → K` of `f`.

Two consequences relate eigenvalues of points to character values.

* If `k` and `K` are fields and `K ⊗[k] H` is spanned by its group-like elements, as for the
  coordinate algebra of a group of multiplicative type and `K` an algebraically closed field,
  every eigenvalue of `f` on `K ⊗[k] M` is the value of a character at `f`: the weight spaces
  span `K ⊗[k] M`, and eigenspaces for distinct eigenvalues are independent.
* Conversely, if `k` is a field and `K` is nontrivial, the value of any character at `f` is an
  eigenvalue of `f` on some finite-dimensional comodule, namely on a finite-dimensional
  subcomodule of the regular comodule `H` whose scalar extension contains `χ`; there `χ` is an
  eigenvector.

So, for a group of multiplicative type, the eigenvalues of a point in all finite-dimensional
representations are exactly the values of the geometric characters at that point. If the group
already splits over an intermediate field `L` of `k → K`, the characters are defined over `L`,
so the eigenvalues of an `L`-point, viewed as a `K`-point, are values of characters over `L` and
lie in `L`.

## Main declarations

* `TauCeti.Comodule.endOfPoint_eq_comp_baseChangeCoact`: the action of a point is the base-changed
  coaction followed by the extended point on the coefficient factor.
* `TauCeti.Comodule.endOfPoint_eq_smul_of_mem_weightSpace`: a point acts on the `χ`-weight space
  by the value of `χ`.
* `TauCeti.Comodule.iterate_endOfPoint_semilinearMap_mem_groupLikeWeightSpace`: the `m`-th iterate
  of `f ∘ (σ ⊗ id)`, for an automorphism `σ` of `K`, maps the weight space of `χ` into that of
  `σᵐ χ`.
* `TauCeti.Comodule.exists_liftEquiv_eq_of_hasEigenvalue_endOfPoint`: over a group-like-spanned
  base change, every eigenvalue of a point is a character value.
* `TauCeti.Comodule.exists_finite_subcomodule_mem_groupLikeWeightSpace`: every group-like element
  of `K ⊗[k] H` is a weight vector of a finite-dimensional subcomodule of the regular comodule.
* `TauCeti.Comodule.exists_finite_subcomodule_mem_groupLikeWeightSpace_smul_eq`: if an automorphism
  of `K` fixes the group-like element, this weight vector is fixed too.
* `TauCeti.Comodule.exists_hasEigenvalue_endOfPoint_liftEquiv`: every character value is an
  eigenvalue on a finite-dimensional subcomodule of the regular comodule.
* `TauCeti.Comodule.exists_algebraMap_liftEquiv_eq_of_hasEigenvalue_endOfPoint`: over a
  splitting field `L`, every eigenvalue of an `L`-point is the value of a character over `L`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.12.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §2.2.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section CommSemiring

variable {k H M K : Type*} [CommSemiring k] [Semiring H] [Algebra k H] [Coalgebra k H]
  [AddCommMonoid M] [Module k M] [Comodule k H M] [CommSemiring K] [Algebra k K]

/-- The action of a `K`-point `f` on `K ⊗[k] M` is the base-changed coaction
`K ⊗[k] M → (K ⊗[k] M) ⊗[K] (K ⊗[k] H)`, followed by the `K`-linear extension of `f` on the
coefficient factor. -/
theorem endOfPoint_eq_comp_baseChangeCoact (f : H →ₐ[k] K) :
    endOfPoint M f = (TensorProduct.rid K (K ⊗[k] M)).toLinearMap ∘ₗ
      (AlgHom.liftEquiv k K H K f).toLinearMap.lTensor (K ⊗[k] M) ∘ₗ
        baseChangeCoact (R := k) (H := H) K := by
  refine TensorProduct.AlgebraTensorModule.ext fun a m ↦ ?_
  simp only [endOfPoint_tmul, LinearMap.coe_comp, Function.comp_apply, baseChangeCoact_tmul,
    LinearEquiv.coe_toLinearMap]
  induction coact (R := k) (C := H) m using TensorProduct.inductionOn with
  | tmul n h => simp [TensorProduct.smul_tmul', mul_comm]
  | add x y hx hy => simp only [map_add, smul_add, TensorProduct.tmul_add, hx, hy]

/-- **A point acts on a weight space by the value of its character.** If `v ∈ K ⊗[k] M` lies in
the weight space of a group-like element `χ` of `K ⊗[k] H`, then a `K`-point `f` of `H` acts on
`v` by multiplication by `f(χ)`. -/
theorem endOfPoint_eq_smul_of_mem_weightSpace (f : H →ₐ[k] K) {χ : GroupLike K (K ⊗[k] H)}
    {v : K ⊗[k] M}
    (hv : letI := baseChange (R := k) (H := H) (M := M) K
      v ∈ GroupLike.weightSpace (M := K ⊗[k] M) χ) :
    endOfPoint M f v = AlgHom.liftEquiv k K H K f χ • v := by
  let _ := baseChange (R := k) (H := H) (M := M) K
  rw [GroupLike.mem_weightSpace, baseChange_coact] at hv
  rw [endOfPoint_eq_comp_baseChangeCoact, LinearMap.comp_apply, LinearMap.comp_apply, hv]
  simp

/-- Let `Φ = f ∘ (σ ⊗ id)` be the `σ`-semilinear endomorphism of `K ⊗[k] M` given by a `K`-point `f`
and an automorphism `σ` of `K` over `k`. Then `Φ ^ m` maps the weight space of `χ` into the weight
space of `σᵐ χ`. -/
theorem iterate_endOfPoint_semilinearMap_mem_groupLikeWeightSpace (σ : K ≃ₐ[k] K) (f : H →ₐ[k] K)
    {χ : GroupLike K (K ⊗[k] H)} {v : K ⊗[k] M}
    (hv : letI := baseChange (R := k) (H := H) (M := M) K
      v ∈ GroupLike.weightSpace (M := K ⊗[k] M) χ) (m : ℕ) :
    letI := baseChange (R := k) (H := H) (M := M) K
    (endOfPoint M f ∘ₛₗ ScalarAut.semilinearMap σ)^[m] v ∈
      GroupLike.weightSpace (M := K ⊗[k] M) (σ ^ m • χ) := by
  let _ := baseChange (R := k) (H := H) (M := M) K
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    have h := smul_mem_groupLikeWeightSpace σ ih
    rw [Function.iterate_succ_apply', LinearMap.comp_apply, ScalarAut.semilinearMap_apply,
      endOfPoint_eq_smul_of_mem_weightSpace _ h, pow_succ', mul_smul]
    exact Submodule.smul_mem _ _ h

end CommSemiring

section Field

variable {k H M K : Type*} [Field k] [Ring H] [Algebra k H] [Coalgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M] [Field K] [Algebra k K]

/-- **Over a group-like-spanned base change, eigenvalues of points are character values.** If the
group-like elements span `K ⊗[k] H`, every eigenvalue of a `K`-point `f` on `K ⊗[k] M` is the value
`f(χ)` of a group-like element `χ` of `K ⊗[k] H`. -/
theorem exists_liftEquiv_eq_of_hasEigenvalue_endOfPoint
    (hH : Subcoalgebra.groupLikeSetSpan (R := K) (C := K ⊗[k] H) Set.univ = ⊤)
    (f : H →ₐ[k] K) {μ : K} (hμ : Module.End.HasEigenvalue (endOfPoint M f) μ) :
    ∃ χ : GroupLike K (K ⊗[k] H), AlgHom.liftEquiv k K H K f χ = μ := by
  let _ := baseChange (R := k) (H := H) (M := M) K
  by_contra! hne
  -- Every weight space lies in an eigenspace for an eigenvalue different from `μ`.
  have hle : (⊤ : Submodule K (K ⊗[k] M)) ≤
      ⨆ (ν : K) (_ : ν ≠ μ), Module.End.eigenspace (endOfPoint M f) ν := by
    rw [← iSup_groupLikeWeightSpace_eq_top (M := K ⊗[k] M) hH]
    refine iSup_le fun χ v hv ↦ ?_
    refine Submodule.mem_iSup_of_mem (AlgHom.liftEquiv k K H K f χ)
      (Submodule.mem_iSup_of_mem (hne χ) ?_)
    rw [Module.End.mem_eigenspace_iff]
    exact endOfPoint_eq_smul_of_mem_weightSpace f hv
  have hdisj := (Module.End.eigenspaces_iSupIndep (endOfPoint M f)) μ
  exact hμ (eq_bot_iff.mpr fun v hv ↦ (Submodule.disjoint_def.mp hdisj) v hv
    (hle Submodule.mem_top))

end Field

section Regular

variable {k C K : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C] [CommRing K]
  [Algebra k K]

/-- **Characters occur in finite-dimensional representations.** For a group-like element `χ` of
`K ⊗[k] C` there is a finite-dimensional subcomodule `N` of the regular comodule `C` such that `χ`
is the image of an element of `K ⊗[k] N`, and this element has weight `χ`. -/
theorem exists_finite_subcomodule_mem_groupLikeWeightSpace (χ : GroupLike K (K ⊗[k] C)) :
    ∃ N : Subcomodule k C C, Module.Finite k N ∧
      letI := baseChange (R := k) (H := C) (M := N) K
      ∃ x ∈ GroupLike.weightSpace (M := K ⊗[k] N) χ, N.subtype.toLinearMap.baseChange K x = χ := by
  obtain ⟨N, hN, hχ⟩ := Subcomodule.exists_finite_subcomodule_subset_range (R := k) (C := C)
    {(χ : K ⊗[k] C)} (Set.finite_singleton _)
  obtain ⟨x, hx⟩ := hχ rfl
  refine ⟨N, hN, x, ?_, hx⟩
  let _ := baseChange (R := k) (H := C) (M := N) K
  let _ := baseChange (R := k) (H := C) (M := C) K
  have hι : Function.Injective (N.subtype.baseChange K).toLinearMap := by
    rw [Hom.baseChange_toLinearMap]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ N.subtype_injective
  have hcoact : baseChangeCoact (R := k) (H := C) (M := C) K = Coalgebra.comul := by
    rw [← baseChange_coact, baseChange_self, instSelf_coact]
  rw [GroupLike.mem_weightSpace]
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := K ⊗[k] C) _ hι
  rw [LinearMap.rTensor_def, Hom.map_coact_apply, baseChange_coact, hcoact,
    ← Hom.coe_toLinearMap, Hom.baseChange_toLinearMap, TensorProduct.map_tmul, hx,
    χ.isGroupLikeElem_val.comul_eq_tmul_self, LinearMap.id_apply]

/-- If an automorphism `σ` of `K` over `k` fixes the group-like element `χ` of `K ⊗[k] C`, there is
a finite-dimensional subcomodule `N` of the regular comodule `C` such that `K ⊗[k] N` contains a
nonzero vector of weight `χ` which is fixed by `σ`. -/
theorem exists_finite_subcomodule_mem_groupLikeWeightSpace_smul_eq [Nontrivial K] {σ : K ≃ₐ[k] K}
    {χ : GroupLike K (K ⊗[k] C)} (hχ : σ • χ = χ) :
    ∃ N : Subcomodule k C C, Module.Finite k N ∧
      letI := baseChange (R := k) (H := C) (M := N) K
      ∃ x ∈ GroupLike.weightSpace (M := K ⊗[k] N) χ, x ≠ 0 ∧ σ • x = x := by
  obtain ⟨N, hN, x, hx, hxχ⟩ := exists_finite_subcomodule_mem_groupLikeWeightSpace χ
  refine ⟨N, hN, x, hx, ?_, ?_⟩
  · rintro rfl
    exact χ.isGroupLikeElem_val.ne_zero (by rw [← hxχ, map_zero])
  · refine Module.Flat.lTensor_preserves_injective_linearMap _ N.subtype_injective ?_
    rw [← LinearMap.baseChange_eq_lTensor,
      ScalarAut.map_smul_eq_of_forall_one_tmul σ _ (ScalarAut.semilinearMap σ) (fun _ ↦ by
        rw [LinearMap.baseChange_tmul, ScalarAut.semilinearMap_apply, ScalarAut.smul_tmul,
          map_one]),
      hxχ, ScalarAut.semilinearMap_apply, ← ScalarAut.val_smul, hχ]

end Regular

section Ring

variable {k H K : Type*} [Field k] [Ring H] [Algebra k H] [Coalgebra k H] [CommRing K]
  [Nontrivial K] [Algebra k K]

/-- **Character values are eigenvalues.** For a `K`-point `f` of `H` and a group-like element `χ`
of `K ⊗[k] H`, the value `f(χ)` is an eigenvalue of `f` on some finite-dimensional subcomodule of
the regular comodule `H`: on a subcomodule whose scalar extension contains `χ`, the vector `χ` is
an eigenvector. -/
theorem exists_hasEigenvalue_endOfPoint_liftEquiv (f : H →ₐ[k] K) (χ : GroupLike K (K ⊗[k] H)) :
    ∃ N : Subcomodule k H H, Module.Finite k N ∧
      Module.End.HasEigenvalue (endOfPoint N f) (AlgHom.liftEquiv k K H K f χ) := by
  obtain ⟨N, hN, v, hvχ, hv⟩ := exists_finite_subcomodule_mem_groupLikeWeightSpace χ
  refine ⟨N, hN, Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, ?_⟩⟩
  · rw [Module.End.mem_eigenspace_iff]
    exact endOfPoint_eq_smul_of_mem_weightSpace f hvχ
  · rintro rfl
    simp only [map_zero] at hv
    exact χ.isGroupLikeElem_val.ne_zero hv.symm

end Ring

section Tower

variable {k H M L K : Type*} [Field k] [CommRing H] [Bialgebra k H] [AddCommGroup M] [Module k M]
  [Comodule k H M] [Field L] [Algebra k L] [Field K] [Algebra k K] [Algebra L K]
  [IsScalarTower k L K]

/-- **Eigenvalues of points of a split group are character values over the splitting field.**
If `L ⊗[k] H` is spanned by its group-like elements, then every eigenvalue of an `L`-point `g`,
viewed as a `K`-point through `L → K`, is the image of the value `g(ψ) ∈ L` of a group-like element
`ψ` of `L ⊗[k] H`, a character defined over `L`. In particular it lies in the image of `L`. -/
theorem exists_algebraMap_liftEquiv_eq_of_hasEigenvalue_endOfPoint
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (g : H →ₐ[k] L) {μ : K}
    (hμ : Module.End.HasEigenvalue (endOfPoint M ((IsScalarTower.toAlgHom k L K).comp g)) μ) :
    ∃ ψ : GroupLike L (L ⊗[k] H), algebraMap L K (AlgHom.liftEquiv k L H L g ψ) = μ := by
  obtain ⟨χ, rfl⟩ := exists_liftEquiv_eq_of_hasEigenvalue_endOfPoint
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mpr
      (span_groupLike_eq_top_of_scalarTower hspan)) _ hμ
  -- The character `χ` over `K` is the extension of a character `ψ` over `L`.
  obtain ⟨ψ, rfl⟩ := (groupLikeScalarTowerEquiv (K := K) hspan).surjective χ
  refine ⟨ψ, ?_⟩
  rw [val_groupLikeScalarTowerEquiv]
  exact (g.liftEquiv_rTensor_apply (IsScalarTower.toAlgHom k L K) (IsScalarTower.toAlgHom k L K)
    (fun _ ↦ rfl) _).symm

end Tower

end TauCeti.Comodule
