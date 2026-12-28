/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-!
# Weight spaces of a base-changed comodule

Let `C` be a coalgebra over `k`, `M` a `C`-comodule and `K` a commutative `k`-algebra. The scalar
extension `K ⊗[k] M` is a comodule over `K ⊗[k] C`, so it has a weight space for each group-like
element of `K ⊗[k] C`. For a homomorphism `L → K` of `k`-algebras the map `L ⊗[k] M → K ⊗[k] M`
carries weight vectors to weight vectors. If `C` is projective and `K` is flat over `k`, for
instance if `k` is a field, every group-like element of `K ⊗[k] C` is the weight of an element of
`K ⊗[k] N` for some finitely generated subcomodule `N` of the regular comodule `C`.

## Main results

* `TauCeti.Comodule.rTensor_mem_groupLikeWeightSpace`: weight vectors remain weight vectors under a
  homomorphism of the algebras of scalars.
* `TauCeti.Comodule.exists_finite_subcomodule_mem_groupLikeWeightSpace`: every group-like element of
  `K ⊗[k] C` is a weight vector, of weight itself, in the scalar extension of a finitely generated
  subcomodule of the regular comodule.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section AlgHom

variable {k L K C M : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring K]
  [Algebra k K] [AddCommMonoid C] [Module k C] [Coalgebra k C] [AddCommMonoid M]
  [Module k M] [Comodule k C M]

/-- A homomorphism `f : L → K` of `k`-algebras carries a weight vector of `L ⊗[k] M` to a weight
vector of `K ⊗[k] M`, of weight the image of the group-like element. -/
theorem rTensor_mem_groupLikeWeightSpace (f : L →ₐ[k] K) {χ : GroupLike L (L ⊗[k] C)}
    {ψ : GroupLike K (K ⊗[k] C)} (hψ : ψ.val = f.toLinearMap.rTensor C χ.val) {x : L ⊗[k] M}
    (hx : letI := baseChange (R := k) (H := C) (M := M) L
      x ∈ GroupLike.weightSpace (M := L ⊗[k] M) χ) :
    letI := baseChange (R := k) (H := C) (M := M) K
    f.toLinearMap.rTensor M x ∈ GroupLike.weightSpace (M := K ⊗[k] M) ψ := by
  let _ := baseChange (R := k) (H := C) (M := M) L
  let _ := baseChange (R := k) (H := C) (M := M) K
  rw [GroupLike.mem_weightSpace, baseChange_coact] at hx ⊢
  rw [baseChangeCoact_rTensor, hx, TensorProduct.map_tmul, hψ, LinearMap.coe_baseChangeₛₗ_id,
    LinearMap.coe_baseChangeₛₗ_id]

end AlgHom

section Regular

variable {k C K : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [Module.Projective k C] [CommSemiring K] [Algebra k K] [Module.Flat k K]

/-- **Characters occur in finitely generated representations.** Let `C` be projective and `K` flat
over `k`. For a group-like element `χ` of `K ⊗[k] C` there is a finitely generated subcomodule `N`
of the regular comodule `C` such that `χ` is the image of an element of `K ⊗[k] N`, and this element
has weight `χ`. -/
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

end Regular

end TauCeti.Comodule
