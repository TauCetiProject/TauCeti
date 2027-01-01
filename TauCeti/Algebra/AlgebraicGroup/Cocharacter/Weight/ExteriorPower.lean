/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.ComoduleAlgebra
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.BaseChange
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.LinearAlgebra.Alternating.BaseChange

/-!
# Weights in exterior powers

Let `l` be a cocharacter with coordinate map `H →ₐc[R] LaurentPolynomial R`, and `V` an
`H`-comodule. The exterior algebra of `V` is an algebra with a multiplicative and unital
`H`-coaction, so weights add in its products
(`BialgHom.gradedMonoid_cocharacterWeightSpace_of_isRightComoduleAlgebra`). Hence a wedge
`v₁ ∧ ⋯ ∧ vₙ` of weight vectors is a weight vector of the exterior power `⋀ⁿ V`, and its weight is
the sum of the weights of the `vᵢ` (`BialgHom.ιMulti_mem_cocharacterWeightSpace`).

For a cocharacter of the base change of the group to an `R`-algebra `S`, the same holds for the
wedge over `S` of weight vectors of `S ⊗ V`, read in `S ⊗ ⋀ⁿ V`
(`BialgHom.baseChangeEquiv_symm_ιMulti_mem_cocharacterWeightSpace`). Hence a wedge of vectors in
the steps `wtᵢ` of the weight filtration of `S ⊗ V` lies in step `∑ᵢ wtᵢ`
(`BialgHom.baseChangeEquiv_symm_ιMulti_mem_weightFiltration`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open TauCeti

namespace BialgHom

variable {R H V : Type*} [CommRing R] [CommSemiring H] [Bialgebra R H]
  [AddCommGroup V] [Module R V] [Comodule R H V] (l : H →ₐc[R] LaurentPolynomial R)

attribute [local instance] Comodule.exteriorPower Comodule.exteriorAlgebra

/-- **Weights add in an exterior power.** The wedge of vectors of weights `wt i` has weight
`∑ i, wt i`. -/
theorem ιMulti_mem_cocharacterWeightSpace {n : ℕ} {v : Fin n → V} {wt : Fin n → ℤ}
    (hv : ∀ i, v i ∈ l.cocharacterWeightSpace V (wt i)) :
    exteriorPower.ιMulti R n v ∈ l.cocharacterWeightSpace (⋀[R]^n V) (∑ i, wt i) := by
  have hι (i : Fin n) : ExteriorAlgebra.ι R (v i) ∈
      l.cocharacterWeightSpace (ExteriorAlgebra R V) (wt i) := by
    simpa only [Comodule.Hom.exteriorAlgebraι_apply] using
      l.map_mem_cocharacterWeightSpace (Comodule.Hom.exteriorAlgebraι R H V) (hv i)
  have hgraded : SetLike.GradedMonoid (l.cocharacterWeightSpace (ExteriorAlgebra R V)) :=
    l.gradedMonoid_cocharacterWeightSpace_of_isRightComoduleAlgebra
      (Comodule.isRightComoduleAlgebra_exteriorAlgebra R H V)
  -- The exterior power is a subcomodule of the exterior algebra.
  rw [l.cocharacterWeightSpace_eq_comap_of_injective (Comodule.Hom.exteriorPowerSubtype R H V n)
    fun x y h ↦ by simpa using h]
  simpa [ExteriorAlgebra.ιMulti_apply, List.sum_ofFn] using
    SetLike.list_prod_ofFn_mem_graded _ _ hι

section BaseChange

open scoped TensorProduct

attribute [local instance] Comodule.baseChange

variable {S : Type*} [CommRing S] [Algebra R S] (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S)

/-- **Weights of a scalar extension in terms of the original representation.** Let `l` be a
cocharacter over `S` of the base-changed group. It is a point of the original group with values in
`S[T;T⁻¹]`, and a vector of `S ⊗[R] V` has weight `n` exactly when this point multiplies its image
in `S[T;T⁻¹] ⊗[R] V` by `Tⁿ`. -/
theorem mem_cocharacterWeightSpace_baseChange_iff_endOfPoint {n : ℤ} {u : S ⊗[R] V} :
    u ∈ l.cocharacterWeightSpace (S ⊗[R] V) n ↔
      Comodule.endOfPoint V
          ((AlgHom.liftEquiv R S H (LaurentPolynomial S)).symm l.toAlgHom)
          ((IsScalarTower.toAlgHom R S (LaurentPolynomial S)).toLinearMap.rTensor V u) =
        (LaurentPolynomial.T n : LaurentPolynomial S) •
          (IsScalarTower.toAlgHom R S (LaurentPolynomial S)).toLinearMap.rTensor V u := by
  rw [mem_cocharacterWeightSpace_iff_endOfPoint,
    ← Comodule.endOfPoint_liftEquiv_one_tmul_eq_tmul_iff, Equiv.apply_symm_apply]

/-- **Weights add in a wedge over an extension of scalars.** Let `l` be a cocharacter over `S`. The
wedge over `S` of vectors of `S ⊗[R] V` of weights `wt i`, read in `S ⊗[R] ⋀[R]^n V`, has weight
`∑ i, wt i`. -/
theorem baseChangeEquiv_symm_ιMulti_mem_cocharacterWeightSpace {n : ℕ} {u : Fin n → S ⊗[R] V}
    {wt : Fin n → ℤ} (hu : ∀ i, u i ∈ l.cocharacterWeightSpace (S ⊗[R] V) (wt i)) :
    (exteriorPower.baseChangeEquiv R V S n).symm (exteriorPower.ιMulti S n u) ∈
      l.cocharacterWeightSpace (S ⊗[R] ⋀[R]^n V) (∑ i, wt i) := by
  simp only [mem_cocharacterWeightSpace_baseChange_iff_endOfPoint] at hu ⊢
  rw [exteriorPower.rTensor_baseChangeEquiv_symm_ιMulti,
    ← exteriorPower.baseChangeEquiv_symm_map_endOfPoint, exteriorPower.map_apply_ιMulti,
    ← map_smul, LaurentPolynomial.T_sum, ← AlternatingMap.map_smul_univ]
  simp only [Function.comp_def, hu]

/-- **The weight filtration on a wedge over an extension of scalars.** Let `l` be a cocharacter over
`S`. If `u i` lies in step `wt i` of the weight filtration of `S ⊗[R] V`, the wedge over `S` of the
`u i`, read in `S ⊗[R] ⋀[R]^n V`, lies in step `∑ i, wt i`. -/
theorem baseChangeEquiv_symm_ιMulti_mem_weightFiltration {n : ℕ} {u : Fin n → S ⊗[R] V}
    {wt : Fin n → ℤ} (hu : ∀ i, u i ∈ l.weightFiltration (S ⊗[R] V) (wt i)) :
    (exteriorPower.baseChangeEquiv R V S n).symm (exteriorPower.ιMulti S n u) ∈
      l.weightFiltration (S ⊗[R] ⋀[R]^n V) (∑ i, wt i) := by
  -- expand every `u i` into its weight components
  obtain ⟨s, hs⟩ := (Filter.eventually_all.2 fun i ↦
    l.eventually_sum_cocharacterWeightProj (u i)).exists
  rw [← funext hs, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum_finset, map_sum]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  by_cases hr : ∀ i, wt i ≤ r i
  · exact l.cocharacterWeightSpace_le_weightFiltration _ (Finset.sum_le_sum fun i _ ↦ hr i)
      (l.baseChangeEquiv_symm_ιMulti_mem_cocharacterWeightSpace fun i ↦
        l.cocharacterWeightProj_mem _ _)
  · obtain ⟨i, hi⟩ := not_forall.1 hr
    rw [MultilinearMap.map_coord_zero _ i
      (l.mem_weightFiltration_iff.1 (hu i) _ (not_le.1 hi)), map_zero]
    exact zero_mem _

end BaseChange

end BialgHom
