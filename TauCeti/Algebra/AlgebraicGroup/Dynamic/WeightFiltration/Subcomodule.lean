/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Subcomodule
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability

/-!
# Stable submodules of the cocharacter filtration

For a representation `V` of an affine group and a cocharacter `l`, the decreasing filtration
`Fᵃ V` is the sum of the weight spaces of weights at least `a`. The dynamic parabolic `P(l)`
preserves each `Fᵃ V` (`BialgHom.parabolicWeightFiltration`) and its dynamic Levi `Z(l)` preserves
each weight space (`BialgHom.leviWeightSpace`). Both statements use the coactions of the subgroup
schemes and hold over a commutative ring without any finiteness hypothesis on the representation.

On points, every element of `P(l)` maps the scalar extension of each `Fᵃ V` onto itself
(`BialgHom.map_endOfPoint_baseChange_weightFiltration_of_mem_parabolic`), and every element of
`Z(l)` maps that of each weight space onto itself
(`BialgHom.map_endOfPoint_baseChange_cocharacterWeightSpace_of_mem_levi`). Both are cases of
`TauCeti.Subcomodule.map_endOfPoint_baseChange_of_mem_quotientPointsSubgroup`, for a subcomodule of
the restriction to any closed subgroup.

For a subgroup `K`, stability of a submodule `W` means that
the restricted coaction sends `W` into the image of `W ⊗ O(K) → V ⊗ O(K)`. This condition
requires no flatness assumption. The bundled `TauCeti.Subcomodule` records this stability.

To equip the carrier of a stable submodule with the inherited coaction,
`TauCeti.Subcomodule.instComodule` assumes that `O(K)` is flat over the base. This makes
the tensored inclusion injective. The graded projection in
`TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Graded` uses these inherited
coactions, with the Levi action inflated to the parabolic.

## References

* J. S. Milne, *Algebraic Groups*, corrected printing (2022), Theorem 25.12(b)(i)–(iii),
  pp. 550–551, for the reductive group case.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv

namespace BialgHom

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The sum of the weight spaces of weights at least `a` as a `P(l)`-stable submodule of `V`. -/
noncomputable def parabolicWeightFiltration (a : ℤ) :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
    Subcomodule R (CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l)) V :=
  letI := Comodule.Corestrict (M := V)
    (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
  Subcomodule.ofSubmodule (l.weightFiltration V a) fun v hv ↦ by
    let q := (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
    have hq : ∀ h ∈ parabolicDefiningHopfIdeal l, q.toLinearMap h = 0 := by
      simp only [q, CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom]
      exact fun h ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff (.of R H) _ h).mpr
    rw [Comodule.corestrict_coact_apply, ← LinearMap.rTensor_def]
    obtain ⟨s, hs⟩ := (l.eventually_sum_cocharacterWeightProj_rTensor
      (TensorProduct.map LinearMap.id q.toLinearMap (Comodule.coact v))).exists
    rw [← hs]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rcases le_or_gt a m with hm | hm
    · exact l.rTensor_cocharacterWeightProj_mem_range
        (l.cocharacterWeightSpace_le_weightFiltration V hm) _
    · -- The weight-`m` component of the input vanishes, so the same holds after restriction.
      have h := l.map_cocharacterWeightProj_coact_of_mem_weightFiltration hq
        (l.weightFiltration_antitone V hm.le hv)
      rw [l.mem_weightFiltration_iff.mp hv m hm, map_zero, map_zero] at h
      rw [LinearMap.rTensor_map, LinearMap.comp_id, h]
      exact Submodule.zero_mem _

-- Use the subcomodule simplification rules before simplifying the corestriction maps.
/-- The underlying submodule of the parabolic step is the filtration step at the same cutoff. -/
@[simp↓]
theorem parabolicWeightFiltration_toSubmodule (a : ℤ) :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
    (l.parabolicWeightFiltration V a).toSubmodule = l.weightFiltration V a :=
  (rfl)

variable {V} in
/-- Membership in the parabolic subcomodule is membership in the filtration step. -/
@[simp↓]
theorem mem_parabolicWeightFiltration {a : ℤ} {v : V} :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (parabolicDefiningHopfIdeal l)).hom.toCoalgHom
    v ∈ l.parabolicWeightFiltration V a ↔ v ∈ l.weightFiltration V a :=
  (Iff.rfl)

/-- The individual weight space of weight `a` as a `Z(l)`-stable submodule of `V`. -/
noncomputable def leviWeightSpace (a : ℤ) :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
    Subcomodule R (CommHopfAlgCat.quotient (.of R H) (leviDefiningHopfIdeal l)) V :=
  letI := Comodule.Corestrict (M := V)
    (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
  Subcomodule.ofSubmodule (l.cocharacterWeightSpace V a) fun v hv ↦ by
    -- Projection to the input weight recovers the entire restricted coaction.
    let q := (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
    rw [Comodule.corestrict_coact_apply, ← LinearMap.rTensor_def, ← LinearMap.lTensor_def]
    have h := l.map_cocharacterWeightProj_coact_of_mem_cocharacterWeightSpace q.toLinearMap hv 0
    rw [add_zero, l.mkQuotient_leviDefiningHopfIdeal_comp_conjugationCoeff_zero] at h
    rw [← h, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
    exact l.rTensor_cocharacterWeightProj_mem_range le_rfl _

/-- The Levi subcomodule has the original weight space as its underlying submodule. -/
@[simp↓]
theorem leviWeightSpace_toSubmodule (a : ℤ) :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
    (l.leviWeightSpace V a).toSubmodule = l.cocharacterWeightSpace V a :=
  (rfl)

variable {V} in
/-- Membership in the Levi subcomodule is membership in the weight space. -/
@[simp↓]
theorem mem_leviWeightSpace {a : ℤ} {v : V} :
    letI := Comodule.Corestrict (M := V)
      (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
    v ∈ l.leviWeightSpace V a ↔ v ∈ l.cocharacterWeightSpace V a :=
  (Iff.rfl)

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Every point of the dynamic parabolic maps the scalar extension of each step of the weight
filtration onto itself. -/
theorem map_endOfPoint_baseChange_weightFiltration_of_mem_parabolic {g : WithConv (H →ₐ[R] A)}
    (hg : g ∈ parabolic A l) (a : ℤ) :
    ((l.weightFiltration V a).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
      (l.weightFiltration V a).baseChange A := by
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hg
  simpa using Subcomodule.map_endOfPoint_baseChange_of_mem_quotientPointsSubgroup V hg
    (l.parabolicWeightFiltration V a)

/-- Every point of the dynamic Levi maps the scalar extension of each weight space onto itself. -/
theorem map_endOfPoint_baseChange_cocharacterWeightSpace_of_mem_levi {g : WithConv (H →ₐ[R] A)}
    (hg : g ∈ levi A l) (a : ℤ) :
    ((l.cocharacterWeightSpace V a).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
      (l.cocharacterWeightSpace V a).baseChange A := by
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (.of R A)] at hg
  simpa using Subcomodule.map_endOfPoint_baseChange_of_mem_quotientPointsSubgroup V hg
    (l.leviWeightSpace V a)

end BialgHom
