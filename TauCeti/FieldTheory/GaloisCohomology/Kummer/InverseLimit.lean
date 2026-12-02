/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Cast.IsUnit
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor

/-!
# Continuous cohomology of the Kummer coefficient tower

For a nonzero natural number `p`, the coefficient tower `μ₁ ← μ_p ← μ_{p²} ← ⋯`
has the power maps as transitions.
Its degree-zero cohomology groups are finite, so their first derived limit vanishes.
For `p` invertible in the field, the coefficient transitions are surjective and Tate's
inverse-limit theorem identifies the first continuous cohomology of the compact limit
representation with the inverse limit of the finite-level cohomology groups.

The degree-one transitions are also surjective, by finite-level Kummer theory, even when
the groups themselves are infinite. Consequently the same comparison is bijective in
degree two. All comparisons use Mathlib's continuous cohomology and send a class to its
coefficient projections; no finite-generation assumption on the field's units is made.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2, Propositions 2.3 and 2.7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopRep

namespace TauCeti

open ContCohomology

universe u

variable (p : ℕ) (K : Type u) [Field K]

/-- The power transition `μ_{p^(m+1)} → μ_{p^m}` as a morphism of continuous
representations over `ℤ`. -/
def kummerCoeffTransition (m : ℕ) :
    ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ (m + 1))) ⟶
      ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)) :=
  ofDiscreteModuleMap
    (kummerCoeffPow K (pow_dvd_pow p m.le_succ)).toAddMonoidHom.toIntLinearMap
    (fun g x ↦ map_smul (kummerCoeffPow K (pow_dvd_pow p m.le_succ)) g x)

/-- The underlying map of the Kummer coefficient transition is the power map. -/
@[simp]
theorem kummerCoeffTransition_apply (m : ℕ) (x : KummerCoeff K (p ^ (m + 1))) :
    (kummerCoeffTransition p K m).hom x =
      kummerCoeffPow K (pow_dvd_pow p m.le_succ) x := (rfl)

/-- The tower of discrete Kummer coefficient representations with power transitions,
starting with the trivial coefficient `μ₁`. -/
abbrev kummerCoeffTower : ℕᵒᵖ ⥤ TopRep ℤ (AbsoluteGaloisGroup K) :=
  Functor.ofOpSequence
    (X := fun m ↦ ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)))
    (kummerCoeffTransition p K)

instance (i : ℕᵒᵖ) : DiscreteTopology ((kummerCoeffTower p K).obj i).V := by
  exact inferInstanceAs (DiscreteTopology (KummerCoeff K (p ^ i.unop)))

/-- The action on every stage of the Kummer coefficient tower is jointly continuous. -/
theorem kummerCoeffTower_continuous_action (i : ℕᵒᵖ) :
    Continuous fun q : AbsoluteGaloisGroup K × ((kummerCoeffTower p K).obj i).V ↦
      ((kummerCoeffTower p K).obj i).ρ q.1 q.2 := by
  -- The sequence object is the discrete Kummer module, whose representation action
  -- is scalar multiplication; the ascription selects its continuous action instance.
  exact (continuous_smul : Continuous fun q :
    AbsoluteGaloisGroup K × KummerCoeff K (p ^ i.unop) ↦ q.1 • q.2)

variable [NeZero p]

instance (i : ℕᵒᵖ) : Finite
    (continuousCohomology 0 ((kummerCoeffTower p K).obj i)) := by
  exact finite_continuousCohomology_zero (KummerCoeff K (p ^ i.unop))

variable {p K}

omit [NeZero p] in
/-- The power maps between successive roots of unity in the separable closure are
surjective when `p` is invertible in the field. -/
theorem kummerCoeffTransition_surjective (hp : IsUnit (p : K)) (m : ℕ) :
    Function.Surjective (kummerCoeffTransition p K m).hom := by
  have : NeZero p := hp.neZero_natCast
  intro (x : KummerCoeff K (p ^ m))
  obtain ⟨y, hy⟩ := unitsCoeffPow_surjective K p hp
    (Additive.ofMul (x.toMul : (SeparableClosure K)ˣ))
  have hy' : y.toMul ^ p = (x.toMul : (SeparableClosure K)ˣ) := by
    simpa only [toMul_unitsCoeffPow, toMul_ofMul] using congrArg Additive.toMul hy
  have hroot : y.toMul ^ p ^ (m + 1) = 1 := by
    rw [pow_succ, mul_comm (p ^ m) p, pow_mul, hy']
    exact (mem_rootsOfUnity _ _).mp x.toMul.property
  let z : KummerCoeff K (p ^ (m + 1)) :=
    Additive.ofMul ⟨y.toMul, (mem_rootsOfUnity _ _).mpr hroot⟩
  refine ⟨z, (kummerCoeffTransition_apply p K m z).trans ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  refine (coe_toMul_kummerCoeffPow (K := K) (pow_dvd_pow p m.le_succ) z).trans ?_
  have hz : (z.toMul : (SeparableClosure K)ˣ) = y.toMul := rfl
  rw [hz, Nat.pow_succ, Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos p) m)]
  exact hy'

omit [NeZero p] in
/-- Successive maps of the Kummer coefficient tower are surjective when `p` is invertible. -/
theorem kummerCoeffTower_map_surjective (hp : IsUnit (p : K)) (m : ℕ) :
    Function.Surjective ((kummerCoeffTower p K).map (homOfLE (Nat.le_succ m)).op).hom := by
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  exact kummerCoeffTransition_surjective hp m

variable (p K)

omit [NeZero p] in
/-- The finite-level Kummer theorem makes the degree-one power transitions surjective,
without assuming that the power-class groups are finite. -/
theorem coeffMap_kummerCoeffTransition_surjective (hp : IsUnit (p : K)) (m : ℕ) :
    Function.Surjective
      (ContinuousCohomology.coeffMap (kummerCoeffTransition p K m) 1) := by
  intro x
  obtain ⟨c, rfl⟩ := (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
    (KummerCoeff K (p ^ m))).surjective x
  obtain ⟨d, hd⟩ := explicitCoeff1_kummerCoeffPow_surjective (hp.natCast_pow (m + 1))
    (pow_dvd_pow p m.le_succ) c
  refine ⟨explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
    (KummerCoeff K (p ^ (m + 1))) d, ?_⟩
  exact (explicitH1AddEquivContinuousCohomology_coeffMap _ _ _
    (kummerCoeffPow K (pow_dvd_pow p m.le_succ)) d).trans (congrArg
      (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
        (KummerCoeff K (p ^ m))) hd)

omit [NeZero p] in
/-- The degree-one cohomology tower of the full absolute Galois group is Mittag–Leffler:
its transitions are surjective, including over fields with infinite power-class groups. -/
theorem kummerH1Tower_isMittagLeffler (hp : IsUnit (p : K)) :
    (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).IsMittagLeffler := by
  apply ModuleTower.isMittagLeffler_of_surjective
  intro m
  simp only [ModuleTower.transition_def, ContinuousCohomology.cohomologyTower,
    Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
  exact coeffMap_kummerCoeffTransition_surjective p K hp m

omit [NeZero p] in
/-- First continuous cohomology commutes with the Kummer coefficient limit. The map
is induced by the coefficient projections, and the `lim¹ H⁰` term vanishes by finiteness. -/
def kummerH1CohomologyLimitEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 1 (limit (kummerCoeffTower p K)) ≃+
      (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).lim := by
  have : NeZero p := hp.neZero_natCast
  letI : Module ℤ (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).lim :=
    (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).lim.module
  exact (ContinuousCohomology.cohomologyLimitEquivOfFinite (kummerCoeffTower p K)
    (kummerCoeffTower_continuous_action p K)
    (kummerCoeffTower_map_surjective hp) 0).toAddEquiv

omit [NeZero p] in
/-- The degree-one limit comparison sends a class to its coefficient projections. -/
@[simp]
theorem kummerH1CohomologyLimitEquiv_apply (hp : IsUnit (p : K)) (m : ℕ)
    (x : continuousCohomology 1 (limit (kummerCoeffTower p K))) :
    (kummerH1CohomologyLimitEquiv p K hp x).val m =
      ContinuousCohomology.coeffMap (limit.π (kummerCoeffTower p K) (op m)) 1 x := by
  have : NeZero p := hp.neZero_natCast
  exact ContinuousCohomology.cohomologyLimitEquivOfFinite_apply _
    (kummerCoeffTower_continuous_action p K)
    (kummerCoeffTower_map_surjective hp) 0 m x

omit [NeZero p] in
/-- The inverse comparison recovers the class with the specified finite-level projections. -/
@[simp]
theorem coeffMap_kummerH1CohomologyLimitEquiv_symm (hp : IsUnit (p : K)) (m : ℕ)
    (x : (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 1).lim) :
    ContinuousCohomology.coeffMap (limit.π (kummerCoeffTower p K) (op m)) 1
        ((kummerH1CohomologyLimitEquiv p K hp).symm x) = x.val m := by
  have : NeZero p := hp.neZero_natCast
  exact ContinuousCohomology.coeffMap_cohomologyLimitEquivOfFinite_symm _
    (kummerCoeffTower_continuous_action p K) (kummerCoeffTower_map_surjective hp) 0 m x

omit [NeZero p] in
/-- Second continuous cohomology commutes with the Kummer coefficient limit. Here the
vanishing `lim¹ H¹` follows from surjective transitions, rather than finite cohomology. -/
def kummerH2CohomologyLimitEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 2 (limit (kummerCoeffTower p K)) ≃+
      (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 2).lim := by
  letI : Module ℤ (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 2).lim :=
    (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 2).lim.module
  exact (ContinuousCohomology.cohomologyLimitEquivOfIsMittagLeffler
    (kummerCoeffTower p K) (kummerCoeffTower_continuous_action p K)
    (kummerCoeffTower_map_surjective hp) 1 (kummerH1Tower_isMittagLeffler p K hp)).toAddEquiv

omit [NeZero p] in
/-- The degree-two limit comparison also sends a class to its coefficient projections. -/
@[simp]
theorem kummerH2CohomologyLimitEquiv_apply (hp : IsUnit (p : K)) (m : ℕ)
    (x : continuousCohomology 2 (limit (kummerCoeffTower p K))) :
    (kummerH2CohomologyLimitEquiv p K hp x).val m =
      ContinuousCohomology.coeffMap (limit.π (kummerCoeffTower p K) (op m)) 2 x :=
  ContinuousCohomology.cohomologyLimitEquivOfIsMittagLeffler_apply _
    (kummerCoeffTower_continuous_action p K) (kummerCoeffTower_map_surjective hp) 1
    (kummerH1Tower_isMittagLeffler p K hp) m x

omit [NeZero p] in
/-- The inverse degree-two comparison recovers the prescribed coefficient projections. -/
@[simp]
theorem coeffMap_kummerH2CohomologyLimitEquiv_symm (hp : IsUnit (p : K)) (m : ℕ)
    (x : (ContinuousCohomology.cohomologyTower (kummerCoeffTower p K) 2).lim) :
    ContinuousCohomology.coeffMap (limit.π (kummerCoeffTower p K) (op m)) 2
        ((kummerH2CohomologyLimitEquiv p K hp).symm x) = x.val m := by
  exact ContinuousCohomology.coeffMap_cohomologyLimitEquivOfIsMittagLeffler_symm _
    (kummerCoeffTower_continuous_action p K) (kummerCoeffTower_map_surjective hp) 1
    (kummerH1Tower_isMittagLeffler p K hp) m x

end TauCeti
