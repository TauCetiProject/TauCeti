/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Cast.IsUnit
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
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
def kummerCoefficientTransition (m : ℕ) :
    ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ (m + 1))) ⟶
      ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)) :=
  ofDiscreteModuleMap
    (kummerCoeffPow K (pow_dvd_pow p m.le_succ)).toAddMonoidHom.toIntLinearMap
    (fun g x ↦ map_smul (kummerCoeffPow K (pow_dvd_pow p m.le_succ)) g x)

/-- The underlying map of the Kummer coefficient transition is the power map. -/
@[simp]
theorem kummerCoefficientTransition_apply (m : ℕ) (x : KummerCoeff K (p ^ (m + 1))) :
    (kummerCoefficientTransition p K m).hom x =
      kummerCoeffPow K (pow_dvd_pow p m.le_succ) x := (rfl)

/-- The tower of discrete Kummer coefficient representations with power transitions,
starting with the trivial coefficient `μ₁`. -/
abbrev kummerCoefficientTower : ℕᵒᵖ ⥤ TopRep ℤ (AbsoluteGaloisGroup K) :=
  Functor.ofOpSequence
    (X := fun m ↦ ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)))
    (kummerCoefficientTransition p K)

instance (i : ℕᵒᵖ) : DiscreteTopology ((kummerCoefficientTower p K).obj i).V := by
  exact inferInstanceAs (DiscreteTopology (KummerCoeff K (p ^ i.unop)))

/-- The action on every stage of the Kummer coefficient tower is jointly continuous. -/
theorem kummerCoefficientTower_continuous_action (i : ℕᵒᵖ) :
    Continuous fun q : AbsoluteGaloisGroup K × ((kummerCoefficientTower p K).obj i).V ↦
      ((kummerCoefficientTower p K).obj i).ρ q.1 q.2 := by
  exact (continuous_smul : Continuous fun q :
    AbsoluteGaloisGroup K × KummerCoeff K (p ^ i.unop) ↦ q.1 • q.2)

variable [NeZero p]

instance (i : ℕᵒᵖ) : Finite
    (continuousCohomology 0 ((kummerCoefficientTower p K).obj i)) := by
  exact finite_continuousCohomology_zero (KummerCoeff K (p ^ i.unop))

/-- The tower `H⁰(G_K, μ_{p^m})` is Mittag–Leffler because its stages are finite. -/
theorem kummerH0Tower_isMittagLeffler :
    (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 0).IsMittagLeffler := by
  have (m : ℕ) : IsArtinian ℤ
      ((ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 0).obj (op m)) := by
    -- Expose the object of the composite functor to use finiteness of degree-zero cohomology.
    change IsArtinian ℤ (continuousCohomology 0 ((kummerCoefficientTower p K).obj (op m)))
    exact isArtinian_of_finite
  exact ModuleTower.isMittagLeffler_of_isArtinian _

/-- The first derived limit of the Kummer invariant groups vanishes. -/
theorem subsingleton_kummerH0Tower_limOne :
    Subsingleton (ContinuousCohomology.cohomologyTower
      (kummerCoefficientTower p K) 0).limOne :=
  ModuleTower.subsingleton_limOne_of_isMittagLeffler _ (kummerH0Tower_isMittagLeffler p K)

variable {p K}

omit [NeZero p] in
/-- The power maps between successive roots of unity in the separable closure are
surjective when `p` is invertible in the field. -/
theorem kummerCoefficientTransition_surjective (hp : IsUnit (p : K)) (m : ℕ) :
    Function.Surjective (kummerCoefficientTransition p K m).hom := by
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
  refine ⟨z, (kummerCoefficientTransition_apply p K m z).trans ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  refine (coe_toMul_kummerCoeffPow (K := K) (pow_dvd_pow p m.le_succ) z).trans ?_
  have hz : (z.toMul : (SeparableClosure K)ˣ) = y.toMul := rfl
  rw [hz, Nat.pow_succ, Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos p) m)]
  exact hy'

variable (p K)

omit [NeZero p] in
/-- The finite-level Kummer theorem makes the degree-one power transitions surjective,
without assuming that the power-class groups are finite. -/
theorem surjective_coeffMap_kummerCoefficientTransition (hp : IsUnit (p : K)) (m : ℕ) :
    Function.Surjective
      (ContinuousCohomology.coeffMap (kummerCoefficientTransition p K m) 1) := by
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
    (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 1).IsMittagLeffler := by
  apply ModuleTower.isMittagLeffler_of_surjective
  intro m
  simp only [ModuleTower.transition_def, ContinuousCohomology.cohomologyTower,
    Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
  exact surjective_coeffMap_kummerCoefficientTransition p K hp m

omit [NeZero p] in
/-- The first derived limit of the Kummer degree-one cohomology groups vanishes. -/
theorem subsingleton_kummerH1Tower_limOne (hp : IsUnit (p : K)) :
    Subsingleton (ContinuousCohomology.cohomologyTower
      (kummerCoefficientTower p K) 1).limOne :=
  ModuleTower.subsingleton_limOne_of_isMittagLeffler _ (kummerH1Tower_isMittagLeffler p K hp)

omit [NeZero p] in
/-- First continuous cohomology commutes with the Kummer coefficient limit. The map
is induced by the coefficient projections, and the `lim¹ H⁰` term vanishes by finiteness. -/
def kummerCohomologyLimitEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 1 (limit (kummerCoefficientTower p K)) ≃+
      (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 1).lim := by
  have : NeZero p := hp.neZero_natCast
  letI : Module ℤ (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 1).lim :=
    (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 1).lim.module
  exact (ContinuousCohomology.cohomologyLimitEquivOfFinite (kummerCoefficientTower p K)
    (kummerCoefficientTower_continuous_action p K)
    (fun m ↦ by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact kummerCoefficientTransition_surjective hp m) 0).toAddEquiv

omit [NeZero p] in
/-- The degree-one limit comparison sends a class to its coefficient projections. -/
@[simp]
theorem kummerCohomologyLimitEquiv_apply (hp : IsUnit (p : K)) (m : ℕ)
    (x : continuousCohomology 1 (limit (kummerCoefficientTower p K))) :
    (kummerCohomologyLimitEquiv p K hp x).val m =
      ContinuousCohomology.coeffMap (limit.π (kummerCoefficientTower p K) (op m)) 1 x := by
  have : NeZero p := hp.neZero_natCast
  exact ContinuousCohomology.cohomologyLimitEquivOfFinite_apply _
    (kummerCoefficientTower_continuous_action p K)
    (fun m ↦ by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      exact kummerCoefficientTransition_surjective hp m) 0 m x

omit [NeZero p] in
/-- The inverse comparison recovers the class with the specified finite-level projections. -/
@[simp]
theorem coeffMap_kummerCohomologyLimitEquiv_symm (hp : IsUnit (p : K)) (m : ℕ)
    (x : (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 1).lim) :
    ContinuousCohomology.coeffMap (limit.π (kummerCoefficientTower p K) (op m)) 1
        ((kummerCohomologyLimitEquiv p K hp).symm x) = x.val m := by
  rw [← kummerCohomologyLimitEquiv_apply p K hp, AddEquiv.apply_symm_apply]

omit [NeZero p] in
/-- Second continuous cohomology commutes with the Kummer coefficient limit. Here the
vanishing `lim¹ H¹` follows from surjective transitions, rather than finite cohomology. -/
def kummerH2CohomologyLimitEquiv (hp : IsUnit (p : K)) :
    continuousCohomology 2 (limit (kummerCoefficientTower p K)) ≃+
      (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 2).lim := by
  letI : Module ℤ (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 2).lim :=
    (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 2).lim.module
  exact (LinearEquiv.ofBijective
    (ContinuousCohomology.cohomologyToLim (kummerCoefficientTower p K) 2)
    (ContinuousCohomology.cohomologyToLim_bijective_of_isMittagLeffler
      (kummerCoefficientTower p K) (kummerCoefficientTower_continuous_action p K)
      (fun m ↦ by
        rw [Functor.ofOpSequence_map_homOfLE_succ]
        exact kummerCoefficientTransition_surjective hp m) 1
      (kummerH1Tower_isMittagLeffler p K hp))).toAddEquiv

omit [NeZero p] in
/-- The degree-two limit comparison also sends a class to its coefficient projections. -/
@[simp]
theorem kummerH2CohomologyLimitEquiv_apply (hp : IsUnit (p : K)) (m : ℕ)
    (x : continuousCohomology 2 (limit (kummerCoefficientTower p K))) :
    (kummerH2CohomologyLimitEquiv p K hp x).val m =
      ContinuousCohomology.coeffMap (limit.π (kummerCoefficientTower p K) (op m)) 2 x :=
  ContinuousCohomology.cohomologyToLim_apply _ 2 m x

omit [NeZero p] in
/-- The inverse degree-two comparison recovers the prescribed coefficient projections. -/
@[simp]
theorem coeffMap_kummerH2CohomologyLimitEquiv_symm (hp : IsUnit (p : K)) (m : ℕ)
    (x : (ContinuousCohomology.cohomologyTower (kummerCoefficientTower p K) 2).lim) :
    ContinuousCohomology.coeffMap (limit.π (kummerCoefficientTower p K) (op m)) 2
        ((kummerH2CohomologyLimitEquiv p K hp).symm x) = x.val m := by
  rw [← kummerH2CohomologyLimitEquiv_apply p K hp, AddEquiv.apply_symm_apply]

end TauCeti
