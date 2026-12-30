/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Loop
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.CupPairing
import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Cap

/-!
# Classes of `(ℝ / pℤ) × Y` detected by cup products with classes of `Y`

Let `Y` be a closed connected three-manifold with a homological orientation. A class
`φ ∈ H²((ℝ / pℤ) × Y; ℤ)` is pulled back from `Y` if and only if
`⟨φ ⌣ pr₂^* ψ, [ℝ / pℤ] × [Y]⟩ = 0` for every `ψ ∈ H²(Y; ℤ)`
(`TauCeti.HomologicalOrientation.`
`mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularCupPairing`). So the summand
`pr₂^* H²(Y; ℤ)` is its own orthogonal complement for the cup pairing.

One direction holds because `H⁴(Y; ℤ) = 0`. For the other, the Poincaré dual of `pr₂^* ψ` is
`[ℝ / pℤ] × PD(ψ)`, every loop of `Y` represents some `PD(ψ)`, and `φ` is pulled back as soon as it
vanishes on the tori over the loops of `Y`
(`TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularKronecker`).

In terms of differential forms, a closed two-form on `(ℝ / pℤ) × Y` whose integral class is not
pulled back from `Y` has a nonzero wedge integral with some closed two-form pulled back from `Y`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (cap products and Poincaré duality) and Section 3.B (cross products).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module

namespace TauCeti.HomologicalOrientation

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

variable {p : ℝ} [Fact (0 < p)] {Y F : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [PathConnectedSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F Y]

/-- **A class of `(ℝ / pℤ) × Y` is pulled back exactly when it is orthogonal to the pulled-back
classes.** Let `Y` be a closed path-connected three-manifold with a homological orientation `oY`. A
class `φ ∈ H²((ℝ / pℤ) × Y; ℤ)` is pulled back from `Y` if and only if
`⟨φ ⌣ pr₂^* ψ, [ℝ / pℤ] × [Y]⟩ = 0` for every `ψ ∈ H²(Y; ℤ)`. -/
theorem mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularCupPairing
    (oY : HomologicalOrientation Y F 3) (hF : finrank ℝ F = 3)
    (φ : (TopCat.of (AddCircle p) ⊗ TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    φ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom ↔
      ∀ ψ : (TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2,
        (TopCat.of (AddCircle p) ⊗ TopCat.of Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) 1 3 4
            rfl (AddCircle.fundamentalClass p) (oY.intFundamentalClass hF)) φ
          (TopCat.singularCohomologyMap
            (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 ψ) = 0 := by
  have hX := TopCat.singularHomologyCrossBilinear_apply ℤ (TopCat.of (AddCircle p)) (TopCat.of Y)
    1 3 4 rfl (AddCircle.fundamentalClass p) (oY.intFundamentalClass hF)
  constructor
  · rintro ⟨θ, rfl⟩ ψ
    rw [hX]
    exact TopCat.singularCupPairing_snd_snd_addCircle_singularHomologyCross _ _ _
  · intro h
    refine (TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularKronecker φ).2
      fun γ ↦ ?_
    -- The class of the loop `γ` is the Poincaré dual of a class `ψ`.
    obtain ⟨ψ, hψ⟩ := (oY.bijective_singularCapLinearMap_intFundamentalClass hF
      (p := 2) (q := 1) rfl).2 (ContinuousMap.singularHomologyMap ℤ 1 γ
        (AddCircle.fundamentalClass 1))
    have hcap :=
      TopCat.singularCapLinearMap_singularHomologyCross_singularCohomologyMap_snd_addCircle
        (p := p) (TopCat.of Y) (j := 2) (q := 1) (m := 2) (n := 4) rfl rfl
        (oY.intFundamentalClass hF) ψ
    rw [even_two.neg_one_pow, one_smul] at hcap
    -- `⟨φ ⌣ pr₂^* ψ, [ℝ / pℤ] × [Y]⟩ = ⟨φ, [ℝ / pℤ] × ([Y] ⌢ ψ)⟩`.
    have h₁ := TopCat.singularCupPairing_gradedComm (TopCat.of (AddCircle p) ⊗ TopCat.of Y) ℤ
      (p := 2) (q := 2) (n := 4) rfl rfl
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) 1 3 4
        rfl (AddCircle.fundamentalClass p) (oY.intFundamentalClass hF)) φ
      (TopCat.singularCohomologyMap
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 ψ)
    rw [h ψ, mul_zero] at h₁
    refine (congrArg _ ?_).trans
      ((TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap _ ℤ (p := 2) (q := 2)
        (n := 4) rfl _ _ φ).symm.trans h₁)
    rw [← hψ]
    exact (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 1 2 rfl _ _).trans (hcap.symm.trans
      (congrArg (fun z ↦ (TopCat.of (AddCircle p) ⊗ TopCat.of Y).singularCapLinearMap ℤ
        (p := 2) (q := 2) (n := 4) rfl z (TopCat.singularCohomologyMap
          (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 ψ)) hX.symm))

end TauCeti.HomologicalOrientation
