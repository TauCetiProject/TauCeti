/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Deck.HomologyOne
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
public import TauCeti.Data.ZMod.IntUnitsPower

/-!
# The first homology of real projective space

For `2 ≤ n` the antipodal double cover `Sⁿ → RPⁿ` has simply connected total space and deck
group `ℤˣ ≃ ZMod 2`, so the integral first singular homology of `RPⁿ` is `ZMod 2`. The singular
class of the image of a path from `v` to `-v` in the sphere is the generator.

## Main declarations

* `TauCeti.RealProjectiveSpace.homologyOneLinearEquiv`: `H₁(RPⁿ; ℤ) ≃ₗ[ℤ] ZMod 2` for `2 ≤ n`.
* `TauCeti.RealProjectiveSpace.homologyOneLinearEquiv_antipodalLoop`: the class of the antipodal
  loop is `1`.

## References

J. P. May, *A Concise Course in Algebraic Topology* (1999), Chapters 3, 15, 17 and 22,
printed pages 29, 117–118, 134 and 185.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology Metric

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- For `2 ≤ n`, the integral first singular homology of `RPⁿ` is `ZMod 2`, through the antipodal
double cover marked at a point `v` of the sphere. -/
def homologyOneLinearEquiv (hn : 2 ≤ n) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (RealProjectiveSpace n)) ≃ₗ[ℤ] ZMod 2 :=
  haveI := simplyConnectedSpace_sphere_euclideanSpace hn
  Deck.IsRegular.homologyOneLinearEquiv
    (E := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (B := TopCat.of (RealProjectiveSpace n)) (p := mk n) (isRegular_mk n) (isCoveringMap_mk n)
    ⟨v, rfl⟩ ((deckMulEquiv n (by omega)).symm.trans additiveIntUnitsAddEquiv.toMultiplicative)

/-- The singular class of the antipodal loop through `v` is the generator of `H₁(RPⁿ; ℤ)`. -/
theorem homologyOneLinearEquiv_antipodalLoop (hn : 2 ≤ n)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (γ : Path v (-v)) :
    homologyOneLinearEquiv n hn v
      (((TopCat.of (RealProjectiveSpace n)).singularHomologyUliftAddEquiv.{0, 0} ℤ 1).symm
        (HurewiczOne.H₁AddEquivHomology (ULift.{0} ℤ) (TopCat.of (RealProjectiveSpace n))
          (HurewiczOne.loopClass (ULift.{0} ℤ) (antipodalLoop n γ)))) = 1 := by
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  rw [homologyOneLinearEquiv]
  refine Deck.IsRegular.homologyOneLinearEquiv_loop_of_monodromy_ne _ _ _ _ _ fun h ↦
    fromPath_antipodalLoop_ne_one n hn γ ?_
  exact (fundamentalGroupMulEquiv n hn ⟨v, rfl⟩).map_eq_one_iff.mp
    ((fundamentalGroupMulEquiv_eq_one_iff n hn ⟨v, rfl⟩ _).mpr h)

end TauCeti.RealProjectiveSpace
