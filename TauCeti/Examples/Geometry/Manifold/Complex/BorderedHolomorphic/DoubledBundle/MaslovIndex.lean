/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DoubledBundle.MaslovIndex
public import TauCeti.Examples.Geometry.Manifold.Complex.BorderedHolomorphic.DoubledBundle.CollarForm
import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.HalfTwist.Normalization

/-!
# The Maslov index of bundle pairs over the closed unit disc

The closed unit disc is a compact Riemann surface with boundary the unit circle, whose Schottky
double is the Riemann sphere. The trivial pair `(ℂʳ, ℝʳ)`, the case `k = 0` of the pairs
`(ℂ, e^{ikθ/2}ℝ)` of the normalization axiom, has Maslov index `0`: its doubled bundle is the
trivial bundle over the sphere. The Maslov index of a smooth bundle pair over the disc is
independent of the choices made to give its doubled bundle a smooth structure: a collar form comes
with an isomorphism to the pair commuting with conjugation over the circle, so it has the Maslov
index of the pair (`TauCeti.FiniteRankBundleCore.maslovIndex_eq_of_iso`). Adding the trivial pair
`(ℂᵐ, ℝᵐ)` as a direct summand to any bundle pair over the disc does not change its Maslov index,
the case of the additivity axiom with one trivial summand.

The interior points of the double contribute the signed integer quotient of the absolute twist by
two on each sheet. At the seam point over `-1` the contribution is zero for even twists and the
sign for odd twists. Their sum gives the normalization for all integer twists.
-/

public section

open CategoryTheory Set
open scoped Manifold ContDiff Complex.UnitDisc

namespace TauCeti.Examples.MaslovIndex

open SchottkyDouble FiniteRankBundleCore Complex.UnitClosedDisc

local notation "A" => (borderedInterior 𝕔𝔻 : Set 𝕔𝔻)ᶜ

/-- The trivial pair `(ℂʳ, ℝʳ)` over the closed unit disc has Maslov index `0`. -/
example (r : ℕ) : (trivial ℂ 𝕔𝔻 r).maslovIndex (isRealAlong_trivial r A) = 0 :=
  maslovIndex_trivial r

example : halfTwistSectionIndex 4 (DoubleAlong.inl A 0) = 2 := by
  norm_num [halfTwistSectionIndex_inl_zero]

example : halfTwistSectionIndex (-5) (DoubleAlong.inr A 0) = -2 := by
  norm_num [halfTwistSectionIndex_inr_zero]

example : halfTwistSectionIndex 0 (DoubleAlong.inl A 0) = 0 ∧
    halfTwistSectionIndex 1 (DoubleAlong.inr A 0) = 0 ∧
    halfTwistSectionIndex (-1) (DoubleAlong.inl A 0) = 0 := by
  norm_num [halfTwistSectionIndex_inl_zero, halfTwistSectionIndex_inr_zero]

example : halfTwistSectionIndex 1 (DoubleAlong.inl A ⟨-1, by simp⟩) = 1 ∧
    halfTwistSectionIndex (-1) (DoubleAlong.inl A ⟨-1, by simp⟩) = -1 ∧
    halfTwistSectionIndex 4 (DoubleAlong.inl A ⟨-1, by simp⟩) = 0 := by
  norm_num [halfTwistSectionIndex_inl_neg_one]

example (k : ℤ) : (halfTwistCore k).maslovIndex (isRealAlong_halfTwistCore k) = k :=
  maslovIndex_halfTwistCore k

/-- Adding the trivial pair `(ℂᵐ, ℝᵐ)` as a direct summand to a bundle pair over the closed unit
disc does not change its Maslov index. -/
example (m : ℕ) (C : FiniteRankBundleCore ℂ 𝕔𝔻) (hC : C.IsRealAlong A) :
    (whitneySum (trivial ℂ 𝕔𝔻 m) C).maslovIndex ((isRealAlong_trivial m A).whitneySum hC) =
      C.maslovIndex hC :=
  maslovIndex_trivial_whitneySum m C hC

/-- Every smooth bundle pair over the closed unit disc is isomorphic, by an isomorphism which
commutes with conjugation over the circle, to a bundle pair with the same Maslov index whose
doubled bundle over the Riemann sphere has smooth transitions. -/
theorem exists_maslovIndex_eq_smooth_doubledBundleCore (C : FiniteRankBundleCore ℂ 𝕔𝔻)
    (hC : C.IsRealAlong A)
    (hg : ∀ i j, ContMDiffOn closedUpperHalfPlaneModel
      𝓘(ℝ, (Fin C.rank → ℂ) →L[ℂ] (Fin C.rank → ℂ)) ∞
      (C.core.coordChange i j) (C.core.baseSet i ∩ C.core.baseSet j)) :
    ∃ (G : FiniteRankBundleCore ℂ 𝕔𝔻) (hG : G.IsRealAlong A) (e : G ≅ C),
      (∀ a ∈ A, ∀ v, e.hom.fiberMap a (star v) = star (e.hom.fiberMap a v)) ∧
      G.maslovIndex hG = C.maslovIndex hC ∧
      ∀ i j, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin (doubledBundleCore G hG).rank → ℂ) →L[ℂ]
        (Fin (doubledBundleCore G hG).rank → ℂ)) ∞
        ((doubledBundleCore G hG).core.coordChange i j)
        ((doubledBundleCore G hG).core.baseSet i ∩ (doubledBundleCore G hG).core.baseSet j) := by
  obtain ⟨G, hG, e, he, hD⟩ := CollarForm.exists_iso_smooth_doubledBundleCore C hC hg
  exact ⟨G, hG, e, he, maslovIndex_eq_of_iso hG hC e he, hD⟩

end TauCeti.Examples.MaslovIndex
