/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Orientation.AddCircle

/-!
# Trajectory signs of Morse functions on the circle

On the circle `AddCircle p`, oriented by `AddCircle.orientation p`, the sign of a trajectory from a
critical point of index `1` to one of index `0` is read off the derivative of the function at any
point of the trajectory (`TauCeti.IsAdaptedPseudoGradient.trajectorySign_coe_of_mvfderiv_eq`):
if the differential at the class of `t` is multiplication by `d`, the tangent line being read as
`ℝ` through the local real lifts, the sign is `ε η sgn d`, where `ε` is the fundamental sign of the
source for the positive orientation of the circle and `η` the augmentation sign of the target.
This is `fundamentalSign_mul_trajectorySign_of_finrank_eq_one` for the positive tangent vector `1`.
-/

public section

open Module
open scoped Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {p : ℝ} [Fact (0 < p)] {f : AddCircle p → ℝ}
  {X : (x : AddCircle p) → TangentSpace 𝓘(ℝ) x} (hX : IsAdaptedPseudoGradient f X)

/-- **The sign of a trajectory on the circle.** Let `a` and `b` be critical points of a Morse
function `f` on `AddCircle p` with `ind a = ind b + 1`, and let the class of `t` lie on a
trajectory from `a` to `b`. If the differential of `f` there is multiplication by `d`, the sign of
the trajectory is `ε η sgn d`, where `ε` is the fundamental sign of `a` for the positive
orientation of the circle and `η` the augmentation sign of `b`. -/
theorem trajectorySign_coe_of_mvfderiv_eq (hf : IsMorse 𝓘(ℝ) f) (𝔬 : MorseOrientation f X)
    {a b : criticalPoints 𝓘(ℝ) f}
    (hab : manifoldMorseIndex 𝓘(ℝ) f a = manifoldMorseIndex 𝓘(ℝ) f b + 1) {t d : ℝ}
    (hz : (t : AddCircle p) ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b)
    (hd : mvfderiv 𝓘(ℝ) f (t : AddCircle p) = (1 : ℝ →L[ℝ] ℝ).smulRight d) :
    hX.trajectorySign (𝔬.chart a) (𝔬.chart b) (𝔬.orientation a) (𝔬.orientation b) hab
        (t : AddCircle p) =
      hX.fundamentalSign 𝔬 ((AddCircle.orientation p).reindex (finCongr (finrank_self ℝ).symm))
          a * 𝔬.augmentationSign b * (SignType.sign d : ℤ) := by
  set oM := (AddCircle.orientation p).reindex (finCongr (finrank_self ℝ).symm)
  set e := (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  -- The tangent spaces of the circle are `ℝ`, read through the local real lifts.
  have he : e.orientation = oM.orientationAt (t : AddCircle p) := by
    rw [Manifold.Orientation.orientationAt_reindex, AddCircle.orientationAt_orientation,
      Basis.orientation_reindex]
    rfl
  have hsign := fundamentalSign_mul_trajectorySign_of_finrank_eq_one hf (finrank_self ℝ) 𝔬 oM
    hab hz e he ⟨0, by simp⟩
  -- At `t`, `df` is `d` on the positive tangent vector `e 0 = 1`.
  have he0 : e ⟨0, by simp⟩ = 1 := by simp [e]
  have hde : mvfderiv 𝓘(ℝ) f (t : AddCircle p) (e ⟨0, by simp⟩) = d := by
    rw [hd, he0]
    -- The map `u ↦ u • d` is applied to `1`, a tangent vector of the circle read in `ℝ`.
    exact (ContinuousLinearMap.smulRight_apply (c := (1 : ℝ →L[ℝ] ℝ)) (x := (1 : ℝ))).trans
      (by rw [one_apply_eq_self, one_smul])
  have hs : 𝔬.augmentationSign b *
        (SignType.sign (mvfderiv 𝓘(ℝ) f (t : AddCircle p) (e ⟨0, by simp⟩)) : ℤ) =
      𝔬.augmentationSign b * (SignType.sign d : ℤ) := by
    rw [hde]
  have hsign' := hsign.trans hs
  have ha : manifoldMorseIndex 𝓘(ℝ) f a = finrank ℝ ℝ := by
    have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ)) (f := f) (x := (a : AddCircle p))
    rw [finrank_self] at this ⊢
    omega
  rcases fundamentalSign_eq_one_or_eq_neg_one (hX := hX) (𝔬 := 𝔬) (oM := oM) ha with h | h <;>
    rw [h] at hsign' ⊢ <;> linarith

end IsAdaptedPseudoGradient

end TauCeti
