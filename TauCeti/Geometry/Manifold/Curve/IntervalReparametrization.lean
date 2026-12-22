/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.LipschitzReparametrization
public import TauCeti.Geometry.Manifold.PiecewisePath.Reparametrization
import TauCeti.Geometry.Manifold.Curve.OrientedReparametrization
import TauCeti.Geometry.Manifold.LipschitzCurve

/-!
# Piecewise `C¹` changes of parameter of arbitrary intervals

A piecewise `C¹` or bi-Lipschitz change of parameter of an interval that need not be closed or
bounded is a function that restricts to one on every nondegenerate closed subinterval. This file
has the facts used to pass from the closed subintervals to the whole interval.

## Main results

* `TauCeti.Manifold.IsPiecewiseC1Reparam.isIncreasingBiLipschitzOn`: a piecewise `C¹` change of
  parameter with positive one-sided derivatives is bi-Lipschitz.
* `TauCeti.ordConnected_image_of_forall_surjOn_Icc`: the image of an interval under a strictly
  increasing function that maps every closed subinterval `[c, d]` onto `[φ c, φ d]` is an interval.
* `TauCeti.Manifold.exists_contDiffOn_isPiecewiseC1Reparam_Ioo`: every nonempty open interval,
  bounded or not, is the image of `(-1, 1)` under a smooth change of parameter with positive
  derivative.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {φ : ℝ → ℝ} {c d : ℝ} {s t : Set ℝ}

/-- **Piecewise `C¹` changes of parameter** with positive one-sided derivatives are bi-Lipschitz. -/
theorem Manifold.IsPiecewiseC1Reparam.isIncreasingBiLipschitzOn
    (h : Manifold.IsPiecewiseC1Reparam φ c d) : IsIncreasingBiLipschitzOn φ c d := by
  have hlip : ∀ {φ : ℝ → ℝ} {c d : ℝ}, Manifold.IsPiecewiseC1Reparam φ c d →
      ∃ K, LipschitzOnWith K φ (Icc c d) := fun h ↦
    (Manifold.isLocallyLipschitzCurveOn_modelSpace_iff.1
      h.isPiecewiseContMDiffOn.isLocallyLipschitzCurveOn).exists_lipschitzOnWith_of_compact
        isCompact_Icc
  have hinv : LeftInvOn (Function.invFunOn φ (Icc c d)) φ (Icc c d) :=
    h.strictMonoOn.injOn.leftInvOn_invFunOn
  obtain ⟨K, hK⟩ := hlip h
  obtain ⟨L, hL⟩ := hlip (h.of_leftInvOn hinv)
  refine ⟨h.lt, (L + 1 : ℝ)⁻¹, K, by positivity, fun x hx y hy hxy ↦ ⟨?_, ?_⟩⟩
  · have hle := h.strictMonoOn.monotoneOn hx hy hxy
    have := hL.dist_le_mul _ (h.bijOn.mapsTo hy) _ (h.bijOn.mapsTo hx)
    rw [hinv hx, hinv hy, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy),
      abs_of_nonneg (sub_nonneg.2 hle)] at this
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  · have hle := h.strictMonoOn.monotoneOn hx hy hxy
    have := hK.dist_le_mul _ hy _ hx
    rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy),
      abs_of_nonneg (sub_nonneg.2 hle)] at this

/-- If `φ` is strictly increasing on an interval `t` and maps every closed subinterval `[c, d]` onto
`[φ c, φ d]`, then `φ '' t` is an interval. -/
theorem ordConnected_image_of_forall_surjOn_Icc (hmono : StrictMonoOn φ t)
    (h : ∀ c ∈ t, ∀ d ∈ t, c < d → SurjOn φ (Icc c d) (Icc (φ c) (φ d))) (ht : t.OrdConnected) :
    (φ '' t).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ y hy
  rcases ((hmono.le_iff_le hc hd).1 (hy.1.trans hy.2)).eq_or_lt with rfl | hcd
  · exact ⟨c, hc, le_antisymm hy.1 hy.2⟩
  · exact image_mono (ht.out hc hd) (h c hc d hd hcd hy)

/-- **Open parameter intervals.** Every nonempty open interval of `ℝ`, bounded or not, is the image
of `(-1, 1)` under a smooth function that is a `C¹` change of parameter with positive derivative on
every closed subinterval. -/
theorem Manifold.exists_contDiffOn_isPiecewiseC1Reparam_Ioo (hs : s.OrdConnected) (ho : IsOpen s)
    (hne : s.Nonempty) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioo (-1) 1) ∧ φ '' Ioo (-1) 1 = s ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, 0 < deriv φ x) ∧
      ∀ c ∈ Ioo (-1 : ℝ) 1, ∀ d ∈ Ioo (-1 : ℝ) 1, c < d → Manifold.IsPiecewiseC1Reparam φ c d := by
  obtain ⟨φ, ψ, hφ, -, hφs, hψs, hinv, -⟩ :=
    exists_contDiffOn_isOrientedChangeOfParameter_Ioo hs ho hne
  have hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < deriv φ x := fun x hx ↦ by
    have hnhds : Ioo (-1 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds hx
    have hnn : 0 ≤ deriv φ x := by
      rw [← derivWithin_of_mem_nhds hnhds]
      exact hφ.strictMonoOn.monotoneOn.derivWithin_nonneg
    refine hnn.lt_of_ne' (deriv_ne_zero_of_leftInvOn hnhds (t := s) ?_ hφ.mapsTo hinv
      ((hφs.differentiableOn (by simp)).differentiableAt hnhds))
    exact (hψs.of_le (mod_cast le_top : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitzOn hs.convex
  refine ⟨φ, hφs, hφ.image_eq, hpos, fun c hc d hd hcd ↦ ?_⟩
  have hsub : Icc c d ⊆ Ioo (-1) 1 := ordConnected_Ioo.out hc hd
  refine .of_contDiffOn hcd ((hφs.mono hsub).of_le (mod_cast le_top)) fun x hx ↦ ?_
  rw [((hφs.differentiableOn (by simp)).differentiableAt
    (isOpen_Ioo.mem_nhds (hsub hx))).derivWithin (uniqueDiffOn_Icc hcd x hx)]
  exact hpos x (hsub hx)

end TauCeti
