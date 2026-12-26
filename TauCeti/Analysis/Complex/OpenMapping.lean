/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Holomorphic functions with the same imaginary part

By the open mapping theorem a holomorphic function on a connected open set with constant imaginary
part is constant (`AnalyticOnNhd.eq_const_of_im_eq_const`). So a holomorphic function on such a set
is determined by its imaginary part and the real part of its value at one point
(`DifferentiableOn.eqOn_of_im_eq_of_re_eq`).
-/

public section

open Set

/-- Two holomorphic functions on a preconnected open set with the same imaginary part there, and the
same real part at one point of the set, are equal there. -/
theorem DifferentiableOn.eqOn_of_im_eq_of_re_eq {U : Set ℂ} {F G : ℂ → ℂ} {z₀ : ℂ}
    (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U) (hU : IsOpen U)
    (hUc : IsPreconnected U) (him : ∀ z ∈ U, (F z).im = (G z).im) (hz₀ : z₀ ∈ U)
    (hre : (F z₀).re = (G z₀).re) : EqOn F G U := by
  obtain ⟨c, hc⟩ := ((hF.sub hG).analyticOnNhd hU).eq_const_of_im_eq_const (c₀ := 0)
    (fun z hz ↦ by simp [him z hz]) hU ⟨⟨z₀, hz₀⟩, hUc⟩
  have hc0 : c = 0 := by
    rw [← hc _ hz₀]
    exact Complex.ext (by simp [hre]) (by simp [him _ hz₀])
  exact fun z hz ↦ sub_eq_zero.1 ((hc z hz).trans hc0)
