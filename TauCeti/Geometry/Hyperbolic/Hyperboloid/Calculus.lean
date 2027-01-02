/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Coordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth maps in the hyperboloid model

The radial projection is smooth on the future cone, and the coordinate Lorentz form
preserves smoothness of its two arguments.
-/

public section

open scoped ContDiff
open TauCeti

/-- The radial projection is smooth wherever the Minkowski square is positive,
in particular on the future cone. -/
theorem TauCeti.contDiffAt_hyperboloidNormalize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ∞ω} {v : ℝ × E} (hv : 0 < minkowskiNormSq v) :
    ContDiffAt ℝ m (fun p ↦ hyperboloidNormalize p) v := by
  have h : ContDiff ℝ m (fun p : ℝ × E ↦ minkowskiNormSq p) := by
    simp only [minkowskiNormSq_def]
    exact (contDiff_fst.pow 2).sub (contDiff_snd.norm_sq (𝕜 := ℝ))
  simp only [hyperboloidNormalize_def]
  exact ((h.contDiffAt.sqrt hv.ne').inv (Real.sqrt_pos.2 hv).ne').smul contDiffAt_id

open TauCeti.RealHyperbolic

/-- The Lorentz pairing of two smooth maps is smooth. -/
@[fun_prop]
theorem ContDiff.lorentz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {n : ℕ} {f g : E → Fin (n + 1) → ℝ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun x ↦ TauCeti.RealHyperbolic.lorentz (f x) (g x)) := by
  simp only [lorentz_def]
  fun_prop
