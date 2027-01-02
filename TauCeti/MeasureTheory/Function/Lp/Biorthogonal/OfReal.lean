/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real coordinates as scalars in a real or complex field

Real coordinates `a i` with biorthogonal real tests `b i` stay biorthogonal when both are regarded
as functions with values in `𝕜 = ℝ` or `ℂ` (`TauCeti.BiorthogonalAt.ofReal`). In this way
coefficient functionals for real coordinates, such as random signs, act on functions with values in
a complex Banach space.
-/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti

/-- Real coordinates with biorthogonal real tests, regarded as scalars in `𝕜 = ℝ` or `ℂ`, have the
same tests. -/
protected theorem BiorthogonalAt.ofReal (𝕜 : Type*) [RCLike 𝕜] {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} {a b : ι → Ω → ℝ} (h : BiorthogonalAt a b p μ) :
    BiorthogonalAt (fun i ω ↦ (a i ω : 𝕜)) (fun i ω ↦ (b i ω : 𝕜)) p μ := by
  have hint (i j : ι) : ∫ ω, (a i ω : 𝕜) * conj (b j ω : 𝕜) ∂μ =
      ((∫ ω, a i ω * conj (b j ω) ∂μ : ℝ) : 𝕜) := by
    rw [← integral_ofReal]
    simp only [RCLike.conj_ofReal, conj_trivial, RCLike.ofReal_mul]
  exact ⟨fun i ↦ (h.memLp_left i).ofReal, fun j ↦ (h.memLp_right j).ofReal,
    fun i ↦ by rw [hint, h.integral_mul_conj_self i, RCLike.ofReal_one],
    fun i j hij ↦ by rw [hint, h.integral_mul_conj_of_ne hij, RCLike.ofReal_zero]⟩

end TauCeti
