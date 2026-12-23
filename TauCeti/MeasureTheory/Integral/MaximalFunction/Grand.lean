/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.UnitBall
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth

/-!
# The grand maximal function

On a real normed space `E` with a measure `μ`, this file defines the grand maximal function for
the real Hardy space `H¹(ℝⁿ)` using the Schwartz unit ball `TauCeti.schwartzUnitBall` and the
aperture-one nontangential smooth maximal function
`TauCeti.nontangentialSmoothMaximalFunction`:
* `TauCeti.grandMaximalFunction`: `𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x`,
with its defining equation, supremum and strict-superlevel characterizations, algebraic properties,
and antitonicity in `N`.

## References
* E. M. Stein, *Harmonic Analysis*, Princeton Univ. Press, 1993, Chapter III, §1.1–1.2.
-/

public noncomputable section

open MeasureTheory Module ContinuousLinearMap
open scoped ENNReal SchwartzMap

namespace TauCeti

section Grand
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  [NormedSpace ℝ 𝕜] [NormedSpace 𝕜 F]

/-- The **grand maximal function** of order `N`: `𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x`. -/
def grandMaximalFunction (μ : Measure E) (N : ℕ) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ φ ∈ schwartzUnitBall E 𝕜 N, nontangentialSmoothMaximalFunction μ 1 φ f x

/-- Unfolding lemma for `TauCeti.grandMaximalFunction`. -/
theorem grandMaximalFunction_def (μ : Measure E) (N : ℕ) (f : E → F) (x : E) :
    grandMaximalFunction 𝕜 μ N f x =
      ⨆ φ ∈ schwartzUnitBall E 𝕜 N, nontangentialSmoothMaximalFunction μ 1 φ f x := (rfl)

/-- For every `φ ∈ schwartzUnitBall E 𝕜 N`, its aperture-one nontangential smooth maximal function
is bounded by `grandMaximalFunction 𝕜 μ N f x`. -/
theorem nontangentialSmoothMaximalFunction_le_grandMaximalFunction {μ : Measure E} {N : ℕ}
    {φ : 𝓢(E, 𝕜)} (hφ : φ ∈ schwartzUnitBall E 𝕜 N) (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ 1 φ f x ≤ grandMaximalFunction 𝕜 μ N f x :=
  le_biSup (fun ψ : 𝓢(E, 𝕜) => nontangentialSmoothMaximalFunction μ 1 ψ f x) hφ

/-- For every `φ ∈ schwartzUnitBall E 𝕜 N`, its smooth maximal function is bounded by
`grandMaximalFunction 𝕜 μ N f x`. -/
theorem smoothMaximalFunction_le_grandMaximalFunction {μ : Measure E} {N : ℕ}
    {φ : 𝓢(E, 𝕜)} (hφ : φ ∈ schwartzUnitBall E 𝕜 N) (f : E → F) (x : E) :
    smoothMaximalFunction μ φ f x ≤ grandMaximalFunction 𝕜 μ N f x :=
  (smoothMaximalFunction_le_nontangentialSmoothMaximalFunction μ zero_lt_one φ f x).trans
    (nontangentialSmoothMaximalFunction_le_grandMaximalFunction 𝕜 hφ f x)

/-- Upper-bound characterization of `grandMaximalFunction`. -/
theorem grandMaximalFunction_le_iff {μ : Measure E} {N : ℕ} {f : E → F} {x : E} {C : ℝ≥0∞} :
    grandMaximalFunction 𝕜 μ N f x ≤ C ↔
      ∀ φ ∈ schwartzUnitBall E 𝕜 N, nontangentialSmoothMaximalFunction μ 1 φ f x ≤ C := by
  simp only [grandMaximalFunction_def, iSup₂_le_iff]

/-- Strict lower-bound witness characterization of `grandMaximalFunction`. -/
theorem lt_grandMaximalFunction_iff {μ : Measure E} {N : ℕ} {f : E → F} {x : E} {a : ℝ≥0∞} :
    a < grandMaximalFunction 𝕜 μ N f x ↔
      ∃ φ ∈ schwartzUnitBall E 𝕜 N, a < nontangentialSmoothMaximalFunction μ 1 φ f x := by
  simp only [grandMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- The grand maximal function is antitone in the Schwartz order `N`. -/
@[gcongr]
theorem grandMaximalFunction_anti {μ : Measure E} {M N : ℕ} (hMN : M ≤ N) (f : E → F)
    (x : E) : grandMaximalFunction 𝕜 μ N f x ≤ grandMaximalFunction 𝕜 μ M f x :=
  biSup_mono (schwartzUnitBall_anti hMN)

/-- The grand maximal function of the zero map is zero. -/
@[simp]
theorem grandMaximalFunction_zero (μ : Measure E) (N : ℕ) (x : E) :
    grandMaximalFunction 𝕜 μ N (0 : E → F) x = 0 := by simp [grandMaximalFunction_def]

/-- Negating `f` leaves its grand maximal function unchanged. -/
@[simp]
theorem grandMaximalFunction_neg (μ : Measure E) (N : ℕ) (f : E → F) (x : E) :
    grandMaximalFunction 𝕜 μ N (-f) x = grandMaximalFunction 𝕜 μ N f x := by
  simp [grandMaximalFunction_def]

/-- Scalar multiplication pulls out of `grandMaximalFunction` as `‖c‖ₑ`. -/
@[simp]
theorem grandMaximalFunction_const_smul (μ : Measure E) (N : ℕ) (c : 𝕜) (f : E → F) (x : E) :
    grandMaximalFunction 𝕜 μ N (c • f) x = ‖c‖ₑ * grandMaximalFunction 𝕜 μ N f x := by
  simp [grandMaximalFunction_def, ENNReal.mul_iSup]

/-- The grand maximal function is subadditive whenever the dilated convolutions of `f` and `g`
exist for every `φ ∈ schwartzUnitBall E 𝕜 N`, `0 < t`, and `dist y x < t`. -/
theorem grandMaximalFunction_add_le {μ : Measure E} {N : ℕ} {f g : E → F} {x : E}
    (hf : ∀ φ ∈ schwartzUnitBall E 𝕜 N, ∀ t : ℝ, 0 < t → ∀ y : E, dist y x < t →
      ConvolutionExistsAt (fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) f y (lsmul 𝕜 𝕜) μ)
    (hg : ∀ φ ∈ schwartzUnitBall E 𝕜 N, ∀ t : ℝ, 0 < t → ∀ y : E, dist y x < t →
      ConvolutionExistsAt (fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) g y (lsmul 𝕜 𝕜) μ) :
    grandMaximalFunction 𝕜 μ N (f + g) x ≤
      grandMaximalFunction 𝕜 μ N f x + grandMaximalFunction 𝕜 μ N g x :=
  (grandMaximalFunction_le_iff 𝕜).2 fun φ hφ =>
    (nontangentialSmoothMaximalFunction_add_le
      (fun t ht y hy => hf φ hφ t ht y (one_mul t ▸ hy))
      (fun t ht y hy => hg φ hφ t ht y (one_mul t ▸ hy))).trans <|
      add_le_add (nontangentialSmoothMaximalFunction_le_grandMaximalFunction 𝕜 hφ f x)
        (nontangentialSmoothMaximalFunction_le_grandMaximalFunction 𝕜 hφ g x)

/-- A.e.-equal functions have equal grand maximal functions under left- and neg-invariant `μ`. -/
theorem grandMaximalFunction_congr_ae {μ : Measure E} [MeasurableAdd E] [MeasurableNeg E]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {N : ℕ} {f g : E → F} (h : f =ᵐ[μ] g) (x : E) :
    grandMaximalFunction 𝕜 μ N f x = grandMaximalFunction 𝕜 μ N g x := by
  simp only [grandMaximalFunction_def]
  refine iSup_congr fun φ => iSup_congr fun _ =>
    nontangentialSmoothMaximalFunction_congr_ae h x

end Grand

end TauCeti
