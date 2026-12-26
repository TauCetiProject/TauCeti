/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.UnitClosedBall
public import TauCeti.MeasureTheory.Integral.MaximalFunction.Smooth
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The grand maximal function

On a real normed space `E` with a measure `μ`, this file defines the grand maximal function for
the real Hardy space `H¹(ℝⁿ)` using the Schwartz closed unit ball `TauCeti.schwartzUnitClosedBall`
and the
aperture-one nontangential smooth maximal function
`TauCeti.nontangentialSmoothMaximalFunction`:
* `TauCeti.grandMaximalFunction`:
  `𝓜_N f x = ⨆ φ ∈ schwartzUnitClosedBall E 𝕜 N, M^*_{1, φ} f x`,
with its defining equation, supremum and strict-superlevel characterizations, algebraic properties,
and antitonicity in `N`. The supremum runs over the seminorm-normalized ball and not over the class
`𝔉_N` of Stein's book, which is normalized by partial derivatives; no comparison between the two
maximal functions is proved here.

For every Schwartz function `φ`, with `p` the seminorm whose closed unit ball is
`schwartzUnitClosedBall E 𝕜 N`:
* `TauCeti.nontangentialSmoothMaximalFunction_le_ofReal_mul_grandMaximalFunction`:
  `M^*_{1, φ} f ≤ p φ * 𝓜_N f`;
* `TauCeti.smoothMaximalFunction_le_ofReal_mul_grandMaximalFunction`: `M_φ f ≤ p φ * 𝓜_N f`.

For an additive Haar measure on a finite-dimensional space,
`TauCeti.grandMaximalFunction_inv_pow_finrank_smul_comp_inv_smul` is the `L¹`-dilation equivariance.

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

/-- The **grand maximal function** of order `N`:
`𝓜_N f x = ⨆ φ ∈ schwartzUnitClosedBall E 𝕜 N, M^*_{1, φ} f x`, the supremum over the
seminorm-normalized ball. -/
def grandMaximalFunction (μ : Measure E) (N : ℕ) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ φ ∈ schwartzUnitClosedBall E 𝕜 N, nontangentialSmoothMaximalFunction μ 1 φ f x

/-- Unfolding lemma for `TauCeti.grandMaximalFunction`. -/
theorem grandMaximalFunction_def (μ : Measure E) (N : ℕ) (f : E → F) (x : E) :
    grandMaximalFunction 𝕜 μ N f x =
      ⨆ φ ∈ schwartzUnitClosedBall E 𝕜 N, nontangentialSmoothMaximalFunction μ 1 φ f x := (rfl)

/-- For every `φ ∈ schwartzUnitClosedBall E 𝕜 N`, its aperture-one nontangential smooth maximal
function is bounded by `grandMaximalFunction 𝕜 μ N f x`. -/
theorem nontangentialSmoothMaximalFunction_le_grandMaximalFunction {μ : Measure E} {N : ℕ}
    {φ : 𝓢(E, 𝕜)} (hφ : φ ∈ schwartzUnitClosedBall E 𝕜 N) (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ 1 φ f x ≤ grandMaximalFunction 𝕜 μ N f x :=
  le_biSup (fun ψ : 𝓢(E, 𝕜) => nontangentialSmoothMaximalFunction μ 1 ψ f x) hφ

/-- **The grand maximal function controls the aperture-one nontangential smooth maximal function of
every Schwartz function `φ`**: `M^*_{1, φ} f x ≤ p φ * 𝓜_N f x`, where `p` is the finite supremum of
`schwartzSeminormFamily ℝ E 𝕜` over `k, m ≤ N`. -/
theorem nontangentialSmoothMaximalFunction_le_ofReal_mul_grandMaximalFunction (μ : Measure E)
    (N : ℕ) (φ : 𝓢(E, 𝕜)) (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ 1 φ f x ≤
      ENNReal.ofReal ((Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E 𝕜) φ) *
        grandMaximalFunction 𝕜 μ N f x := by
  have : IsScalarTower ℝ 𝕜 𝕜 := ContinuousSMul.isScalarTower_real 𝕜 𝕜
  obtain ⟨ψ, hψ, h⟩ := exists_mem_schwartzUnitClosedBall_smul_eq N φ
  generalize hC : (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E 𝕜) φ = C at h ⊢
  have hC0 : 0 ≤ C := hC ▸ apply_nonneg _ _
  have hφ : (φ : E → 𝕜) = (C • (1 : 𝕜)) • (ψ : E → 𝕜) := by
    ext z
    rw [← h, smul_apply, Pi.smul_apply, smul_one_smul]
  rw [hφ, nontangentialSmoothMaximalFunction_const_smul_left, eNorm_smul, eNorm_one, mul_one,
    Real.eNorm_of_nonneg hC0]
  gcongr
  exact nontangentialSmoothMaximalFunction_le_grandMaximalFunction 𝕜 hψ f x

/-- **The grand maximal function controls the smooth maximal function of every Schwartz function
`φ`**: `M_φ f x ≤ p φ * 𝓜_N f x`, where `p` is the finite supremum of `schwartzSeminormFamily ℝ E 𝕜`
over `k, m ≤ N`. -/
theorem smoothMaximalFunction_le_ofReal_mul_grandMaximalFunction (μ : Measure E) (N : ℕ)
    (φ : 𝓢(E, 𝕜)) (f : E → F) (x : E) :
    smoothMaximalFunction μ φ f x ≤
      ENNReal.ofReal ((Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E 𝕜) φ) *
        grandMaximalFunction 𝕜 μ N f x :=
  (smoothMaximalFunction_le_nontangentialSmoothMaximalFunction μ one_pos φ f x).trans
    (nontangentialSmoothMaximalFunction_le_ofReal_mul_grandMaximalFunction 𝕜 μ N φ f x)

/-- Upper-bound characterization of `grandMaximalFunction`. -/
theorem grandMaximalFunction_le_iff {μ : Measure E} {N : ℕ} {f : E → F} {x : E} {C : ℝ≥0∞} :
    grandMaximalFunction 𝕜 μ N f x ≤ C ↔
      ∀ φ ∈ schwartzUnitClosedBall E 𝕜 N, nontangentialSmoothMaximalFunction μ 1 φ f x ≤ C := by
  simp only [grandMaximalFunction_def, iSup₂_le_iff]

/-- Strict lower-bound witness characterization of `grandMaximalFunction`. -/
theorem lt_grandMaximalFunction_iff {μ : Measure E} {N : ℕ} {f : E → F} {x : E} {a : ℝ≥0∞} :
    a < grandMaximalFunction 𝕜 μ N f x ↔
      ∃ φ ∈ schwartzUnitClosedBall E 𝕜 N, a < nontangentialSmoothMaximalFunction μ 1 φ f x := by
  simp only [grandMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- The grand maximal function is antitone in the Schwartz order `N`. -/
@[gcongr]
theorem grandMaximalFunction_anti {μ : Measure E} {M N : ℕ} (hMN : M ≤ N) (f : E → F)
    (x : E) : grandMaximalFunction 𝕜 μ N f x ≤ grandMaximalFunction 𝕜 μ M f x :=
  biSup_mono (schwartzUnitClosedBall_anti hMN)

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

/-- The grand maximal function is subadditive whenever the dilated convolutions of `f`
exist for every `φ ∈ schwartzUnitClosedBall E 𝕜 N`, `0 < t`, and `dist y x < t`. -/
theorem grandMaximalFunction_add_le {μ : Measure E} {N : ℕ} {f g : E → F} {x : E}
    (hf : ∀ φ ∈ schwartzUnitClosedBall E 𝕜 N, ∀ t : ℝ, 0 < t → ∀ y : E, dist y x < t →
      ConvolutionExistsAt (fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) f y (lsmul 𝕜 𝕜) μ) :
    grandMaximalFunction 𝕜 μ N (f + g) x ≤
      grandMaximalFunction 𝕜 μ N f x + grandMaximalFunction 𝕜 μ N g x :=
  (grandMaximalFunction_le_iff 𝕜).2 fun φ hφ =>
    (nontangentialSmoothMaximalFunction_add_le
      (fun t ht y hy => hf φ hφ t ht y (one_mul t ▸ hy))).trans <|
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

section Haar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  [NormedSpace ℝ 𝕜] [NormedSpace 𝕜 F]

/-- **`L¹`-dilation equivariance** of the grand maximal function:
`𝓜_N (f_s) x = (s ^ n)⁻¹ * 𝓜_N f (s⁻¹ • x)` for `s > 0`. -/
theorem grandMaximalFunction_inv_pow_finrank_smul_comp_inv_smul (N : ℕ) (f : E → F) {s : ℝ}
    (hs : 0 < s) (x : E) :
    grandMaximalFunction 𝕜 μ N (fun y => (s ^ finrank ℝ E)⁻¹ • f (s⁻¹ • y)) x =
      ENNReal.ofReal (s ^ finrank ℝ E)⁻¹ * grandMaximalFunction 𝕜 μ N f (s⁻¹ • x) := by
  simp only [grandMaximalFunction_def, ENNReal.mul_iSup,
    nontangentialSmoothMaximalFunction_inv_pow_finrank_smul_comp_inv_smul _ _ f hs]

end Haar

end TauCeti
