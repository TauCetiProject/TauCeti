/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Nontangential smooth and grand maximal functions

On a real normed space `E` of dimension `n = Module.finrank ℝ E` with a measure `μ`, this file
defines foundational maximal functions for the real Hardy space `H¹(ℝⁿ)` using the `L¹`-normalized
dilation `φ_t(y) = (t ^ n)⁻¹ • φ (t⁻¹ • y)`:
* `TauCeti.schwartzUnitBall`: the unit ball `𝔉_N` of Schwartz functions of order `≤ N`;
* `TauCeti.nontangentialSmoothMaximalFunction`:
  `M^*_{α, φ} f x = ⨆ t > 0, ⨆ dist y x < α * t, ‖(φ_t ⋆ f) y‖ₑ`;
* `TauCeti.grandMaximalFunction`: `𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x`,
with their supremum characterizations, algebraic properties, and monotonicity in `α` and `N`.

## References
* E. M. Stein, *Harmonic Analysis*, Princeton Univ. Press, 1993, Chapter III, §1.1–1.2.
-/

public noncomputable section

open MeasureTheory Module ContinuousLinearMap
open scoped ENNReal Convolution SchwartzMap

namespace TauCeti

section SchwartzUnitBall
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The unit ball `𝔉_N` of `𝓢(E, G)` with `SchwartzMap.seminorm ℝ k m φ ≤ 1` for `k, m ≤ N`. -/
def schwartzUnitBall (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (N : ℕ) : Set 𝓢(E, G) :=
  {φ | ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1}

/-- Membership in `schwartzUnitBall`. -/
@[simp]
theorem mem_schwartzUnitBall {N : ℕ} {φ : 𝓢(E, G)} :
    φ ∈ schwartzUnitBall E G N ↔
      ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1 := Iff.rfl

/-- `schwartzUnitBall` is antitone in the order `N`. -/
@[gcongr]
theorem schwartzUnitBall_anti {M N : ℕ} (hMN : M ≤ N) :
    schwartzUnitBall E G N ⊆ schwartzUnitBall E G M :=
  fun _ hφ k hk m hm => hφ k (hk.trans hMN) m (hm.trans hMN)
end SchwartzUnitBall

section Nontangential
variable {E 𝕜 F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] [Dist E]
  [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- The **nontangential smooth maximal function** of aperture `α` for `φ : E → 𝕜`:
`M^*_{α, φ} f x = ⨆ t > 0, ⨆ dist y x < α * t, ‖(φ_t ⋆ f) y‖ₑ`. -/
def nontangentialSmoothMaximalFunction (μ : Measure E) (α : ℝ) (φ : E → 𝕜) (f : E → F)
    (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t) (y : E) (_ : dist y x < α * t),
    ‖((fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ

/-- For `0 < t` and `dist y x < α * t`, the extended norm of the dilated convolution at `y` is
bounded by `nontangentialSmoothMaximalFunction μ α φ f x`. -/
theorem eNorm_convolution_le_nontangentialSmoothMaximalFunction (μ : Measure E) {α : ℝ}
    (φ : E → 𝕜) (f : E → F) {t : ℝ} (ht : 0 < t) {x y : E} (hy : dist y x < α * t) :
    ‖((fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ ≤
      nontangentialSmoothMaximalFunction μ α φ f x :=
  le_iSup₂_of_le t ht (le_iSup₂_of_le y hy le_rfl)

/-- Upper-bound characterization of `nontangentialSmoothMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_le_iff {μ : Measure E} {α : ℝ} {φ : E → 𝕜}
    {f : E → F} {x : E} {C : ℝ≥0∞} :
    nontangentialSmoothMaximalFunction μ α φ f x ≤ C ↔
      ∀ t : ℝ, 0 < t → ∀ y : E, dist y x < α * t →
        ‖((fun z => (t ^ finrank ℝ E)⁻¹ • φ (t⁻¹ • z)) ⋆[lsmul 𝕜 𝕜, μ] f) y‖ₑ ≤ C :=
  ⟨fun h _ ht _ hy =>
      (eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ f ht hy).trans h,
    fun h => iSup₂_le fun t ht => iSup₂_le fun y hy => h t ht y hy⟩

/-- Monotonicity of `nontangentialSmoothMaximalFunction` in the aperture `α`. -/
@[gcongr]
theorem nontangentialSmoothMaximalFunction_mono {μ : Measure E} {α β : ℝ} (hαβ : α ≤ β)
    (φ : E → 𝕜) (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ f x ≤
      nontangentialSmoothMaximalFunction μ β φ f x :=
  nontangentialSmoothMaximalFunction_le_iff.2 fun _ ht _ hy =>
    eNorm_convolution_le_nontangentialSmoothMaximalFunction μ φ f ht
      (hy.trans_le (mul_le_mul_of_nonneg_right hαβ ht.le))

/-- The nontangential smooth maximal function of the zero map is zero. -/
@[simp]
theorem nontangentialSmoothMaximalFunction_zero (μ : Measure E) (α : ℝ) (φ : E → 𝕜) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (0 : E → F) x = 0 := by
  simp [nontangentialSmoothMaximalFunction]

/-- Negating `f` leaves its nontangential smooth maximal function unchanged. -/
@[simp]
theorem nontangentialSmoothMaximalFunction_neg (μ : Measure E) (α : ℝ) (φ : E → 𝕜)
    (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ α φ (-f) x =
      nontangentialSmoothMaximalFunction μ α φ f x := by
  simp [nontangentialSmoothMaximalFunction, convolution_def, integral_neg]
end Nontangential

section Grand
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  [NormedSpace ℝ 𝕜] [NormedSpace 𝕜 F]

/-- The **grand maximal function** of order `N`: `𝓜_N f x = ⨆ φ ∈ 𝔉_N, M^*_{1, φ} f x`. -/
def grandMaximalFunction (μ : Measure E) (N : ℕ) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ φ ∈ schwartzUnitBall E 𝕜 N, nontangentialSmoothMaximalFunction μ 1 φ f x

/-- Every normalized Schwartz kernel `φ ∈ 𝔉_N` is bounded by `grandMaximalFunction`. -/
theorem nontangentialSmoothMaximalFunction_le_grandMaximalFunction {μ : Measure E} {N : ℕ}
    {φ : 𝓢(E, 𝕜)} (hφ : φ ∈ schwartzUnitBall E 𝕜 N) (f : E → F) (x : E) :
    nontangentialSmoothMaximalFunction μ 1 φ f x ≤ grandMaximalFunction 𝕜 μ N f x :=
  le_biSup (fun ψ : 𝓢(E, 𝕜) => nontangentialSmoothMaximalFunction μ 1 ψ f x) hφ

/-- Upper-bound characterization of `grandMaximalFunction`. -/
theorem grandMaximalFunction_le_iff {μ : Measure E} {N : ℕ} {f : E → F} {x : E} {C : ℝ≥0∞} :
    grandMaximalFunction 𝕜 μ N f x ≤ C ↔
      ∀ φ ∈ schwartzUnitBall E 𝕜 N, nontangentialSmoothMaximalFunction μ 1 φ f x ≤ C :=
  ⟨fun h _ hφ => (nontangentialSmoothMaximalFunction_le_grandMaximalFunction 𝕜 hφ f x).trans h,
    fun h => iSup₂_le h⟩

/-- The grand maximal function is antitone in the Schwartz order `N`. -/
@[gcongr]
theorem grandMaximalFunction_anti {μ : Measure E} {M N : ℕ} (hMN : M ≤ N) (f : E → F)
    (x : E) : grandMaximalFunction 𝕜 μ N f x ≤ grandMaximalFunction 𝕜 μ M f x :=
  biSup_mono (schwartzUnitBall_anti hMN)

/-- The grand maximal function of the zero map is zero. -/
@[simp]
theorem grandMaximalFunction_zero (μ : Measure E) (N : ℕ) (x : E) :
    grandMaximalFunction 𝕜 μ N (0 : E → F) x = 0 := by simp [grandMaximalFunction]

/-- Negating `f` leaves its grand maximal function unchanged. -/
@[simp]
theorem grandMaximalFunction_neg (μ : Measure E) (N : ℕ) (f : E → F) (x : E) :
    grandMaximalFunction 𝕜 μ N (-f) x = grandMaximalFunction 𝕜 μ N f x := by
  simp [grandMaximalFunction]
end Grand
end TauCeti
