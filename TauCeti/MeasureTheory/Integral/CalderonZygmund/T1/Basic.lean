/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.DistRpow

/-!
# Standard kernels, weak boundedness, and `T(1) ∈ BMO`

This file sets up the core definitions and basic API of the David–Journé `T(1)` theorem for a
complex bilinear form `B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ` on a finite-dimensional real normed
space `V` of dimension `n = Module.finrank ℝ V`:

* `TauCeti.IsStandardKernel`: the pure off-diagonal size and Hölder smoothness estimates on a
  kernel `K : V → V → ℂ`, decoupled from `L²` boundedness.
* `TauCeti.HasOffDiagKernel`: the off-diagonal representation
  `B f g = ∫ x, ∫ y, K x y * f y * g x` for compactly supported Schwartz functions with
  disjoint supports.
* `TauCeti.IsNormalizedBump` and `TauCeti.HasWeakBoundedness`: normalized smooth bumps of
  order `N` at scale `R` and the weak boundedness property `‖B φ ψ‖ ≤ C Rⁿ`.
* `TauCeti.pairingOne`, `TauCeti.HasOneInBMO` and `TauCeti.HasOneEqZero`: the pairing
  `⟨T1, g⟩ = B η g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x` for mean-zero compactly
  supported Schwartz functions `g`, its independence of the cutoff `η`, and the condition
  `T1 ∈ BMO` (and `T1 = 0`).

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Chapter VII, §3.
-/

public section

open MeasureTheory Metric Set SchwartzMap
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Standard kernels -/

section StandardKernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A **standard Calderón–Zygmund kernel** on a finite-dimensional real normed space `V` of
dimension `n = Module.finrank ℝ V` with constant `C : ℝ≥0` and smoothness exponent `δ > 0`:

* size: `‖K x y‖ ≤ C / dist x y ^ n` for `x ≠ y`;
* smoothness in both variables:
  `‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤ C * dist y y' ^ δ / dist x y ^ (n + δ)`
  whenever `2 * dist y y' < dist x y`. -/
structure IsStandardKernel (K : V → V → ℂ) (C : ℝ≥0) (δ : ℝ) : Prop where
  /-- The smoothness exponent is positive. -/
  exponent_pos : 0 < δ
  /-- The size estimate off the diagonal. -/
  norm_le : ∀ x y, x ≠ y → ‖K x y‖ ≤ C / dist x y ^ Module.finrank ℝ V
  /-- The Hölder smoothness estimate in both variables. -/
  norm_sub_add_norm_sub_le : ∀ x y y', 2 * dist y y' < dist x y →
    ‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤
      C * dist y y' ^ δ / dist x y ^ (Module.finrank ℝ V + δ)

namespace IsStandardKernel

variable {K K₁ K₂ : V → V → ℂ} {C C₁ C₂ : ℝ≥0} {δ : ℝ}

/-- The zero kernel is a standard kernel for every nonnegative constant and positive exponent. -/
theorem zero (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : IsStandardKernel (0 : V → V → ℂ) C δ where
  exponent_pos := hδ
  norm_le x y _ := by simp only [Pi.zero_apply, norm_zero]; positivity
  norm_sub_add_norm_sub_le x y y' _ := by
    simp only [Pi.zero_apply, sub_self, norm_zero, add_zero]; positivity

/-- A standard kernel remains standard with any larger constant. -/
theorem mono (h : IsStandardKernel K C δ) {C' : ℝ≥0} (hC : C ≤ C') :
    IsStandardKernel K C' δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := (h.norm_le x y hxy).trans (by gcongr)
  norm_sub_add_norm_sub_le x y y' hy := (h.norm_sub_add_norm_sub_le x y y' hy).trans (by gcongr)

/-- Lowering the smoothness exponent preserves the standard kernel estimates with the same
constant, since `dist y y' / dist x y < 1 / 2 < 1` in the smoothness region. -/
theorem mono_exponent (h : IsStandardKernel K C δ) {δ' : ℝ} (hδ' : 0 < δ') (hδ : δ' ≤ δ) :
    IsStandardKernel K C δ' where
  exponent_pos := hδ'
  norm_le := h.norm_le
  norm_sub_add_norm_sub_le x y y' hy := by
    have hd : 0 < dist x y := lt_of_le_of_lt (by positivity) hy
    refine (h.norm_sub_add_norm_sub_le x y y' hy).trans ?_
    rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := y')) with h0 | h0
    · simp [← h0, Real.zero_rpow h.exponent_pos.ne', Real.zero_rpow hδ'.ne']
    · have hratio : dist y y' / dist x y ≤ 1 := (div_le_one hd).2 (by linarith)
      have hpow : (dist y y' / dist x y) ^ δ ≤ (dist y y' / dist x y) ^ δ' :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos h0 hd) hratio hδ
      have hrw (e : ℝ) : (C : ℝ) * dist y y' ^ e / dist x y ^ (Module.finrank ℝ V + e) =
          (C : ℝ) / dist x y ^ Module.finrank ℝ V * (dist y y' / dist x y) ^ e := by
        rw [Real.div_rpow dist_nonneg hd.le, Real.rpow_add hd, Real.rpow_natCast]; ring
      rw [hrw δ, hrw δ']
      gcongr

/-- Transposing the variables preserves a standard kernel with the same constant and exponent. -/
theorem swap (h : IsStandardKernel K C δ) :
    IsStandardKernel (fun x y ↦ K y x) C δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by simpa only [dist_comm] using h.norm_le y x hxy.symm
  norm_sub_add_norm_sub_le x y y' hy := by
    rw [add_comm]
    exact h.norm_sub_add_norm_sub_le x y y' hy

/-- Taking the conjugate transpose preserves a standard kernel. -/
theorem conj_swap (h : IsStandardKernel K C δ) :
    IsStandardKernel (fun x y ↦ starRingEnd ℂ (K y x)) C δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by
    simpa only [RCLike.norm_conj, dist_comm] using h.norm_le y x hxy.symm
  norm_sub_add_norm_sub_le x y y' hy := by
    have h1 : ‖starRingEnd ℂ (K y x) - starRingEnd ℂ (K y' x)‖ = ‖K y x - K y' x‖ := by
      rw [← map_sub, RCLike.norm_conj]
    have h2 : ‖starRingEnd ℂ (K x y) - starRingEnd ℂ (K x y')‖ = ‖K x y - K x y'‖ := by
      rw [← map_sub, RCLike.norm_conj]
    rw [h1, h2, add_comm]
    exact h.norm_sub_add_norm_sub_le x y y' hy

/-- The sum of two standard kernels with the same exponent is a standard kernel. -/
theorem add (h₁ : IsStandardKernel K₁ C₁ δ) (h₂ : IsStandardKernel K₂ C₂ δ) :
    IsStandardKernel (K₁ + K₂) (C₁ + C₂) δ where
  exponent_pos := h₁.exponent_pos
  norm_le x y hxy := by
    calc ‖K₁ x y + K₂ x y‖
        ≤ ‖K₁ x y‖ + ‖K₂ x y‖ := norm_add_le _ _
      _ ≤ C₁ / dist x y ^ Module.finrank ℝ V + C₂ / dist x y ^ Module.finrank ℝ V :=
          add_le_add (h₁.norm_le x y hxy) (h₂.norm_le x y hxy)
      _ = (C₁ + C₂ : ℝ≥0) / dist x y ^ Module.finrank ℝ V := by push_cast; ring
  norm_sub_add_norm_sub_le x y y' hy := by
    have htri₁ : ‖(K₁ x y + K₂ x y) - (K₁ x y' + K₂ x y')‖ ≤
        ‖K₁ x y - K₁ x y'‖ + ‖K₂ x y - K₂ x y'‖ := by
      simpa only [add_sub_add_comm] using norm_add_le (K₁ x y - K₁ x y') (K₂ x y - K₂ x y')
    have htri₂ : ‖(K₁ y x + K₂ y x) - (K₁ y' x + K₂ y' x)‖ ≤
        ‖K₁ y x - K₁ y' x‖ + ‖K₂ y x - K₂ y' x‖ := by
      simpa only [add_sub_add_comm] using norm_add_le (K₁ y x - K₁ y' x) (K₂ y x - K₂ y' x)
    calc ‖(K₁ + K₂) x y - (K₁ + K₂) x y'‖ + ‖(K₁ + K₂) y x - (K₁ + K₂) y' x‖
        ≤ (‖K₁ x y - K₁ x y'‖ + ‖K₁ y x - K₁ y' x‖) +
            (‖K₂ x y - K₂ x y'‖ + ‖K₂ y x - K₂ y' x‖) := by
          dsimp [Pi.add_apply]; linarith
      _ ≤ C₁ * dist y y' ^ δ / dist x y ^ (Module.finrank ℝ V + δ) +
            C₂ * dist y y' ^ δ / dist x y ^ (Module.finrank ℝ V + δ) :=
          add_le_add (h₁.norm_sub_add_norm_sub_le x y y' hy) (h₂.norm_sub_add_norm_sub_le x y y' hy)
      _ = (C₁ + C₂ : ℝ≥0) * dist y y' ^ δ / dist x y ^ (Module.finrank ℝ V + δ) := by
          push_cast; ring

/-- Scaling a standard kernel multiplies its constant by `‖c‖₊`. -/
theorem smul (h : IsStandardKernel K C δ) (c : ℂ) :
    IsStandardKernel (c • K) (‖c‖₊ * C) δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by
    have h1 : (c • K) x y = c * K x y := rfl
    rw [h1, norm_mul, NNReal.coe_mul, coe_nnNorm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_le x y hxy) (norm_nonneg c)
  norm_sub_add_norm_sub_le x y y' hy := by
    have h1 : ∀ a b, (c • K) a b = c * K a b := fun _ _ ↦ rfl
    simp_rw [h1, ← mul_sub, norm_mul, ← mul_add]
    rw [NNReal.coe_mul, coe_nnNorm, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_sub_add_norm_sub_le x y y' hy) (norm_nonneg c)

/-- Negating a standard kernel preserves its constant and exponent. -/
theorem neg (h : IsStandardKernel K C δ) : IsStandardKernel (-K) C δ := by
  simpa using h.smul (-1)

/-- The difference of two standard kernels with the same exponent is a standard kernel. -/
theorem sub (h₁ : IsStandardKernel K₁ C₁ δ) (h₂ : IsStandardKernel K₂ C₂ δ) :
    IsStandardKernel (K₁ - K₂) (C₁ + C₂) δ := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Smoothness in the first variable alone. -/
theorem norm_sub_left_le (h : IsStandardKernel K C δ) {x x' y : V}
    (hxy : 2 * dist x x' < dist y x) :
    ‖K x y - K x' y‖ ≤ C * dist x x' ^ δ / dist y x ^ (Module.finrank ℝ V + δ) :=
  le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h.norm_sub_add_norm_sub_le y x x' hxy)

/-- Smoothness in the second variable alone. -/
theorem norm_sub_right_le (h : IsStandardKernel K C δ) {x y y' : V}
    (hxy : 2 * dist y y' < dist x y) :
    ‖K x y - K x y'‖ ≤ C * dist y y' ^ δ / dist x y ^ (Module.finrank ℝ V + δ) :=
  le_trans (le_add_of_nonneg_right (norm_nonneg _)) (h.norm_sub_add_norm_sub_le x y y' hxy)

/-- Continuity of the auxiliary oscillation bound used in `continuousOn_uncurry`. -/
private theorem continuousAt_oscillationBound (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) {x₀ y₀ : V}
    (hxy : x₀ ≠ y₀) :
    ContinuousAt (fun p : V × V ↦
      (C : ℝ) * dist p.2 y₀ ^ δ / dist p.1 p.2 ^ (Module.finrank ℝ V + δ) +
      (C : ℝ) * dist p.1 x₀ ^ δ / dist y₀ p.1 ^ (Module.finrank ℝ V + δ)) (x₀, y₀) := by
  have hd : 0 < dist x₀ y₀ := dist_pos.2 hxy
  have hpow : ∀ {f : V × V → ℝ}, Continuous f → (∀ p, 0 ≤ f p) → ∀ {e : ℝ}, 0 ≤ e →
      Continuous fun p ↦ f p ^ e := fun hf _ _ he ↦ hf.rpow_const fun _ ↦ Or.inr he
  refine ContinuousAt.add (ContinuousAt.div ?_ ?_ ?_) (ContinuousAt.div ?_ ?_ ?_)
  · exact (continuous_const.mul (hpow (continuous_snd.dist continuous_const)
      (fun _ ↦ dist_nonneg) hδ.le)).continuousAt
  · exact (hpow (continuous_fst.dist continuous_snd) (fun _ ↦ dist_nonneg)
      (by positivity)).continuousAt
  · exact (Real.rpow_pos_of_pos hd _).ne'
  · exact (continuous_const.mul (hpow (continuous_fst.dist continuous_const)
      (fun _ ↦ dist_nonneg) hδ.le)).continuousAt
  · exact (hpow (continuous_const.dist continuous_fst) (fun _ ↦ dist_nonneg)
      (by positivity)).continuousAt
  · exact (Real.rpow_pos_of_pos (dist_pos.2 hxy.symm) _).ne'

/-- A standard kernel is continuous off the diagonal. -/
theorem continuousOn_uncurry (h : IsStandardKernel K C δ) :
    ContinuousOn (Function.uncurry K) {p : V × V | p.1 ≠ p.2} := by
  rintro ⟨x₀, y₀⟩ (hxy : x₀ ≠ y₀)
  refine ContinuousAt.continuousWithinAt ?_
  have hd : 0 < dist x₀ y₀ := dist_pos.2 hxy
  set b : V × V → ℝ := fun p ↦
    (C : ℝ) * dist p.2 y₀ ^ δ / dist p.1 p.2 ^ (Module.finrank ℝ V + δ) +
    (C : ℝ) * dist p.1 x₀ ^ δ / dist y₀ p.1 ^ (Module.finrank ℝ V + δ)
  have hb : ContinuousAt b (x₀, y₀) := continuousAt_oscillationBound C h.exponent_pos hxy
  have hb0 : b (x₀, y₀) = 0 := by simp [b, Real.zero_rpow h.exponent_pos.ne']
  refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  obtain ⟨r₁, hr₁, hbr⟩ := Metric.continuousAt_iff.1 hb ε hε
  refine ⟨min r₁ (dist x₀ y₀ / 5), lt_min hr₁ (by positivity), fun ⟨x, y⟩ hp ↦ ?_⟩
  have h1 : dist (x, y) (x₀, y₀) < r₁ := lt_of_lt_of_le hp (min_le_left _ _)
  have h2 : dist (x, y) (x₀, y₀) < dist x₀ y₀ / 5 := lt_of_lt_of_le hp (min_le_right _ _)
  have hx : dist x x₀ < dist x₀ y₀ / 5 := lt_of_le_of_lt (le_max_left _ _) h2
  have hy : dist y y₀ < dist x₀ y₀ / 5 := lt_of_le_of_lt (le_max_right _ _) h2
  have hxy' : 2 * dist y y₀ < dist x y := by
    have htri1 := dist_triangle x₀ x y
    have htri2 := dist_triangle x₀ y y₀
    rw [dist_comm x₀ x] at htri1
    linarith
  have hyx' : 2 * dist x x₀ < dist y₀ x := by
    have htri := dist_triangle x₀ x y₀
    rw [dist_comm x₀ x, dist_comm x y₀] at htri
    linarith
  have hdist : dist (K x y) (K x₀ y₀) ≤ b (x, y) := by
    calc dist (K x y) (K x₀ y₀)
        ≤ dist (K x y) (K x y₀) + dist (K x y₀) (K x₀ y₀) := dist_triangle _ _ _
      _ = ‖K x y - K x y₀‖ + ‖K x y₀ - K x₀ y₀‖ := by simp [dist_eq_norm]
      _ ≤ b (x, y) := add_le_add (h.norm_sub_right_le hxy') (h.norm_sub_left_le hyx')
  have hlt : b (x, y) < ε := by
    have := hbr h1
    rw [hb0, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  exact hdist.trans_lt hlt

end IsStandardKernel

/-- Every `L²`-bounded Calderón–Zygmund operator (`TauCeti.HasStandardKernel`) has a standard
kernel in the sense of `TauCeti.IsStandardKernel`. -/
theorem HasStandardKernel.isStandardKernel {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {T : Lp F 2 (volume : Measure W) →L[ℂ] Lp F 2 (volume : Measure W)}
    {K : W → W → ℂ} {C : ℝ≥0} {δ : ℝ}
    (h : HasStandardKernel T K C δ) : IsStandardKernel K C δ where
  exponent_pos := h.exponent_pos
  norm_le := h.norm_le
  norm_sub_add_norm_sub_le := h.norm_sub_add_norm_sub_le

end StandardKernel

/-! ### Off-diagonal kernel representation for Schwartz bilinear forms -/

section Bilinear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A continuous function on a compact set `s` that vanishes outside `s` is integrable on
the whole space. -/
private theorem integrable_of_continuousOn_compact_of_support_subset {X E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [NormedAddCommGroup E]
    {f : X → E} {s : Set X} (hs : IsCompact s) (hcont : ContinuousOn f s)
    (hsupp : Function.support f ⊆ s) : Integrable f μ := by
  have hind : Integrable (s.indicator f) μ :=
    (integrable_indicator_iff hs.isClosed.measurableSet).2 (hcont.integrableOn_compact hs)
  refine hind.congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ s
  · simp [hx]
  · rw [Set.indicator_of_notMem hx]
    symm
    by_contra hne
    exact hx (hsupp hne)

/-- A bilinear form `B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ` **has off-diagonal kernel** `K` if
for all compactly supported Schwartz functions `f, g` with disjoint supports,
`B f g = ∫ x, ∫ y, K x y * f y * g x`. -/
@[expose] def HasOffDiagKernel (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) : Prop :=
  ∀ f g : 𝓢(V, ℂ), HasCompactSupport f → HasCompactSupport g →
    Disjoint (tsupport f) (tsupport g) →
    B f g = ∫ x, ∫ y, K x y * f y * g x

/-- Unfolding lemma for `HasOffDiagKernel`. -/
theorem hasOffDiagKernel_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} :
    HasOffDiagKernel B K ↔ ∀ f g : 𝓢(V, ℂ), HasCompactSupport f → HasCompactSupport g →
      Disjoint (tsupport f) (tsupport g) → B f g = ∫ x, ∫ y, K x y * f y * g x :=
  Iff.rfl

namespace HasOffDiagKernel

variable {B B₁ B₂ : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K K₁ K₂ : V → V → ℂ}

/-- The zero bilinear form has the zero kernel. -/
theorem zero : HasOffDiagKernel (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) 0 := by
  intro f g _ _ _; simp

/-- Scaling a bilinear form scales its kernel. -/
theorem smul (h : HasOffDiagKernel B K) (c : ℂ) : HasOffDiagKernel (c • B) (c • K) := by
  intro f g hf hg hdisj
  have h1 : ∀ x y, (c • K) x y = c * K x y := fun _ _ ↦ rfl
  simp_rw [LinearMap.smul_apply, smul_eq_mul, h1, mul_assoc, integral_const_mul]
  rw [h f g hf hg hdisj]
  simp_rw [mul_assoc]

/-- Negating a bilinear form negates its kernel. -/
theorem neg (h : HasOffDiagKernel B K) : HasOffDiagKernel (-B) (-K) := by
  have h1 := h.smul (-1 : ℂ)
  rwa [neg_one_smul ℂ B, neg_one_smul ℂ K] at h1

/-- For a standard kernel `K` and compactly supported Schwartz functions `f, g` with disjoint
supports, the product `(x, y) ↦ K x y * f y * g x` is integrable on `V × V`. -/
theorem integrable_uncurry_of_isStandardKernel {C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardKernel K C δ) {f g : 𝓢(V, ℂ)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hdisj : Disjoint (tsupport f) (tsupport g)) :
    Integrable (fun p : V × V ↦ K p.1 p.2 * f p.2 * g p.1) (volume.prod volume) := by
  have hcont : ContinuousOn (fun p : V × V ↦ K p.1 p.2 * f p.2 * g p.1)
      (tsupport g ×ˢ tsupport f) := by
    have hsub : tsupport g ×ˢ tsupport f ⊆ {p : V × V | p.1 ≠ p.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
      exact hdisj.le_bot ⟨hxy ▸ hy, hx⟩
    exact ((hK.continuousOn_uncurry.mono hsub).mul
      (f.continuous.comp continuous_snd).continuousOn).mul
      (g.continuous.comp continuous_fst).continuousOn
  have hsupp : Function.support (fun p : V × V ↦ K p.1 p.2 * f p.2 * g p.1) ⊆
      tsupport g ×ˢ tsupport f := by
    rintro ⟨x, y⟩ hne
    exact ⟨subset_tsupport g fun h ↦ hne (by simp [h]),
      subset_tsupport f fun h ↦ hne (by simp [h])⟩
  exact integrable_of_continuousOn_compact_of_support_subset (hg.prod hf) hcont hsupp

/-- The transpose `B.flip` of a bilinear form with standard kernel `K` has kernel
`(x, y) ↦ K y x`. -/
theorem flip {C : ℝ≥0} {δ : ℝ} (h : HasOffDiagKernel B K) (hK : IsStandardKernel K C δ) :
    HasOffDiagKernel B.flip (fun x y ↦ K y x) := by
  intro f g hf hg hdisj
  rw [LinearMap.flip_apply, h g f hg hf hdisj.symm]
  have hint := integrable_uncurry_of_isStandardKernel hK hg hf hdisj.symm
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  ring

/-- The sum of two bilinear forms with standard kernels has the sum of their kernels. -/
theorem add {C₁ C₂ : ℝ≥0} {δ : ℝ} (h₁ : HasOffDiagKernel B₁ K₁) (h₂ : HasOffDiagKernel B₂ K₂)
    (hK₁ : IsStandardKernel K₁ C₁ δ) (hK₂ : IsStandardKernel K₂ C₂ δ) :
    HasOffDiagKernel (B₁ + B₂) (K₁ + K₂) := by
  intro f g hf hg hdisj
  rw [LinearMap.add_apply, LinearMap.add_apply, h₁ f g hf hg hdisj, h₂ f g hf hg hdisj]
  have hint₁ := integrable_uncurry_of_isStandardKernel hK₁ hf hg hdisj
  have hint₂ := integrable_uncurry_of_isStandardKernel hK₂ hf hg hdisj
  rw [← integral_add hint₁.integral_prod_left hint₂.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [hint₁.prod_right_ae, hint₂.prod_right_ae] with x hx₁ hx₂
  rw [← integral_add hx₁ hx₂]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [Pi.add_apply, add_mul]

/-- The difference of two bilinear forms with standard kernels has the difference of their
kernels. -/
theorem sub {C₁ C₂ : ℝ≥0} {δ : ℝ} (h₁ : HasOffDiagKernel B₁ K₁) (h₂ : HasOffDiagKernel B₂ K₂)
    (hK₁ : IsStandardKernel K₁ C₁ δ) (hK₂ : IsStandardKernel K₂ C₂ δ) :
    HasOffDiagKernel (B₁ - B₂) (K₁ - K₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg hK₁ hK₂.neg

end HasOffDiagKernel

end Bilinear

/-! ### Normalized bumps and the weak boundedness property -/

section NormalizedBump

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A Schwartz function `φ : 𝓢(V, ℂ)` is a **normalized bump** of order `N` at `x₀ ∈ V` of
scale `R > 0` if its support is contained in `ball x₀ R` and its Fréchet derivatives satisfy
`‖iteratedFDeriv ℝ k φ x‖ ≤ R ^ (-k)` for every `k ≤ N` and `x ∈ V`. -/
structure IsNormalizedBump (φ : 𝓢(V, ℂ)) (N : ℕ) (x₀ : V) (R : ℝ) : Prop where
  /-- The scale is positive. -/
  radius_pos : 0 < R
  /-- The support lies in the open ball `B(x₀, R)`. -/
  tsupport_subset : tsupport φ ⊆ ball x₀ R
  /-- Derivative bounds of order up to `N`. -/
  norm_iteratedFDeriv_le : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ R ^ (-(k : ℤ))

namespace IsNormalizedBump

variable {φ : 𝓢(V, ℂ)} {N N' : ℕ} {x₀ : V} {R : ℝ}

/-- Every normalized bump is bounded in norm by `1`. -/
theorem norm_le_one (h : IsNormalizedBump φ N x₀ R) (x : V) : ‖φ x‖ ≤ 1 := by
  have h0 := h.norm_iteratedFDeriv_le 0 (Nat.zero_le N) x
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero] using h0

/-- Every normalized bump has compact support. -/
theorem hasCompactSupport [ProperSpace V] (h : IsNormalizedBump φ N x₀ R) : HasCompactSupport φ :=
  (isCompact_closedBall x₀ R).of_isClosed_subset (isClosed_tsupport _)
    (h.tsupport_subset.trans ball_subset_closedBall)

/-- A normalized bump of order `N'` is also a normalized bump of any smaller order `N ≤ N'`. -/
theorem mono_order (h : IsNormalizedBump φ N' x₀ R) (hN : N ≤ N') :
    IsNormalizedBump φ N x₀ R where
  radius_pos := h.radius_pos
  tsupport_subset := h.tsupport_subset
  norm_iteratedFDeriv_le k hk := h.norm_iteratedFDeriv_le k (hk.trans hN)

/-- The zero Schwartz function is a normalized bump of any order at any point and positive
scale. -/
theorem zero (N : ℕ) (x₀ : V) {R : ℝ} (hR : 0 < R) :
    IsNormalizedBump (0 : 𝓢(V, ℂ)) N x₀ R where
  radius_pos := hR
  tsupport_subset := by simp
  norm_iteratedFDeriv_le k _ x := by
    have h0 : ‖iteratedFDeriv ℝ k (0 : 𝓢(V, ℂ)) x‖ = 0 := by
      cases k with
      | zero => simp
      | succ m =>
        have : (⇑(0 : 𝓢(V, ℂ)) : V → ℂ) = fun _ ↦ 0 := rfl
        rw [this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
    rw [h0]
    positivity

/-- Scaling a normalized bump by a scalar of norm at most `1` preserves normalization. -/
theorem smul_of_norm_le_one (h : IsNormalizedBump φ N x₀ R) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsNormalizedBump (c • φ) N x₀ R where
  radius_pos := h.radius_pos
  tsupport_subset :=
    (tsupport_smul_subset_right (fun _ : V ↦ c) (φ : V → ℂ)).trans h.tsupport_subset
  norm_iteratedFDeriv_le k hk x := by
    have hcd : ContDiff ℝ k (φ : V → ℂ) := (φ.smooth ⊤).of_le (by exact_mod_cast le_top)
    have hsm : iteratedFDeriv ℝ k (c • (φ : V → ℂ)) x = c • iteratedFDeriv ℝ k φ x :=
      iteratedFDeriv_const_smul_apply hcd.contDiffAt
    calc ‖iteratedFDeriv ℝ k (c • φ) x‖
        = ‖c‖ * ‖iteratedFDeriv ℝ k φ x‖ := by
          rw [show (⇑(c • φ) : V → ℂ) = c • (φ : V → ℂ) from rfl, hsm, norm_smul]
      _ ≤ 1 * R ^ (-(k : ℤ)) :=
          mul_le_mul hc (h.norm_iteratedFDeriv_le k hk x) (norm_nonneg _) zero_le_one
      _ = R ^ (-(k : ℤ)) := one_mul _

/-- Negating a normalized bump preserves normalization. -/
theorem neg (h : IsNormalizedBump φ N x₀ R) : IsNormalizedBump (-φ) N x₀ R := by
  have := h.smul_of_norm_le_one (c := -1) (by simp)
  simpa only [neg_one_smul] using this

/-- The `L²` norm of a normalized bump at scale `R` is at most `(|B(0, 1)| Rⁿ)^{1/2}`. -/
theorem eLpNorm_two_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {ψ : 𝓢(W, ℂ)} {N : ℕ} {x₀ : W} {R : ℝ} (h : IsNormalizedBump ψ N x₀ R) :
    eLpNorm ψ 2 (volume : Measure W) ≤
      (volume (ball (0 : W) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ W)) ^ (2⁻¹ : ℝ) := by
  have hle : ∀ x, ‖ψ x‖ₑ ≤ ‖(ball x₀ R).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ := fun x ↦ by
    by_cases hx : x ∈ ball x₀ R
    · rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa using h.norm_le_one x)
    · have h0 : ψ x = 0 := by
        by_contra hne
        exact hx (h.tsupport_subset (subset_tsupport _ hne))
      simp [h0]
  calc eLpNorm ψ 2 (volume : Measure W)
      ≤ eLpNorm ((ball x₀ R).indicator (fun _ ↦ (1 : ℝ))) 2 (volume : Measure W) :=
        eLpNorm_mono_eNorm ψ.continuous.aestronglyMeasurable hle
    _ = ‖(1 : ℝ)‖ₑ * volume (ball x₀ R) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_indicator_const (measurableSet_ball.nullMeasurableSet) (by norm_num) (by norm_num)
    _ = (volume (ball (0 : W) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ W)) ^ (2⁻¹ : ℝ) := by
        rw [eNorm_one, one_mul, ENNReal.toReal_ofNat, one_div,
          Measure.addHaar_ball_of_pos volume x₀ h.radius_pos, mul_comm,
          ENNReal.ofReal_pow h.radius_pos.le]

end IsNormalizedBump

/-- A bilinear form `B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ` has the **weak boundedness property**
of order `N` and constant `C ≥ 0` if `‖B φ ψ‖ ≤ C * R ^ n` for every `x₀ ∈ V`, `R > 0`,
and normalized bumps `φ, ψ` of order `N` at `x₀` of scale `R`. -/
@[expose] def HasWeakBoundedness (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (N : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (x₀ : V) (R : ℝ) (φ ψ : 𝓢(V, ℂ)),
    IsNormalizedBump φ N x₀ R → IsNormalizedBump ψ N x₀ R →
    ‖B φ ψ‖ ≤ C * R ^ Module.finrank ℝ V

/-- Unfolding lemma for `HasWeakBoundedness`. -/
theorem hasWeakBoundedness_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {N : ℕ} {C : ℝ} :
    HasWeakBoundedness B N C ↔ 0 ≤ C ∧ ∀ (x₀ : V) (R : ℝ) (φ ψ : 𝓢(V, ℂ)),
      IsNormalizedBump φ N x₀ R → IsNormalizedBump ψ N x₀ R →
      ‖B φ ψ‖ ≤ C * R ^ Module.finrank ℝ V :=
  Iff.rfl

namespace HasWeakBoundedness

variable {B B₁ B₂ : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {N N' : ℕ} {C C₁ C₂ : ℝ}

/-- The zero bilinear form satisfies the weak boundedness property with constant `0`. -/
theorem zero (N : ℕ) : HasWeakBoundedness (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) N 0 :=
  ⟨le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Enlarging the constant preserves the weak boundedness property. -/
theorem mono (h : HasWeakBoundedness B N C) {C' : ℝ} (hC : C ≤ C') :
    HasWeakBoundedness B N C' :=
  ⟨h.1.trans hC, fun x₀ R φ ψ hφ hψ ↦
    (h.2 x₀ R φ ψ hφ hψ).trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hφ.radius_pos.le _))⟩

/-- Increasing the order preserves the weak boundedness property. -/
theorem mono_order (h : HasWeakBoundedness B N C) (hN : N ≤ N') :
    HasWeakBoundedness B N' C :=
  ⟨h.1, fun x₀ R φ ψ hφ hψ ↦ h.2 x₀ R φ ψ (hφ.mono_order hN) (hψ.mono_order hN)⟩

/-- Transposing a bilinear form preserves the weak boundedness property. -/
theorem flip (h : HasWeakBoundedness B N C) : HasWeakBoundedness B.flip N C :=
  ⟨h.1, fun x₀ R φ ψ hφ hψ ↦ h.2 x₀ R ψ φ hψ hφ⟩

/-- The sum of two bilinear forms with the weak boundedness property has the weak boundedness
property. -/
theorem add (h₁ : HasWeakBoundedness B₁ N C₁) (h₂ : HasWeakBoundedness B₂ N C₂) :
    HasWeakBoundedness (B₁ + B₂) N (C₁ + C₂) :=
  ⟨add_nonneg h₁.1 h₂.1, fun x₀ R φ ψ hφ hψ ↦ by
    calc ‖(B₁ + B₂) φ ψ‖
        = ‖B₁ φ ψ + B₂ φ ψ‖ := rfl
      _ ≤ ‖B₁ φ ψ‖ + ‖B₂ φ ψ‖ := norm_add_le _ _
      _ ≤ C₁ * R ^ Module.finrank ℝ V + C₂ * R ^ Module.finrank ℝ V :=
          add_le_add (h₁.2 x₀ R φ ψ hφ hψ) (h₂.2 x₀ R φ ψ hφ hψ)
      _ = (C₁ + C₂) * R ^ Module.finrank ℝ V := by ring⟩

/-- Scaling a bilinear form multiplies its weak boundedness constant by `‖c‖`. -/
theorem smul (h : HasWeakBoundedness B N C) (c : ℂ) :
    HasWeakBoundedness (c • B) N (‖c‖ * C) :=
  ⟨mul_nonneg (norm_nonneg c) h.1, fun x₀ R φ ψ hφ hψ ↦ by
    calc ‖(c • B) φ ψ‖
        = ‖c‖ * ‖B φ ψ‖ := by simp only [LinearMap.smul_apply, smul_eq_mul, norm_mul]
      _ ≤ ‖c‖ * (C * R ^ Module.finrank ℝ V) :=
          mul_le_mul_of_nonneg_left (h.2 x₀ R φ ψ hφ hψ) (norm_nonneg c)
      _ = ‖c‖ * C * R ^ Module.finrank ℝ V := by ring⟩

/-- Negating a bilinear form preserves the weak boundedness property. -/
theorem neg (h : HasWeakBoundedness B N C) : HasWeakBoundedness (-B) N C := by
  have h1 := h.smul (-1 : ℂ)
  rw [neg_one_smul ℂ B, norm_neg, norm_one, one_mul] at h1
  exact h1

/-- The difference of two bilinear forms with the weak boundedness property has the weak
boundedness property. -/
theorem sub (h₁ : HasWeakBoundedness B₁ N C₁) (h₂ : HasWeakBoundedness B₂ N C₂) :
    HasWeakBoundedness (B₁ - B₂) N (C₁ + C₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

end HasWeakBoundedness

end NormalizedBump

/-! ### The pairing `⟨T1, g⟩` and `T1 ∈ BMO` -/

section PairingOne

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The pairing `⟨T1, g⟩` of a bilinear form `B` with kernel `K` against a mean-zero
compactly supported Schwartz function `g` supported in `ball x₀ r`, computed using a
compactly supported smooth cutoff `η` equal to `1` on `ball x₀ (2 * r)`:

`pairingOne B K x₀ η g = B η g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x`. -/
@[expose] noncomputable def pairingOne (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ)
    (x₀ : V) (η g : 𝓢(V, ℂ)) : ℂ :=
  B η g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x

/-- Unfolding lemma for `pairingOne`. -/
theorem pairingOne_def (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ)
    (x₀ : V) (η g : 𝓢(V, ℂ)) :
    pairingOne B K x₀ η g = B η g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x :=
  (rfl)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Every Schwartz function is uniformly bounded. -/
private theorem exists_norm_schwartz_le (f : 𝓢(V, ℂ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := f.decay' 0 0
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx := hM x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
  exact hx.trans (le_max_left _ _)

namespace IsStandardKernel

variable {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ}

/-- The tail kernel `dist y x₀ ^ (-(n + δ))` is integrable outside `ball x₀ (2 * r)` for
`r > 0` and `δ > 0`. -/
theorem integrable_indicator_dist_rpow_neg {x₀ : V} {r : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    Integrable ((ball x₀ (2 * r))ᶜ.indicator
      fun y : V ↦ dist y x₀ ^ (-(Module.finrank ℝ V + δ))) volume := by
  have hm : AEStronglyMeasurable ((ball x₀ (2 * r))ᶜ.indicator
      fun y : V ↦ dist y x₀ ^ (-(Module.finrank ℝ V + δ))) volume := by
    have hcont : ContinuousOn (fun y : V ↦ dist y x₀ ^ (-(Module.finrank ℝ V + δ)))
        (ball x₀ (2 * r))ᶜ := by
      refine (continuous_id.dist continuous_const).continuousOn.rpow_const fun y hy ↦ Or.inl ?_
      have hge : 2 * r ≤ dist y x₀ := not_lt.1 (by simpa [mem_ball] using hy)
      exact (by linarith : 0 < dist y x₀).ne'
    exact (aestronglyMeasurable_indicator_iff measurableSet_ball.compl).2
      (hcont.aestronglyMeasurable measurableSet_ball.compl)
  refine ⟨hm, ?_⟩
  have heq : ∀ y, ‖(ball x₀ (2 * r))ᶜ.indicator
      (fun y : V ↦ dist y x₀ ^ (-(Module.finrank ℝ V + δ))) y‖ₑ =
      (ball x₀ (2 * r))ᶜ.indicator
        (fun y : V ↦ ENNReal.ofReal (dist y x₀ ^ (-(Module.finrank ℝ V + δ)))) y := fun y ↦ by
    by_cases hy : y ∈ (ball x₀ (2 * r))ᶜ
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← ofReal_norm,
        Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, eNorm_zero]
  -- Unfold `HasFiniteIntegral` to rewrite the integrand via `heq`.
  change ∫⁻ y, ‖(ball x₀ (2 * r))ᶜ.indicator
    (fun y : V ↦ dist y x₀ ^ (-(Module.finrank ℝ V + δ))) y‖ₑ ∂volume < ⊤
  simp_rw [heq]
  rw [lintegral_indicator measurableSet_ball.compl]
  by_cases hnt : Nontrivial V
  · have hae : (ball x₀ (2 * r))ᶜ =ᵐ[volume] {y : V | 2 * r < dist y x₀} := by
      have hdiff : ((ball x₀ (2 * r))ᶜ \ {y : V | 2 * r < dist y x₀}) ⊆ sphere x₀ (2 * r) := by
        intro y ⟨h1, h2⟩
        simp only [mem_compl_iff, mem_ball, not_lt, mem_ofPred_eq] at h1 h2
        exact mem_sphere.2 (le_antisymm h2 h1)
      have hsub : {y : V | 2 * r < dist y x₀} ⊆ (ball x₀ (2 * r))ᶜ := fun y hy ↦ by
        simp only [mem_compl_iff, mem_ball, not_lt]
        exact le_of_lt hy
      exact ae_eq_set.2 ⟨measure_mono_null hdiff (Measure.addHaar_sphere volume x₀ (2 * r)),
        measure_mono_null (Set.sdiff_eq_empty.2 hsub).subset (by simp)⟩
    rw [setLIntegral_congr hae]
    have h2r : (0 : ℝ) < 2 * r := by positivity
    have hbound := TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (y := x₀) (μ := volume)
      (A := volume (ball (0 : V) 1))
      (fun r' hr' ↦ by
        rw [Measure.addHaar_ball_of_pos volume x₀ (h2r.trans hr'), mul_comm, Real.rpow_natCast])
      (by linarith : (Module.finrank ℝ V : ℝ) < (Module.finrank ℝ V : ℝ) + δ) h2r
    refine hbound.trans_lt ?_
    exact ENNReal.mul_lt_top (by simp [measure_ball_lt_top]) ENNReal.ofReal_lt_top
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hempty : (ball x₀ (2 * r))ᶜ = ∅ := by
      ext y
      simp [Subsingleton.elim y x₀, hr]
    simp [hempty]

/-- For a standard kernel `K` and a bounded measurable function `w : V → ℂ` vanishing on
`ball x₀ (2 * r)`, the kernel difference `y ↦ (K x y - K x₀ y) * w y` is integrable for every
`x ∈ ball x₀ r`. -/
theorem integrable_sub_mul_of_eqOn_zero (hK : IsStandardKernel K C δ) {x₀ x : V} {r : ℝ}
    (hx : x ∈ ball x₀ r) {w : V → ℂ} (hwm : AEStronglyMeasurable w volume) {M : ℝ}
    (hwM : ∀ y, ‖w y‖ ≤ M) (hw0 : ∀ y ∈ ball x₀ (2 * r), w y = 0) :
    Integrable (fun y ↦ (K x y - K x₀ y) * w y) volume := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.1 hx)
  have hM : 0 ≤ M := (norm_nonneg (w x₀)).trans (hwM x₀)
  have hcont : ContinuousOn (fun y ↦ K x y - K x₀ y) (ball x₀ (2 * r))ᶜ := by
    refine ContinuousOn.sub ?_ ?_
    · refine hK.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_id) ?_
      intro y hy hxy; dsimp only [id_eq] at hxy
      exact hy (mem_ball.2 (hxy ▸ (mem_ball.1 hx).trans (by linarith)))
    · refine hK.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_id) ?_
      intro y hy hxy; dsimp only [id_eq] at hxy
      exact hy (mem_ball.2 (by rw [← hxy, dist_self]; linarith))
  have hm : AEStronglyMeasurable (fun y ↦ (K x y - K x₀ y) * w y) volume := by
    have hme : AEStronglyMeasurable ((ball x₀ (2 * r))ᶜ.indicator (fun y ↦ K x y - K x₀ y))
        volume := (aestronglyMeasurable_indicator_iff measurableSet_ball.compl).2
      (hcont.aestronglyMeasurable measurableSet_ball.compl)
    refine (hme.mul hwm).congr (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ (2 * r) <;> simp [hy, hw0]
  have hmaj : Integrable (fun y ↦ (M * (C * r ^ δ)) *
      (ball x₀ (2 * r))ᶜ.indicator
        (fun y : V ↦ dist y x₀ ^ (-(Module.finrank ℝ V + δ))) y) volume :=
    (integrable_indicator_dist_rpow_neg hr hK.exponent_pos).const_mul _
  refine hmaj.mono' hm (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ ball x₀ (2 * r)
  · simp [hy, hw0 y hy]
  · rw [Set.indicator_of_mem hy]
    have hdist : 2 * dist x x₀ < dist y x₀ := by
      have h1 : dist x x₀ < r := mem_ball.1 hx
      have h2 : 2 * r ≤ dist y x₀ := not_lt.1 (by simpa [mem_ball] using hy)
      linarith
    have hdy : 0 < dist y x₀ := lt_of_le_of_lt (by positivity) hdist
    calc ‖(K x y - K x₀ y) * w y‖
        = ‖K x y - K x₀ y‖ * ‖w y‖ := norm_mul _ _
      _ ≤ (C * dist x x₀ ^ δ / dist y x₀ ^ (Module.finrank ℝ V + δ)) * M := by
          have hdist' : 2 * dist x₀ x < dist y x₀ := by rw [dist_comm x₀ x]; exact hdist
          have hle := hK.norm_sub_left_le hdist'
          rw [dist_comm x₀ x, norm_sub_rev] at hle
          exact mul_le_mul hle (hwM y) (norm_nonneg _) (by positivity)
      _ ≤ (C * r ^ δ / dist y x₀ ^ (Module.finrank ℝ V + δ)) * M := by
          have h1 : dist x x₀ ^ δ ≤ r ^ δ :=
            Real.rpow_le_rpow dist_nonneg (mem_ball.1 hx).le hK.exponent_pos.le
          gcongr
      _ = M * (C * r ^ δ) * dist y x₀ ^ (-(Module.finrank ℝ V + δ)) := by
          rw [Real.rpow_neg hdy.le, div_eq_mul_inv]; ring

/-- Measurability of the off-diagonal kernel difference product on `V × V`. -/
private theorem aestronglyMeasurable_uncurry_sub_mul (hK : IsStandardKernel K C δ)
    {x₀ : V} {r : ℝ} (hr : 0 < r) {w : V → ℂ} (hwm : AEStronglyMeasurable w volume)
    (hw0 : ∀ y ∈ ball x₀ (2 * r), w y = 0) {g : 𝓢(V, ℂ)} (hgs : tsupport g ⊆ ball x₀ r) :
    AEStronglyMeasurable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * w p.2 * g p.1)
      (volume.prod volume) := by
  have hcont : ContinuousOn (fun p : V × V ↦ K p.1 p.2 - K x₀ p.2)
      (ball x₀ r ×ˢ (ball x₀ (2 * r))ᶜ) := by
    refine ContinuousOn.sub ?_ ?_
    · refine hK.continuousOn_uncurry.mono ?_
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
      exact hy (mem_ball.2 (hxy ▸ (mem_ball.1 hx).trans (by linarith)))
    · refine hK.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_snd) ?_
      rintro ⟨x, y⟩ ⟨_, hy⟩ hxy
      exact hy (mem_ball.2 (by rw [← hxy, dist_self]; linarith))
  have hm_ker : AEStronglyMeasurable
      ((ball x₀ r ×ˢ (ball x₀ (2 * r))ᶜ).indicator fun p : V × V ↦ K p.1 p.2 - K x₀ p.2)
      (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff (measurableSet_ball.prod measurableSet_ball.compl)).2
      (hcont.aestronglyMeasurable (measurableSet_ball.prod measurableSet_ball.compl))
  refine ((hm_ker.mul hwm.comp_snd).mul
      (g.continuous.comp continuous_fst).aestronglyMeasurable).congr
    (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  by_cases hx : x ∈ ball x₀ r
  · by_cases hy : y ∈ ball x₀ (2 * r)
    · simp [hx, hy, hw0 y hy]
    · simp [hx, hy]
  · have hgx : g x = 0 := by
      by_contra hne
      exact hx (hgs (subset_tsupport _ hne))
    simp [hx, hgx]

/-- For a standard kernel `K`, a bounded measurable function `w` vanishing on
`ball x₀ (2 * r)`, and a Schwartz function `g` supported in `ball x₀ r`, the product
`(x, y) ↦ (K x y - K x₀ y) * w y * g x` is integrable on `V × V`. -/
theorem integrable_uncurry_sub_mul (hK : IsStandardKernel K C δ) {x₀ : V} {r : ℝ} (hr : 0 < r)
    {w : V → ℂ} (hwm : AEStronglyMeasurable w volume) {M : ℝ} (hwM : ∀ y, ‖w y‖ ≤ M)
    (hw0 : ∀ y ∈ ball x₀ (2 * r), w y = 0) {g : 𝓢(V, ℂ)} (hgs : tsupport g ⊆ ball x₀ r) :
    Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * w p.2 * g p.1)
      (volume.prod volume) := by
  have hM : 0 ≤ M := (norm_nonneg (w x₀)).trans (hwM x₀)
  have hm := hK.aestronglyMeasurable_uncurry_sub_mul hr hwm hw0 hgs
  have hmaj : Integrable (fun p : V × V ↦
      ((M * (C * r ^ δ)) * ‖g p.1‖) *
        (ball x₀ (2 * r))ᶜ.indicator
          (fun y : V ↦ dist y x₀ ^ (-(Module.finrank ℝ V + δ))) p.2)
      (volume.prod volume) :=
    (g.integrable.norm.const_mul (M * (C * r ^ δ))).mul_prod
      (integrable_indicator_dist_rpow_neg hr hK.exponent_pos)
  refine hmaj.mono' hm (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  by_cases hx : x ∈ ball x₀ r
  · by_cases hy : y ∈ ball x₀ (2 * r)
    · simp [hy, hw0 y hy]
    · rw [Set.indicator_of_mem hy]
      have hdist : 2 * dist x x₀ < dist y x₀ := by
        have h1 : dist x x₀ < r := mem_ball.1 hx
        have h2 : 2 * r ≤ dist y x₀ := not_lt.1 (by simpa [mem_ball] using hy)
        linarith
      have hdy : 0 < dist y x₀ := lt_of_le_of_lt (by positivity) hdist
      calc ‖(K x y - K x₀ y) * w y * g x‖
          = ‖K x y - K x₀ y‖ * ‖w y‖ * ‖g x‖ := by rw [norm_mul, norm_mul]
        _ ≤ (C * dist x x₀ ^ δ / dist y x₀ ^ (Module.finrank ℝ V + δ)) * M * ‖g x‖ := by
            have hdist' : 2 * dist x₀ x < dist y x₀ := by rw [dist_comm x₀ x]; exact hdist
            have hle := hK.norm_sub_left_le hdist'
            rw [dist_comm x₀ x, norm_sub_rev] at hle
            gcongr; exact hwM y
        _ ≤ (C * r ^ δ / dist y x₀ ^ (Module.finrank ℝ V + δ)) * M * ‖g x‖ := by
            have h1 : dist x x₀ ^ δ ≤ r ^ δ :=
              Real.rpow_le_rpow dist_nonneg (mem_ball.1 hx).le hK.exponent_pos.le
            gcongr
        _ = M * (C * r ^ δ) * ‖g x‖ * dist y x₀ ^ (-(Module.finrank ℝ V + δ)) := by
            rw [Real.rpow_neg hdy.le, div_eq_mul_inv]; ring
  · have hgx : g x = 0 := by
      by_contra hne
      exact hx (hgs (subset_tsupport _ hne))
    simp [hgx]

/-- Integrability of `y ↦ K x₀ y * h y` for a compactly supported Schwartz function `h`
vanishing on `ball x₀ (2 * r)`. -/
private theorem integrable_kernel_center_mul (hK : IsStandardKernel K C δ) {x₀ : V} {r : ℝ}
    (hr : 0 < r) {h : 𝓢(V, ℂ)} (hhc : HasCompactSupport h)
    (hh0 : ∀ y ∈ ball x₀ (2 * r), h y = 0) :
    Integrable (fun y ↦ K x₀ y * h y) volume := by
  have hsupp : Function.support (fun y ↦ K x₀ y * h y) ⊆ tsupport h := fun y hy ↦
    subset_tsupport _ fun h0 ↦ hy (by simp [h0])
  have hcont : ContinuousOn (fun y ↦ K x₀ y * h y) (tsupport h) := by
    refine ContinuousOn.mul ?_ h.continuous.continuousOn
    refine hK.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_id) ?_
    intro y hy hxy; dsimp only at hxy
    exact (notMem_tsupport_iff_eventuallyEq.2
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by linarith))) hh0))
      (hxy ▸ hy)
  exact integrable_of_continuousOn_compact_of_support_subset hhc hcont hsupp

/-- Product integrability of the tail integrand `(x, y) ↦ (K x y - K x₀ y) * (1 - η y) * g x`. -/
theorem integrable_uncurry_sub_mul_one_sub (hK : IsStandardKernel K C δ) {x₀ : V} {r : ℝ}
    (hr : 0 < r) {η g : 𝓢(V, ℂ)} (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hgs : tsupport g ⊆ ball x₀ r) :
    Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * g p.1)
      (volume.prod volume) := by
  obtain ⟨M, _, hM⟩ := exists_norm_schwartz_le η
  refine hK.integrable_uncurry_sub_mul hr
    (continuous_const.sub η.continuous).aestronglyMeasurable (M := 1 + M) (fun y ↦ ?_)
    (fun y hy ↦ by simp [hη y hy]) hgs
  calc ‖1 - η y‖ ≤ ‖(1 : ℂ)‖ + ‖η y‖ := norm_sub_le _ _
    _ ≤ 1 + M := by simpa using hM y

/-- **Independence of the cutoff `η` in `pairingOne`.** If `B` has standard kernel `K`,
`g ∈ 𝓢(V, ℂ)` has compact support in `ball x₀ r` and mean zero `∫ g = 0`, and `η₁, η₂`
are compactly supported Schwartz functions equal to `1` on `ball x₀ (2 * r)`, then
`pairingOne B K x₀ η₁ g = pairingOne B K x₀ η₂ g`. -/
private theorem pairingOne_inner_cancel {x₀ x : V} {η₁ η₂ g : 𝓢(V, ℂ)}
    (hxK : Integrable (fun y ↦ K x y * (η₁ y - η₂ y) * g x) volume)
    (hK0int : Integrable (fun y ↦ K x₀ y * (η₁ y - η₂ y)) volume)
    (hx₁ : Integrable (fun y ↦ (K x y - K x₀ y) * (1 - η₁ y) * g x) volume)
    (hx₂ : Integrable (fun y ↦ (K x y - K x₀ y) * (1 - η₂ y) * g x) volume) :
    ((∫ y, K x y * (η₁ y - η₂ y) * g x) - (∫ y, K x₀ y * (η₁ y - η₂ y)) * g x) +
      ((∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x -
        (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x) = 0 := by
  simp_rw [← integral_mul_const]
  have hK0x := hK0int.mul_const (g x)
  rw [← integral_sub hxK hK0x, ← integral_sub hx₁ hx₂,
    ← integral_add (f := fun y ↦ K x y * (η₁ y - η₂ y) * g x - K x₀ y * (η₁ y - η₂ y) * g x)
      (g := fun y ↦ (K x y - K x₀ y) * (1 - η₁ y) * g x - (K x y - K x₀ y) * (1 - η₂ y) * g x)
      (hxK.sub hK0x) (hx₁.sub hx₂)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.zero_apply]; ring

/-- Cutoff independence of `pairingOne`: if `g` is compactly supported in `ball x₀ r` with
`∫ g = 0`, `B` has off-diagonal standard kernel `K`, and `η₁, η₂ : 𝓢(V, ℂ)`
are compactly supported Schwartz functions equal to `1` on `ball x₀ (2 * r)`, then
`pairingOne B K x₀ η₁ g = pairingOne B K x₀ η₂ g`. -/
theorem pairingOne_eq_of_eqOn (hK : IsStandardKernel K C δ)
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} (hB : HasOffDiagKernel B K)
    {x₀ : V} {r : ℝ} {η₁ η₂ g : 𝓢(V, ℂ)}
    (hη₁c : HasCompactSupport η₁) (hη₂c : HasCompactSupport η₂)
    (hη₁ : ∀ y ∈ ball x₀ (2 * r), η₁ y = 1) (hη₂ : ∀ y ∈ ball x₀ (2 * r), η₂ y = 1)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    pairingOne B K x₀ η₁ g = pairingOne B K x₀ η₂ g := by
  rcases le_or_gt r 0 with hr | hr
  · have hgzero : g = 0 := by
      ext x; by_contra hne
      linarith [mem_ball.1 (hgs (subset_tsupport _ hne)), dist_nonneg (x := x) (y := x₀)]
    simp [pairingOne, hgzero]
  have hdiff_c : HasCompactSupport (η₁ - η₂ : 𝓢(V, ℂ)) := hη₁c.sub hη₂c
  have hdiff0 : ∀ y ∈ ball x₀ (2 * r), (η₁ - η₂ : 𝓢(V, ℂ)) y = 0 :=
    fun y hy ↦ by simp [hη₁ y hy, hη₂ y hy]
  have hdisj : Disjoint (tsupport (η₁ - η₂ : 𝓢(V, ℂ))) (tsupport g) :=
    disjoint_left.2 fun y hy1 hy2 ↦ (notMem_tsupport_iff_eventuallyEq.2
      (Filter.mem_of_superset (isOpen_ball.mem_nhds
        (mem_ball.2 ((mem_ball.1 (hgs hy2)).trans (by linarith)))) hdiff0)) hy1
  have hBdiff : B η₁ g - B η₂ g = ∫ x, ∫ y, K x y * (η₁ y - η₂ y) * g x := by
    simpa only [map_sub, LinearMap.sub_apply, sub_apply] using hB (η₁ - η₂) g hdiff_c hgc hdisj
  -- Combine `B η₁ g - B η₂ g` with the two tail integrals; `∫ g = 0` cancels `K x₀ y`.
  have hK0int := hK.integrable_kernel_center_mul hr hdiff_c hdiff0
  have hint₁ := hK.integrable_uncurry_sub_mul_one_sub hr hη₁ hgs
  have hint₂ := hK.integrable_uncurry_sub_mul_one_sub hr hη₂ hgs
  have hintK := HasOffDiagKernel.integrable_uncurry_of_isStandardKernel hK hdiff_c hgc hdisj
  have htail₁ : Integrable (fun x ↦ (∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x) volume := by
    simpa only [← integral_mul_const] using hint₁.integral_prod_left
  have htail₂ : Integrable (fun x ↦ (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x) volume := by
    simpa only [← integral_mul_const] using hint₂.integral_prod_left
  suffices hsub : pairingOne B K x₀ η₁ g - pairingOne B K x₀ η₂ g = 0 from sub_eq_zero.1 hsub
  simp only [pairingOne]
  have hintK' : Integrable (fun x ↦ ∫ y, K x y * (η₁ y - η₂ y) * g x) volume :=
    hintK.integral_prod_left
  have hK0_eq : B η₁ g - B η₂ g = (∫ x, ∫ y, K x y * (η₁ y - η₂ y) * g x) -
      (∫ x, (∫ y, K x₀ y * (η₁ y - η₂ y)) * g x) := by
    rw [hBdiff, integral_const_mul, hg0, mul_zero, sub_zero]
  rw [show (B η₁ g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x) -
      (B η₂ g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x) =
      (B η₁ g - B η₂ g) + ((∫ x, (∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x) -
        (∫ x, (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x)) by ring,
    hK0_eq, ← integral_sub hintK' (g.integrable.const_mul _), ← integral_sub htail₁ htail₂,
    ← integral_add
      (f := fun x ↦ (∫ y, K x y * (η₁ y - η₂ y) * g x) - (∫ y, K x₀ y * (η₁ y - η₂ y)) * g x)
      (g := fun x ↦ (∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x -
        (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x)
      (hintK'.sub (g.integrable.const_mul _)) (htail₁.sub htail₂)]
  exact integral_eq_zero_of_ae
    ((hintK.prod_right_ae.and (hint₁.prod_right_ae.and hint₂.prod_right_ae)).mono
      fun _ ⟨hxK, hx₁, hx₂⟩ ↦ pairingOne_inner_cancel hxK hK0int hx₁ hx₂)

end IsStandardKernel

/-- A bilinear form `B` with kernel `K` satisfies **`T1 ∈ BMO`** represented by `b : V → ℂ`
if `b` has bounded mean oscillation (`TauCeti.MemBMO b volume`) and for every mean-zero
compactly supported Schwartz function `g` supported in `ball x₀ r` and every compactly
supported smooth cutoff `η` equal to `1` on `ball x₀ (2 * r)`,
`pairingOne B K x₀ η g = ∫ x, b x * g x`. -/
@[expose] def HasOneInBMO (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) (b : V → ℂ) : Prop :=
  MemBMO b volume ∧ ∀ (x₀ : V) (r : ℝ) (η g : 𝓢(V, ℂ)),
    HasCompactSupport η → (∀ y ∈ ball x₀ (2 * r), η y = 1) →
    HasCompactSupport g → tsupport g ⊆ ball x₀ r → ∫ x, g x = 0 →
    pairingOne B K x₀ η g = ∫ x, b x * g x

/-- Unfolding lemma for `HasOneInBMO`. -/
theorem hasOneInBMO_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {b : V → ℂ} :
    HasOneInBMO B K b ↔ MemBMO b volume ∧ ∀ (x₀ : V) (r : ℝ) (η g : 𝓢(V, ℂ)),
      HasCompactSupport η → (∀ y ∈ ball x₀ (2 * r), η y = 1) →
      HasCompactSupport g → tsupport g ⊆ ball x₀ r → ∫ x, g x = 0 →
      pairingOne B K x₀ η g = ∫ x, b x * g x :=
  Iff.rfl

/-- A bilinear form `B` with kernel `K` satisfies **`T1 = 0`** if `pairingOne B K x₀ η g = 0`
for every mean-zero compactly supported Schwartz function `g` and admissible cutoff `η`. -/
@[expose] def HasOneEqZero (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) : Prop :=
  HasOneInBMO B K 0

/-- Characterization of `HasOneEqZero` directly in terms of vanishing of `pairingOne`. -/
theorem hasOneEqZero_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} :
    HasOneEqZero B K ↔ ∀ (x₀ : V) (r : ℝ) (η g : 𝓢(V, ℂ)),
      HasCompactSupport η → (∀ y ∈ ball x₀ (2 * r), η y = 1) →
      HasCompactSupport g → tsupport g ⊆ ball x₀ r → ∫ x, g x = 0 →
      pairingOne B K x₀ η g = 0 := by
  simp [HasOneEqZero, HasOneInBMO, memBMO_zero]

/-- A locally integrable function multiplied by a compactly supported Schwartz function is
integrable. -/
theorem integrable_mul_schwartz_of_locallyIntegrable {b : V → ℂ}
    (hb : LocallyIntegrable b volume) {g : 𝓢(V, ℂ)} (hgc : HasCompactSupport g) :
    Integrable (fun x ↦ b x * g x) volume := by
  have hloc : IntegrableOn b (tsupport g) volume := hb.integrableOn_isCompact hgc
  obtain ⟨M, _, hbdd⟩ := exists_norm_schwartz_le g
  have hm : AEStronglyMeasurable (fun x ↦ b x * g x) volume :=
    hb.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable
  have hmaj : Integrable ((tsupport g).indicator fun x ↦ M * ‖b x‖) volume := by
    rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet]
    exact hloc.norm.const_mul M
  refine hmaj.mono' hm (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport g
  · rw [Set.indicator_of_mem hx, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)
  · have hgx : g x = 0 := (notMem_tsupport_iff_eventuallyEq.1 hx).self_of_nhds
    simp [hx, hgx]

namespace HasOneInBMO

variable {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {b b' : V → ℂ}

/-- Adding a constant to `b` does not change `HasOneInBMO`, since `g` has mean zero. -/
theorem add_const (h : HasOneInBMO B K b) (c : ℂ) :
    HasOneInBMO B K (fun x ↦ b x + c) := by
  refine ⟨h.1.add (memLp_top_const c).memBMO, fun x₀ r η g hηc hη hgc hgs hg0 ↦ ?_⟩
  rw [h.2 x₀ r η g hηc hη hgc hgs hg0]
  have hbg := integrable_mul_schwartz_of_locallyIntegrable h.1.locallyIntegrable hgc
  have hcg : Integrable (fun x ↦ c * g x) volume := g.integrable.const_mul c
  simp_rw [add_mul]
  rw [integral_add hbg hcg, integral_const_mul, hg0, mul_zero, add_zero]

/-- Replacing `b` by an a.e. equal function preserves `HasOneInBMO`. -/
theorem congr_ae (h : HasOneInBMO B K b) (hbb' : b =ᵐ[volume] b') :
    HasOneInBMO B K b' :=
  ⟨h.1.congr_ae hbb', fun x₀ r η g hηc hη hgc hgs hg0 ↦ by
    rw [h.2 x₀ r η g hηc hη hgc hgs hg0]
    exact integral_congr_ae (hbb'.mono fun x hx ↦ by dsimp only; rw [hx])⟩

/-- The zero bilinear form with the zero kernel satisfies `T1 = 0`. -/
theorem zero : HasOneEqZero (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) 0 :=
  hasOneEqZero_iff.2 fun _ _ _ _ _ _ _ _ _ ↦ by simp [pairingOne]

end HasOneInBMO

end PairingOne

end TauCeti
