/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Doubling
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Standard kernels on spaces of homogeneous type

The volume in the denominator of a standard kernel is the mass of the open ball centred
at the first variable with radius the distance between the variables. This need not be
symmetric. Transposition costs at most the doubling constant in the size bound, and
preserves the two-variable smoothness bound.

`IsMeasureStandardKernel.setLIntegral_enorm_sub_le` and its left-variable counterpart give
Hörmander's condition, used to estimate the image of a mean-zero function away from its
support in the Calderón–Zygmund decomposition and in the atomic Hardy space. They include
the sphere of radius twice the displacement, which can have positive measure.

The formulation follows `TauCeti.IsStandardKernel` for power-law volumes. The ball-volume
estimates are those of the Calderón–Zygmund theory of Coifman and Weiss,
*Analyse harmonique non-commutative sur certains espaces homogènes* (1971), Chapter III.
-/

public section

open MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A standard kernel with volume factor `μ(B(x, dist x y))`, constant `C` and Hölder
exponent `δ > 0`. Only off-diagonal values enter the estimates. -/
structure IsMeasureStandardKernel {X G : Type*} [MetricSpace X] [MeasurableSpace X]
    [SeminormedAddGroup G] (K : X → X → G) (μ : Measure X) (C : ℝ≥0) (δ : ℝ) : Prop where
  /-- The smoothness exponent is positive. -/
  exponent_pos : 0 < δ
  /-- Size away from the diagonal. -/
  norm_le : ∀ x y, x ≠ y → ‖K x y‖ ≤ C / μ.real (ball x (dist x y))
  /-- Hölder control in both variables, including the endpoint of the distance range. -/
  norm_sub_add_norm_sub_le : ∀ x y y', x ≠ y → 2 * dist y y' ≤ dist x y →
    ‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤
      C * (dist y y' / dist x y) ^ δ / μ.real (ball x (dist x y))

variable {X G : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {C D : ℝ≥0} {δ : ℝ} {K : X → X → G}

section
variable [SeminormedAddGroup G]

/-- The smoothness estimate in one variable suffices for Hörmander's integral bound at
the given pair of points. No size estimate or measurability of the kernel is needed. -/
theorem IsDoubling.setLIntegral_enorm_sub_le_of_norm_sub_le_div_measureReal
    (hD : IsDoubling μ D) {y y' : X} (hδ : 0 < δ)
    (hK : ∀ x, x ≠ y' → 2 * dist y y' ≤ dist x y' →
      ‖K x y - K x y'‖ ≤ C * (dist y y' / dist x y') ^ δ / μ.real (ball x (dist x y'))) :
    ∫⁻ x in {x | 2 * dist y y' ≤ dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 2 * C * ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
  by_cases hy : y = y'
  · simp [hy]
  refine hD.setLIntegral_compl_ball_le_of_mul_measure_ball_le (dist_pos.2 hy) hδ fun x hx ↦ ?_
  have hxy := dist_pos.1 ((mul_pos two_pos (dist_pos.2 hy)).trans_le hx)
  have h := hK x hxy hx
  rcases measureReal_nonneg (μ := μ) (s := ball x (dist x y')) |>.eq_or_lt with ht | ht
  · rw [← ht, div_zero] at h
    simp [← ofReal_norm, ENNReal.ofReal_of_nonpos h]
  rw [← ofReal_norm, ← ofReal_measureReal (ENNReal.toReal_pos_iff.mp ht).2.ne,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht).1 h)

namespace IsMeasureStandardKernel

/-- The zero kernel is a standard kernel for any measure and any positive exponent. -/
theorem zero (μ : Measure X) (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    IsMeasureStandardKernel (0 : X → X → G) μ C δ where
  exponent_pos := hδ
  norm_le _ _ _ := by simp only [Pi.zero_apply, norm_zero]; positivity
  norm_sub_add_norm_sub_le _ _ _ _ _ := by
    simp only [Pi.zero_apply, sub_self, norm_zero, add_zero]; positivity

/-- A standard kernel remains standard if the constant is increased. -/
theorem mono (h : IsMeasureStandardKernel K μ C δ) {C' : ℝ≥0} (hC : C ≤ C') :
    IsMeasureStandardKernel K μ C' δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := (h.norm_le x y hxy).trans (by gcongr)
  norm_sub_add_norm_sub_le x y y' hxy hy :=
    (h.norm_sub_add_norm_sub_le x y y' hxy hy).trans (by gcongr)

/-- The Hölder exponent can be decreased without changing the constant. -/
theorem mono_exponent (h : IsMeasureStandardKernel K μ C δ) {δ' : ℝ} (hδ' : 0 < δ')
    (hle : δ' ≤ δ) : IsMeasureStandardKernel K μ C δ' where
  exponent_pos := hδ'
  norm_le := h.norm_le
  norm_sub_add_norm_sub_le x y y' hxy hy := by
    refine (h.norm_sub_add_norm_sub_le x y y' hxy hy).trans ?_
    gcongr _ * ?_ / _
    exact Real.rpow_le_rpow_of_exponent_ge' (by positivity)
      ((div_le_one (dist_pos.2 hxy)).2 (by linarith [dist_nonneg (x := y) (y := y')]))
      hδ'.le hle

/-- Each one-variable difference satisfies the smoothness bound based at `y'`. -/
theorem norm_sub_le_and_norm_sub_left_le (h : IsMeasureStandardKernel K μ C δ) {x y y' : X}
    (hy : 2 * dist y y' ≤ dist x y') :
    ‖K x y - K x y'‖ ≤ C * (dist y y' / dist x y') ^ δ / μ.real (ball x (dist x y')) ∧
    ‖K y x - K y' x‖ ≤ C * (dist y y' / dist x y') ^ δ / μ.real (ball x (dist x y')) := by
  by_cases he : y = y'
  · subst y'
    simp only [sub_self, norm_zero, and_self]
    positivity
  have hxy := dist_pos.1 ((mul_pos two_pos (dist_pos.2 he)).trans_le hy)
  rw [dist_comm y y'] at hy ⊢
  rw [norm_sub_rev (K x y), norm_sub_rev (K y x)]
  have hb := h.norm_sub_add_norm_sub_le x y' y hxy hy
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hb,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hb⟩

/-- **Hörmander's condition** in the second variable. -/
theorem setLIntegral_enorm_sub_le (h : IsMeasureStandardKernel K μ C δ)
    (hD : IsDoubling μ D) (y y' : X) :
    ∫⁻ x in {x | 2 * dist y y' ≤ dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 2 * C * ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
  exact hD.setLIntegral_enorm_sub_le_of_norm_sub_le_div_measureReal h.exponent_pos
    fun _ _ hy ↦ (h.norm_sub_le_and_norm_sub_left_le hy).1

/-- **Hörmander's condition** in the first variable, with the same constant. -/
theorem setLIntegral_enorm_sub_left_le (h : IsMeasureStandardKernel K μ C δ)
    (hD : IsDoubling μ D) (x x' : X) :
    ∫⁻ y in {y | 2 * dist x x' ≤ dist y x'}, ‖K x y - K x' y‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 2 * C * ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
  exact hD.setLIntegral_enorm_sub_le_of_norm_sub_le_div_measureReal
    (K := fun y x ↦ K x y) h.exponent_pos fun _ _ hx ↦ (h.norm_sub_le_and_norm_sub_left_le hx).2

/-- The transposed kernel is standard with constant `D C`. Only the size bound needs
the extra factor, to move the centre of the ball. -/
theorem swap (h : IsMeasureStandardKernel K μ C δ)
    (hD : IsDoubling μ D) : IsMeasureStandardKernel (fun x y ↦ K y x) μ (D * C) δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by
    refine (h.norm_le y x hxy.symm).trans ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    by_cases ht : μ (ball y (dist y x)) = ∞
    · rw [measureReal_def, ht, ENNReal.toReal_top, div_zero]
      positivity
    have := hD.isLocallyFiniteMeasure_of_measure_ball_ne_top (dist_pos.2 hxy.symm) ht
    have := hD.isOpenPosMeasure hμ
    have hp (a b : X) (hab : a ≠ b) : 0 < μ.real (ball a (dist a b)) :=
      ENNReal.toReal_pos (measure_ball_pos μ a (dist_pos.2 hab)).ne' (hD.measure_ball_ne_top a _)
    have hv : μ.real (ball x (dist x y)) ≤ D * μ.real (ball y (dist y x)) := by
      have hs : ball x (dist x y) ⊆ ball y (2 * dist y x) :=
        ball_subset_ball' (by linarith [dist_comm x y])
      have he := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hD.measure_ball_ne_top y _))
        ((measure_mono hs).trans (hD.measure_ball_two_mul_le y _))
      simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using he
    rw [div_le_div_iff₀ (hp y x hxy.symm) (hp x y hxy), NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left hv C.coe_nonneg).trans_eq (by ring)
  norm_sub_add_norm_sub_le x y y' hxy hy := by
    rw [add_comm]
    rcases eq_or_ne μ 0 with rfl | hμ
    · simpa using h.norm_sub_add_norm_sub_le x y y' hxy hy
    by_cases ht : μ (ball x (dist x y)) = ∞
    · simpa [measureReal_def, ht] using h.norm_sub_add_norm_sub_le x y y' hxy hy
    have := hD.isLocallyFiniteMeasure_of_measure_ball_ne_top (dist_pos.2 hxy) ht
    exact (h.mono (le_mul_of_one_le_left' (hD.one_le hμ))).norm_sub_add_norm_sub_le x y y' hxy hy

end IsMeasureStandardKernel
end

namespace IsMeasureStandardKernel

variable {K₁ K₂ : X → X → G} {C₁ C₂ : ℝ≥0}

/-- The sum of two standard kernels with the same exponent is a standard kernel. -/
theorem add [SeminormedAddCommGroup G]
    (h₁ : IsMeasureStandardKernel K₁ μ C₁ δ) (h₂ : IsMeasureStandardKernel K₂ μ C₂ δ) :
    IsMeasureStandardKernel (K₁ + K₂) μ (C₁ + C₂) δ where
  exponent_pos := h₁.exponent_pos
  norm_le x y hxy := by
    rw [Pi.add_apply, Pi.add_apply, NNReal.coe_add, add_div]
    exact norm_add_le_of_le (h₁.norm_le x y hxy) (h₂.norm_le x y hxy)
  norm_sub_add_norm_sub_le x y y' hxy hy := by
    simp only [Pi.add_apply, add_sub_add_comm, NNReal.coe_add, add_mul, add_div]
    linarith [norm_add_le (K₁ x y - K₁ x y') (K₂ x y - K₂ x y'),
      norm_add_le (K₁ y x - K₁ y' x) (K₂ y x - K₂ y' x), h₁.norm_sub_add_norm_sub_le x y y' hxy hy,
      h₂.norm_sub_add_norm_sub_le x y y' hxy hy]

/-- Negating a standard kernel preserves its constant and exponent. -/
theorem neg [SeminormedAddCommGroup G] (h : IsMeasureStandardKernel K μ C δ) :
    IsMeasureStandardKernel (-K) μ C δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by simpa only [Pi.neg_apply, norm_neg] using h.norm_le x y hxy
  norm_sub_add_norm_sub_le x y y' hxy hy := by
    simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using
      h.norm_sub_add_norm_sub_le x y y' hxy hy

/-- The difference of two standard kernels with the same exponent is a standard kernel. -/
theorem sub [SeminormedAddCommGroup G]
    (h₁ : IsMeasureStandardKernel K₁ μ C₁ δ) (h₂ : IsMeasureStandardKernel K₂ μ C₂ δ) :
    IsMeasureStandardKernel (K₁ - K₂) μ (C₁ + C₂) δ := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scaling a standard kernel multiplies its constant by `‖c‖₊`. -/
theorem smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup G]
    [DistribSMul 𝕜 G] [IsBoundedSMul 𝕜 G]
    (h : IsMeasureStandardKernel K μ C δ) (c : 𝕜) :
    IsMeasureStandardKernel (c • K) μ (‖c‖₊ * C) δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by
    rw [Pi.smul_apply, Pi.smul_apply, NNReal.coe_mul, coe_nnNorm, mul_div_assoc]
    exact (norm_smul_le c _).trans (mul_le_mul_of_nonneg_left (h.norm_le x y hxy) (norm_nonneg c))
  norm_sub_add_norm_sub_le x y y' hxy hy := by
    simp only [Pi.smul_apply, ← smul_sub, NNReal.coe_mul, coe_nnNorm]
    refine (add_le_add (norm_smul_le c _) (norm_smul_le c _)).trans ?_
    rw [← mul_add, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_sub_add_norm_sub_le x y y' hxy hy) (norm_nonneg c)

variable [SeminormedAddCommGroup G]

/-- The conjugate transpose kernel used for adjoints has constant at most `D C`. -/
theorem star_swap [StarAddMonoid G] [NormedStarGroup G]
    (h : IsMeasureStandardKernel K μ C δ) (hD : IsDoubling μ D) :
    IsMeasureStandardKernel (fun x y ↦ star (K y x)) μ (D * C) δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by simpa only [norm_star] using (h.swap hD).norm_le x y hxy
  norm_sub_add_norm_sub_le x y y' hxy hy := by
    simpa only [← star_sub, norm_star] using (h.swap hD).norm_sub_add_norm_sub_le x y y' hxy hy

/-- If every nonempty open set has positive measure or the measure vanishes, the kernel
is jointly continuous off the diagonal. The volumes themselves
need not vary continuously, even at positive radii. -/
theorem continuousOn_uncurry (h : IsMeasureStandardKernel K μ C δ)
    (hμ : μ ≠ 0 → μ.IsOpenPosMeasure) :
    ContinuousOn (Function.uncurry K) {p : X × X | p.1 ≠ p.2} := by
  rintro ⟨a, b⟩ (hab : a ≠ b)
  refine ContinuousAt.continuousWithinAt ?_
  let r := dist a b / 4
  have hr : 0 < r := by unfold r; exact div_pos (dist_pos.2 hab) (by norm_num)
  -- Compare reciprocals so that even a ball of infinite measure gives a valid bound.
  have hinv {z : X} {s : Set X} (hs : ball z r ⊆ s) :
      (μ.real s)⁻¹ ≤ (μ.real (ball z r))⁻¹ := by
    rcases eq_or_ne μ 0 with rfl | hne
    · simp
    have := hμ hne
    simp only [measureReal_def, ← ENNReal.toReal_inv]
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (measure_ball_pos μ z hr).ne')
      (ENNReal.inv_le_inv.2 (measure_mono hs))
  -- Freeze both volumes at balls of radius r around the original points.
  let g (p : X × X) := C * (dist p.2 b / r) ^ δ / μ.real (ball a r) +
    C * (dist p.1 a / r) ^ δ / μ.real (ball b r)
  have hδ := h.exponent_pos
  have hg : Continuous g := by unfold g; fun_prop (disch := positivity)
  have hg₀ : g (a, b) = 0 := by simp [g, Real.zero_rpow hδ.ne']
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (hg₀ ▸ hg.continuousAt.tendsto)
  filter_upwards [Metric.ball_mem_nhds (a, b) hr] with ⟨x, y⟩ hp
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
  obtain ⟨hx, hy⟩ := hp
  have ha : dist a x < r := by rwa [dist_comm]
  have hr₄ : 4 * r = dist a b := by unfold r; ring
  have hax : 2 * r ≤ dist x b := by linarith [dist_triangle a x b]
  have h₁ := (h.norm_sub_le_and_norm_sub_left_le (x := x) (y := y) (y' := b)
    (by linarith)).1
  have h₂ := (h.norm_sub_le_and_norm_sub_left_le (x := b) (y := x) (y' := a)
    (by rw [dist_comm b]; linarith)).2
  have hva := hinv (ball_subset_ball' (by linarith : r + dist a x ≤ dist x b))
  have hrb : r ≤ dist b a := by rw [dist_comm]; linarith
  have hvb := hinv (z := b) (ball_subset_ball hrb)
  calc
    ‖K x y - K a b‖ ≤ ‖K x y - K x b‖ + ‖K x b - K a b‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ g (x, y) := by
      refine (add_le_add h₁ h₂).trans ?_
      unfold g
      simp only [div_eq_mul_inv]
      gcongr
      linarith

/-- For fixed `x` the kernel is continuous on any set avoiding `x`, for every measure. -/
theorem continuousOn_of_notMem (h : IsMeasureStandardKernel K μ C δ) {x : X} {s : Set X}
    (hx : x ∉ s) : ContinuousOn (K x) s := by
  intro y hy
  have hxy : x ≠ y := fun he ↦ hx (he.symm ▸ hy)
  have hp := dist_pos.2 hxy
  let g (z : X) := C * (dist z y / dist x y) ^ δ / μ.real (ball x (dist x y))
  have hδ := h.exponent_pos
  have hg : Continuous g := by unfold g; fun_prop (disch := positivity)
  have hg₀ : g y = 0 := by simp [g, Real.zero_rpow hδ.ne']
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (hg₀ ▸ hg.continuousAt.tendsto)
  filter_upwards [Metric.ball_mem_nhds y (half_pos hp)] with z hz
  exact (h.norm_sub_le_and_norm_sub_left_le (x := x) (y := z) (y' := y)
    (by linarith [mem_ball.1 hz])).1

end IsMeasureStandardKernel

/-- **Absolute convergence off the support.** For a standard kernel and an `Lᵖ` function,
`1 ≤ p ≤ ∞`, carried by a bounded closed set, the integral defining the operator converges
absolutely at every point outside that set. Open sets must be measurable and balls must
have finite measure, positive at positive radii unless the measure vanishes. -/
theorem IsMeasureStandardKernel.integrable_smul_of_isBounded
    {X G F : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {C : ℝ≥0} {δ : ℝ}
    [SeminormedAddCommGroup G] [NormedAddCommGroup F] [SMulZeroClass G F] [IsBoundedSMul G F]
    {K : X → X → G} (h : IsMeasureStandardKernel K μ C δ) (hμ : μ ≠ 0 → μ.IsOpenPosMeasure)
    (hfin : ∀ x r, μ (ball x r) ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Lp F p μ} {s : Set X} (hs : Bornology.IsBounded s)
    (hc : IsClosed s) (hf : ∀ᵐ y ∂μ, y ∉ s → f y = 0) {x : X} (hx : x ∉ s) :
    Integrable (fun y ↦ K x y • f y) μ := by
  rcases eq_or_ne μ 0 with rfl | hne
  · simp
  have := hμ hne
  have := secondCountableTopology_of_measure_ball_ne_top hfin
  obtain ⟨r, hr, hrx⟩ := Metric.isOpen_iff.1 hc.isOpen_compl x hx
  obtain ⟨R, hR⟩ := hs.subset_ball x
  have hfi := integrableOn_Lp_of_measure_ne_top f hp
    (ne_top_of_le_ne_top (hfin x R) (measure_mono hR))
  have hK := h.continuousOn_of_notMem hx
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := s) ?_
    (hf.mono fun y hy hy' ↦ by rw [hy hy', smul_zero])
  refine (hfi.norm.const_mul (C / μ.real (ball x r) : ℝ)).mono'
    ((hK.aestronglyMeasurable hc.measurableSet).smul (Lp.aestronglyMeasurable f).restrict) ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
  have hdist : r ≤ dist x y := not_lt.1 fun ht ↦ hrx (mem_ball'.2 ht) hy
  refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((h.norm_le x y (dist_pos.1 (hr.trans_le hdist))).trans ?_) (norm_nonneg _))
  exact div_le_div_of_nonneg_left C.coe_nonneg
    (ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' (hfin x r))
    (measureReal_mono (ball_subset_ball hdist) (hfin x _))

end TauCeti
