/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Doubling
public import Mathlib.MeasureTheory.Integral.IntegrableOn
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
  refine hD.setLIntegral_le_of_mul_measure_ball_le (dist_pos.2 hy) hδ fun x hx ↦ ?_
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

/-- **Hörmander's condition** in the second variable. -/
theorem setLIntegral_enorm_sub_le (h : IsMeasureStandardKernel K μ C δ)
    (hD : IsDoubling μ D) (y y' : X) :
    ∫⁻ x in {x | 2 * dist y y' ≤ dist x y'}, ‖K x y - K x y'‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 2 * C * ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
  refine hD.setLIntegral_enorm_sub_le_of_norm_sub_le_div_measureReal h.exponent_pos
    fun x hxy hy ↦ ?_
  rw [dist_comm y y'] at hy ⊢
  rw [norm_sub_rev]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h.norm_sub_add_norm_sub_le x y' y hxy hy)

/-- **Hörmander's condition** in the first variable, with the same constant. -/
theorem setLIntegral_enorm_sub_left_le (h : IsMeasureStandardKernel K μ C δ)
    (hD : IsDoubling μ D) (x x' : X) :
    ∫⁻ y in {y | 2 * dist x x' ≤ dist y x'}, ‖K x y - K x' y‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 2 * C * ENNReal.ofReal (1 / (2 ^ δ - 1)) := by
  refine hD.setLIntegral_enorm_sub_le_of_norm_sub_le_div_measureReal
    (K := fun y x ↦ K x y) h.exponent_pos fun y hyx hx ↦ ?_
  rw [dist_comm x x'] at hx ⊢
  rw [norm_sub_rev]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (h.norm_sub_add_norm_sub_le y x' x hyx hx)

/-- The transposed kernel is standard with constant `D C`. Only the size bound needs
the extra factor, to move the centre of the ball. -/
theorem swap [IsLocallyFiniteMeasure μ] (h : IsMeasureStandardKernel K μ C δ)
    (hD : IsDoubling μ D) : IsMeasureStandardKernel (fun x y ↦ K y x) μ (D * C) δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by
    refine (h.norm_le y x hxy.symm).trans ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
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
    exact (h.mono (le_mul_of_one_le_left' (hD.one_le hμ))).norm_sub_add_norm_sub_le x y y' hxy hy

end IsMeasureStandardKernel
end

namespace IsMeasureStandardKernel

variable [SeminormedAddCommGroup G]

/-- The conjugate transpose kernel used for adjoints has constant at most `D C`. -/
theorem star_swap [StarAddMonoid G] [NormedStarGroup G] [IsLocallyFiniteMeasure μ]
    (h : IsMeasureStandardKernel K μ C δ) (hD : IsDoubling μ D) :
    IsMeasureStandardKernel (fun x y ↦ star (K y x)) μ (D * C) δ where
  exponent_pos := h.exponent_pos
  norm_le x y hxy := by simpa only [norm_star] using (h.swap hD).norm_le x y hxy
  norm_sub_add_norm_sub_le x y y' hxy hy := by
    simpa only [← star_sub, norm_star] using (h.swap hD).norm_sub_add_norm_sub_le x y y' hxy hy

/-- A standard kernel is jointly continuous off the diagonal. The volumes themselves
need not vary continuously, even at positive radii. -/
theorem continuousOn_uncurry [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : IsMeasureStandardKernel K μ C δ) (hD : IsDoubling μ D) :
    ContinuousOn (Function.uncurry K) {p : X × X | p.1 ≠ p.2} := by
  rintro ⟨a, b⟩ (hab : a ≠ b)
  refine ContinuousAt.continuousWithinAt ?_
  let r := dist a b / 4
  have hr : 0 < r := by unfold r; exact div_pos (dist_pos.2 hab) (by norm_num)
  have hv (x : X) : 0 < μ.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' (hD.measure_ball_ne_top x r)
  -- Freeze both volumes at balls of radius r around the original points.
  let g (p : X × X) := C * (dist b p.2 / r) ^ δ / μ.real (ball a r) +
    C * (dist a p.1 / r) ^ δ / μ.real (ball b r)
  have hδ := h.exponent_pos
  have hg : Continuous g := by unfold g; fun_prop (disch := positivity)
  have hg₀ : g (a, b) = 0 := by simp [g, Real.zero_rpow hδ.ne']
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (hg₀ ▸ hg.continuousAt.tendsto)
  filter_upwards [Metric.ball_mem_nhds (a, b) hr] with ⟨x, y⟩ hp
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
  obtain ⟨hx, hy⟩ := hp
  have ha : dist a x < r := by rwa [dist_comm]
  have hb : dist b y < r := by rwa [dist_comm]
  have hr₄ : 4 * r = dist a b := by unfold r; ring
  have hax : 2 * r ≤ dist x b := by
    linarith [dist_triangle a x b]
  have h₁ := h.norm_sub_add_norm_sub_le x b y
    (dist_pos.1 (by linarith)) (by linarith)
  have h₂ := h.norm_sub_add_norm_sub_le b a x hab.symm (by rw [dist_comm b]; linarith)
  have hva := measureReal_mono (ball_subset_ball' (by linarith : r + dist a x ≤ dist x b))
    (hD.measure_ball_ne_top x _)
  have hrb : r ≤ dist b a := by rw [dist_comm]; unfold r; linarith [dist_pos.2 hab]
  have hvb := measureReal_mono (ball_subset_ball hrb) (hD.measure_ball_ne_top b _)
  calc
    ‖K x y - K a b‖ ≤ ‖K x y - K x b‖ + ‖K x b - K a b‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ g (x, y) := by
      rw [norm_sub_rev (K x b) (K a b), norm_sub_rev (K x y)]
      refine add_le_add ((le_add_of_nonneg_right (norm_nonneg _)).trans (h₁.trans ?_))
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (h₂.trans ?_))
      · gcongr <;> first | exact hv _ | linarith
      · gcongr; exact hv _

end IsMeasureStandardKernel

/-- **Absolute convergence off the support.** For a standard kernel and an `Lᵖ` function,
`1 ≤ p ≤ ∞`, carried by a bounded closed set, the integral defining the operator converges
absolutely at every point outside that set. -/
theorem IsMeasureStandardKernel.integrable_smul_of_isBounded
    {X G F : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {D C : ℝ≥0} {δ : ℝ}
    [SeminormedAddCommGroup G] [NormedAddCommGroup F] [SMulZeroClass G F] [IsBoundedSMul G F]
    {K : X → X → G} (h : IsMeasureStandardKernel K μ C δ) (hD : IsDoubling μ D)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Lp F p μ} {s : Set X} (hs : Bornology.IsBounded s)
    (hc : IsClosed s) (hf : ∀ᵐ y ∂μ, y ∉ s → f y = 0) {x : X} (hx : x ∉ s) :
    Integrable (fun y ↦ K x y • f y) μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have := hD.isOpenPosMeasure hμ
  have := secondCountableTopology_of_isDoubling hD
  obtain ⟨r, hr, hrx⟩ := Metric.isOpen_iff.1 hc.isOpen_compl x hx
  obtain ⟨R, hR⟩ := hs.subset_ball x
  have hfi := integrableOn_Lp_of_measure_ne_top f hp
    (ne_top_of_le_ne_top (hD.measure_ball_ne_top x R) (measure_mono hR))
  have hK : ContinuousOn (K x) s :=
    (h.continuousOn_uncurry hD).comp (Continuous.prodMk_right x).continuousOn
      fun y hy (he : x = y) ↦ hx (he.symm ▸ hy)
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := s) ?_
    (hf.mono fun y hy hy' ↦ by rw [hy hy', smul_zero])
  refine (hfi.norm.const_mul (C / μ.real (ball x r) : ℝ)).mono'
    ((hK.aestronglyMeasurable hc.measurableSet).smul (Lp.aestronglyMeasurable f).restrict) ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
  have hdist : r ≤ dist x y := not_lt.1 fun ht ↦ hrx (mem_ball'.2 ht) hy
  refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((h.norm_le x y (dist_pos.1 (hr.trans_le hdist))).trans ?_) (norm_nonneg _))
  exact div_le_div_of_nonneg_left C.coe_nonneg
    (ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' (hD.measure_ball_ne_top x r))
    (measureReal_mono (ball_subset_ball hdist) (hD.measure_ball_ne_top x _))

end TauCeti
