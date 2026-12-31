/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.EssentialSpectrum
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Schrödinger operators with a square barrier and a square well

* For the indicator of the unit ball, in any positive dimension, the potential is nonnegative and
  vanishes at infinity, so the spectrum of `-Δ + V` is `[0, ∞)`.
* For the square well `V = -1_{[-1, 1]}` on the line, the essential spectrum is still `[0, ∞)`, but
  there is an eigenvalue below it. If `k tan k = κ` and `k² + κ² = 1`, then `-κ²` is an isolated
  eigenvalue of finite multiplicity, with the even eigenfunction that is `cos (k x)` on `[-1, 1]`
  and `cos k exp (-κ (|x| - 1))` outside. Such `k` and `κ` exist, with `0.73 < k < 0.74`, and so
  `-0.47 < -κ² < -0.45`, inside `[ess inf V, 0) = [-1, 0)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti.Examples.BoundedPotential

/-- The spectrum of `-Δ + 1_{B₁}` is `[0, ∞)`, where `B₁` is the unit ball. -/
theorem spectrum_schrodingerOperator_indicator_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    (schrodingerOperator ℂ ((ball (0 : E) 1).indicator fun _ ↦ (1 : ℝ))).spectrum =
      Complex.ofReal '' Ici 0 :=
  spectrum_schrodingerOperator_of_ae_nonneg
    ((memLp_top_const 1).indicator measurableSet_ball.nullMeasurableSet)
    (vanishesAtInfinity_of_isBounded isBounded_ball
      (.of_forall fun _ hx ↦ indicator_of_notMem hx _))
    (.of_forall (indicator_nonneg fun _ _ ↦ zero_le_one))

/-! ### The square well -/

/-- The square well: the potential on the line equal to `-1` on `[-1, 1]` and to `0` elsewhere. -/
def squareWell : ℝ → ℝ := (Icc (-1) 1).indicator fun _ ↦ -1

theorem squareWell_of_mem {x : ℝ} (hx : x ∈ Icc (-1) 1) : squareWell x = -1 :=
  indicator_of_mem hx _

theorem squareWell_of_notMem {x : ℝ} (hx : x ∉ Icc (-1) 1) : squareWell x = 0 :=
  indicator_of_notMem hx _

theorem memLp_top_squareWell : MemLp squareWell ∞ volume :=
  (memLp_top_const _).indicator measurableSet_Icc.nullMeasurableSet

theorem vanishesAtInfinity_squareWell : VanishesAtInfinity squareWell volume :=
  vanishesAtInfinity_of_isBounded (isBounded_Icc _ _) (.of_forall fun _ ↦ squareWell_of_notMem)

/-- The essential infimum of the square well is `-1`. -/
theorem essInf_squareWell : essInf squareWell volume = -1 := by
  refine le_antisymm ?_ (le_essInf_of_ae_le _ (.of_forall fun x ↦ ?_)
    memLp_top_squareWell.isBoundedUnder_le.isCoboundedUnder_ge)
  · have h : ∃ᵐ x : ℝ, x ∈ Icc (-1 : ℝ) 1 := frequently_ae_mem_iff.2 (by simp)
    obtain ⟨x, hx, hx'⟩ := (h.and_eventually (ae_essInf_le
      memLp_top_squareWell.isBoundedUnder_ge)).exists
    exact hx'.trans_eq (squareWell_of_mem hx)
  · by_cases hx : x ∈ Icc (-1) 1
    · exact (squareWell_of_mem hx).ge
    · exact (squareWell_of_notMem hx).symm ▸ by norm_num

/-- The essential spectrum of `-d²/dx² - 1_{[-1, 1]}` is `[0, ∞)`. -/
theorem essentialSpectrum_squareWell :
    (schrodingerOperator ℂ squareWell).essentialSpectrum = Complex.ofReal '' Ici 0 :=
  essentialSpectrum_schrodingerOperator memLp_top_squareWell vanishesAtInfinity_squareWell

/-! ### The eigenfunction

For `k > 0`, the equations `k tan k = κ` and `k² + κ² = 1` say that `cos k = k` and `κ = sin k`. -/

/-- The projection of the line onto `[-1, 1]`. -/
private def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)

private theorem clamp_of_le {x : ℝ} (hx : x ≤ -1) : clamp x = -1 := by
  rw [clamp, min_eq_right (by linarith), max_eq_left hx]

private theorem clamp_of_ge {x : ℝ} (hx : 1 ≤ x) : clamp x = 1 := by
  rw [clamp, min_eq_left hx, max_eq_right (by norm_num)]

private theorem clamp_of_mem {x : ℝ} (hx : x ∈ Icc (-1) 1) : clamp x = x := by
  rw [clamp, min_eq_right hx.2, max_eq_right hx.1]

private theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The even function that is `cos (k x)` on `[-1, 1]` and `cos k exp (-sin k (|x| - 1))`
outside. -/
private def boundState (k x : ℝ) : ℝ :=
  Real.cos (k * clamp x) * Real.exp (-(Real.sin k * |x - clamp x|))

/-- The derivative of `boundState k` when `cos k = k`. -/
private def boundStateDeriv (k x : ℝ) : ℝ :=
  -(k * Real.sin (k * clamp x)) * Real.exp (-(Real.sin k * |x - clamp x|))

private theorem continuous_boundState (k : ℝ) : Continuous (boundState k) := by
  have := continuous_clamp
  unfold boundState
  fun_prop

private theorem continuous_boundStateDeriv (k : ℝ) : Continuous (boundStateDeriv k) := by
  have := continuous_clamp
  unfold boundStateDeriv
  fun_prop

/-- Near a point other than `±1`, `clamp` is one of the constants `±1` or the identity. -/
private theorem eventually_clamp {x : ℝ} (hx : x ∉ ({-1, 1} : Set ℝ)) :
    (x ∉ Icc (-1) 1 ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ y in 𝓝 x, clamp y = ε ∧ |y - ε| = ε * y - 1) ∨
      (x ∈ Icc (-1) 1 ∧ ∀ᶠ y in 𝓝 x, clamp y = y) := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  rcases lt_or_gt_of_ne hx.1 with h | h
  · refine .inl ⟨fun h' ↦ h.not_ge h'.1, -1, .inr rfl, ?_⟩
    filter_upwards [Iio_mem_nhds h] with y (hy : y < -1)
    exact ⟨clamp_of_le hy.le, by rw [abs_of_neg (by linarith)]; ring⟩
  rcases lt_or_gt_of_ne hx.2 with h' | h'
  · exact .inr ⟨⟨h.le, h'.le⟩, by
      filter_upwards [Ioo_mem_nhds h h'] with y hy using clamp_of_mem (Ioo_subset_Icc_self hy)⟩
  · refine .inl ⟨fun h ↦ h'.not_ge h.2, 1, .inl rfl, ?_⟩
    filter_upwards [Ioi_mem_nhds h'] with y (hy : 1 < y)
    exact ⟨clamp_of_ge hy.le, by rw [abs_of_pos (by linarith), one_mul]⟩

/-- On either side of the well, a multiple of `exp (-κ (ε x - 1))` is differentiated by
multiplication by `-ε κ`. -/
private theorem hasDerivAt_mul_exp (c κ ε x : ℝ) :
    HasDerivAt (fun y ↦ c * Real.exp (-(κ * (ε * y - 1))))
      (-(ε * κ) * (c * Real.exp (-(κ * (ε * x - 1))))) x :=
  ((((((hasDerivAt_id x).const_mul ε).sub_const 1).const_mul κ).neg).exp.const_mul c).congr_deriv
    (by simp only [Pi.neg_apply, id_eq]; ring)

variable {k : ℝ}

/-- A solution of `cos k = k` lies in `(0, 1]`, so its sine is positive. -/
private theorem sin_pos_of_cos_eq_self (hk : Real.cos k = k) : 0 < Real.sin k := by
  have h : |k| ≤ 1 := hk ▸ Real.abs_cos_le_one k
  have h0 : 0 < k := hk ▸ Real.cos_pos_of_le_one h
  exact Real.sin_pos_of_pos_of_le_one h0 ((le_abs_self k).trans h)

private theorem hasDerivAt_boundState (hk : Real.cos k = k) {x : ℝ}
    (hx : x ∉ ({-1, 1} : Set ℝ)) : HasDerivAt (boundState k) (boundStateDeriv k x) x := by
  rcases eventually_clamp hx with ⟨-, ε, hε, h⟩ | ⟨-, h⟩
  · refine ((hasDerivAt_mul_exp (Real.cos (k * ε)) (Real.sin k) ε x).congr_of_eventuallyEq
      (h.mono fun y hy ↦ by rw [boundState, hy.1, hy.2])).congr_deriv ?_
    rw [boundStateDeriv, h.self_of_nhds.1, h.self_of_nhds.2]
    rcases hε with rfl | rfl <;> simp [hk] <;> ring
  · refine (((hasDerivAt_id x).const_mul k).cos.congr_of_eventuallyEq
      (h.mono fun y hy ↦ by simp [boundState, hy])).congr_deriv ?_
    simp [boundStateDeriv, h.self_of_nhds]
    ring

/-- The equation `u'' = (V + sin² k) u` for `u = boundState k`, away from the points `±1`. -/
private theorem hasDerivAt_boundStateDeriv (hk : Real.cos k = k) {x : ℝ}
    (hx : x ∉ ({-1, 1} : Set ℝ)) :
    HasDerivAt (boundStateDeriv k) ((squareWell x + Real.sin k ^ 2) * boundState k x) x := by
  rcases eventually_clamp hx with ⟨hx', ε, hε, h⟩ | ⟨hx', h⟩
  · refine ((hasDerivAt_mul_exp (-(k * Real.sin (k * ε))) (Real.sin k) ε x).congr_of_eventuallyEq
      (h.mono fun y hy ↦ by rw [boundStateDeriv, hy.1, hy.2])).congr_deriv ?_
    rw [boundState, h.self_of_nhds.1, h.self_of_nhds.2, squareWell_of_notMem hx']
    rcases hε with rfl | rfl <;> simp [hk] <;> ring
  · refine ((((hasDerivAt_id x).const_mul k).sin.const_mul (-k)).congr_of_eventuallyEq
      (h.mono fun y hy ↦ by simp [boundStateDeriv, hy])).congr_deriv ?_
    rw [squareWell_of_mem hx', boundState, h.self_of_nhds, Real.sin_sq, hk]
    simp
    ring

/-- The function `boundState k` decays exponentially. -/
private theorem abs_boundState_le (hκ : 0 < Real.sin k) (x : ℝ) :
    |boundState k x| ≤ Real.exp (Real.sin k) * Real.exp (-(Real.sin k * |x|)) := by
  have hc : |clamp x| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [boundState, abs_mul, Real.abs_exp, ← Real.exp_add]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
    (Real.exp_le_exp.2 ?_)
  nlinarith [abs_sub_abs_le_abs_sub x (clamp x)]

private theorem memLp_boundState (hκ : 0 < Real.sin k) :
    MemLp (fun x ↦ (boundState k x : ℂ)) 2 volume := by
  have hc : Continuous fun x ↦ Real.exp (-(Real.sin k * |x|)) := by fun_prop
  have h : MemLp (fun x ↦ Real.exp (-(Real.sin k * |x|))) 2 volume := by
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
    refine (integrable_exp_neg_mul_abs (mul_pos two_pos hκ)).congr (.of_forall fun x ↦ ?_)
    simp only [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  refine (h.const_mul (Real.exp (Real.sin k))).mono
    (Complex.continuous_ofReal.comp (continuous_boundState k)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_boundState_le hκ x).trans (le_abs_self _)

/-- If `cos k = k`, then `-sin² k` is an eigenvalue for the square well. -/
private theorem neg_sin_sq_mem_pointSpectrum (hk : Real.cos k = k) :
    ((-Real.sin k ^ 2 : ℝ) : ℂ) ∈ (schrodingerOperator ℂ squareWell).pointSpectrum := by
  have hu := memLp_boundState (sin_pos_of_cos_eq_self hk)
  set u : Lp ℂ 2 (volume : Measure ℝ) := hu.toLp
  set z : ℂ := ((-Real.sin k ^ 2 : ℝ) : ℂ)
  have hw : MemLp (fun x ↦ (((squareWell x + Real.sin k ^ 2) * boundState k x : ℝ) : ℂ)) 2
      volume := by
    refine ((hu.smul (memLp_top_squareWell.ofReal (K := ℂ))).add
      (hu.const_mul ((Real.sin k ^ 2 : ℝ) : ℂ))).ae_eq (.of_forall fun x ↦ ?_)
    simp [add_mul, mul_comm]
  -- `u'' = (V + sin² k) u` off the points `±1`, so this holds in the sense of distributions.
  have hgraph : (u, z • u) ∈ (schrodingerOperator ℂ squareWell).graph := by
    refine (mem_graph_schrodingerOperator_iff_weakLaplacianLp (w := hw.toLp) ?_).2
      (mem_graph_weakLaplacianLp_of_hasDerivAt_off_countable (toFinite {-1, 1}).countable
        (Complex.continuous_ofReal.comp (continuous_boundState k))
        (Complex.continuous_ofReal.comp (continuous_boundStateDeriv k))
        (fun x hx ↦ (hasDerivAt_boundState hk hx).ofReal_comp)
        (fun x hx ↦ (hasDerivAt_boundStateDeriv hk hx).ofReal_comp) hu.coeFn_toLp hw.coeFn_toLp)
    filter_upwards [hw.coeFn_toLp, hu.coeFn_toLp, Lp.coeFn_smul z u] with x h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, h₂]
    simp [z, add_mul]
  obtain ⟨v, hv, hv'⟩ := (LinearPMap.mem_graph_iff _).1 hgraph
  refine LinearPMap.mem_pointSpectrum_iff_exists.2 ⟨v, fun h0 ↦ ?_, hv'.trans (by rw [hv])⟩
  -- A continuous function that vanishes almost everywhere vanishes, but the value at `0` is `1`.
  have hu0 : u = 0 := hv.symm.trans h0
  have h : (fun x ↦ (boundState k x : ℂ)) =ᵐ[volume] fun _ ↦ 0 :=
    hu.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 hu0)
  have h1 := congrFun ((Complex.continuous_ofReal.comp
    (continuous_boundState k)).ae_eq_iff_eq volume continuous_const |>.1 h) 0
  simp [boundState, clamp_of_mem (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)] at h1

/-- **A bound state of the square well.** If `k tan k = κ` and `k² + κ² = 1`, then `-κ²` is an
isolated eigenvalue of finite multiplicity of `-d²/dx² - 1_{[-1, 1]}`. The equations force `κ > 0`,
and are even in `k`. -/
theorem neg_sq_mem_discreteSpectrum_squareWell {κ : ℝ} (h : k * Real.tan k = κ)
    (h1 : k ^ 2 + κ ^ 2 = 1) :
    ((-κ ^ 2 : ℝ) : ℂ) ∈ (schrodingerOperator ℂ squareWell).discreteSpectrum := by
  have hcos : 0 < Real.cos k :=
    Real.cos_pos_of_le_one ((sq_le_one_iff_abs_le_one k).1 (by linarith [sq_nonneg κ]))
  have h2 : k * Real.sin k = κ * Real.cos k := by
    rw [← h, mul_assoc, Real.tan_mul_cos hcos.ne']
  have h3 : Real.cos k ^ 2 = k ^ 2 := by
    linear_combination (-(Real.cos k) ^ 2) * h1 - (k * Real.sin k + κ * Real.cos k) * h2 +
      k ^ 2 * (Real.sin_sq_add_cos_sq k)
  have hk : Real.cos |k| = |k| := by
    rw [Real.cos_abs, ← abs_of_pos hcos]
    exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h3
  have hκ : -κ ^ 2 = -Real.sin |k| ^ 2 := by
    rw [Real.sin_sq, hk, sq_abs]
    linear_combination -h1
  rw [hκ]
  refine (LinearPMap.discreteSpectrum_union_essentialSpectrum.ge
    (LinearPMap.pointSpectrum_subset_spectrum (neg_sin_sq_mem_pointSpectrum hk))).resolve_right ?_
  rw [essentialSpectrum_squareWell, Complex.ofReal_injective.mem_set_image, mem_Ici, not_le]
  exact neg_neg_of_pos (pow_pos (sin_pos_of_cos_eq_self hk) 2)

/-- The equation `cos k = k` has a solution between `0.73` and `0.74`. -/
private theorem exists_cos_eq_self : ∃ k ∈ Ioo (0.73 : ℝ) 0.74, Real.cos k = k := by
  have h₁ : 0.73 < Real.cos 0.73 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := 0.73 / 2)
    have h' := Real.cos_sq (0.73 / 2)
    rw [show (2 : ℝ) * (0.73 / 2) = 0.73 by norm_num] at h'
    nlinarith
  have h₂ : Real.cos 0.74 < 0.74 := by
    have h := (abs_le.1 (Real.cos_bound (x := 0.74 / 2) (by norm_num [abs_le]))).2
    have h' := Real.cos_sq (0.74 / 2)
    have h₀ : 0 < Real.cos (0.74 / 2) := Real.cos_pos_of_le_one (by norm_num [abs_le])
    rw [show (2 : ℝ) * (0.74 / 2) = 0.74 by norm_num] at h'
    rw [abs_of_pos (by norm_num)] at h
    nlinarith
  obtain ⟨k, hk, hk'⟩ := intermediate_value_Ioo' (f := fun x ↦ Real.cos x - x) (by norm_num)
    (by fun_prop) (show (0 : ℝ) ∈ Ioo _ _ from ⟨sub_neg.2 h₂, sub_pos.2 h₁⟩)
  exact ⟨k, hk, sub_eq_zero.1 hk'⟩

/-- **The square well has an eigenvalue between `-0.47` and `-0.45`**, below its essential spectrum
`[0, ∞)`. It is `-κ²` for some `k, κ > 0` with `k tan k = κ` and `k² + κ² = 1`. -/
theorem exists_neg_sq_mem_discreteSpectrum_squareWell :
    ∃ k κ : ℝ, k ∈ Ioo 0.73 0.74 ∧ 0 < κ ∧ k * Real.tan k = κ ∧ k ^ 2 + κ ^ 2 = 1 ∧
      -κ ^ 2 ∈ Ioo (-0.47) (-0.45) ∧
        ((-κ ^ 2 : ℝ) : ℂ) ∈ (schrodingerOperator ℂ squareWell).discreteSpectrum := by
  obtain ⟨k, hk, hk'⟩ := exists_cos_eq_self
  have hk0 : 0 < k := lt_trans (by norm_num) hk.1
  have h : k * Real.tan k = Real.sin k := by
    rw [Real.tan_eq_sin_div_cos, hk', mul_div_cancel₀ _ hk0.ne']
  have h1 : k ^ 2 + Real.sin k ^ 2 = 1 := by
    linear_combination Real.sin_sq_add_cos_sq k - (Real.cos k + k) * hk'
  exact ⟨k, Real.sin k, hk, sin_pos_of_cos_eq_self hk', h, h1,
    ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩,
    neg_sq_mem_discreteSpectrum_squareWell h h1⟩

end TauCeti.Examples.BoundedPotential
