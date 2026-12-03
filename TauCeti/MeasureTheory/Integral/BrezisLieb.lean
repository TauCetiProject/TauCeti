/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Brezis–Lieb lemma

Let `0 < p < ∞`, and let `f n` be a sequence of functions on a measure space `(X, ν)` with values in
a normed group, bounded in `Lᵖ` and converging almost everywhere to `g`. Fatou's lemma only gives
`‖g‖_p ≤ liminf ‖f n‖_p`. The Brezis–Lieb lemma identifies the defect: the `p`-th power of the norm
splits asymptotically between the limit and the remainder,

`∫ |‖f n‖ ^ p - ‖f n - g‖ ^ p - ‖g‖ ^ p| → 0`,

so `‖f n‖_p ^ p - ‖f n - g‖_p ^ p → ‖g‖_p ^ p`. This is how a loss of compactness is measured in
concentration-compactness arguments: along a minimizing sequence for a variational problem it
separates the part of the `Lᵖ` mass that is kept in the weak limit from the part that escapes.

The bound on `‖f n‖_p` cannot be dropped: on `(0, 1)` with `p = 2`, the functions
`1 + n 1_{(0, 1/n)}` converge almost everywhere to `1`, but the integrals above all equal `2`.

The proof rests on an elementary inequality: for every `δ > 0` and all `a`, `b` in a normed group,
`|‖a + b‖ ^ p - ‖b‖ ^ p| ≤ ((1 + δ) ^ p - 1) ‖b‖ ^ p + (1 + δ⁻¹) ^ p ‖a‖ ^ p`. With `a = g` and
`b = f n - g`, the positive part of `|‖f n‖ ^ p - ‖f n - g‖ ^ p - ‖g‖ ^ p| - ε ‖f n - g‖ ^ p`,
where `ε = (1 + δ) ^ p - 1`, is dominated by a multiple of `‖g‖ ^ p` and tends to `0` almost
everywhere, so its integral tends to `0` by dominated convergence. The remaining term is at most
`ε` times a bound for `∫ ‖f n - g‖ ^ p`, and `ε` can be taken as small as we like.

## Main results

* `TauCeti.abs_norm_add_rpow_sub_norm_rpow_le`: the elementary inequality.
* `TauCeti.tendsto_integral_abs_norm_rpow_sub_sub`: the Brezis–Lieb lemma,
  `∫ |‖f n‖ ^ p - ‖f n - g‖ ^ p - ‖g‖ ^ p| → 0`.
* `TauCeti.tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow`: its consequence
  `∫ ‖f n‖ ^ p - ∫ ‖f n - g‖ ^ p → ∫ ‖g‖ ^ p`.

## References

* H. Brezis and E. Lieb, *A relation between pointwise convergence of functions and convergence of
  functionals*, Proc. Amer. Math. Soc. **88** (1983), 486–490, Theorem 2.
* R. L. Frank, *Ground states of semi-linear PDEs*, lecture notes, Lemma 3.1.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {E : Type*}

/-- **The elementary Brezis–Lieb inequality.** For `0 ≤ p` and `δ > 0`, the `p`-th power of the
norm changes by at most `((1 + δ) ^ p - 1) ‖b‖ ^ p + (1 + δ⁻¹) ^ p ‖a‖ ^ p` when `a` is added to
`b`. The first coefficient tends to `0` with `δ`. -/
theorem abs_norm_add_rpow_sub_norm_rpow_le [SeminormedAddGroup E] {p δ : ℝ} (hp : 0 ≤ p)
    (hδ : 0 < δ) (a b : E) :
    |‖a + b‖ ^ p - ‖b‖ ^ p| ≤ ((1 + δ) ^ p - 1) * ‖b‖ ^ p + (1 + δ⁻¹) ^ p * ‖a‖ ^ p := by
  -- `(s + t) ^ p ≤ (1 + δ) ^ p s ^ p + (1 + δ⁻¹) ^ p t ^ p`: one of `s + t ≤ (1 + δ) s` and
  -- `s + t ≤ (1 + δ⁻¹) t` holds.
  have key {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      (s + t) ^ p ≤ (1 + δ) ^ p * s ^ p + (1 + δ⁻¹) ^ p * t ^ p := by
    rcases le_or_gt t (δ * s) with h | h
    · calc (s + t) ^ p ≤ ((1 + δ) * s) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
        _ = (1 + δ) ^ p * s ^ p := Real.mul_rpow (by positivity) hs
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have h' : s < δ⁻¹ * t := (lt_inv_mul_iff₀ hδ).2 h
      calc (s + t) ^ p ≤ ((1 + δ⁻¹) * t) ^ p :=
            Real.rpow_le_rpow (by positivity) (by linarith) hp
        _ = (1 + δ⁻¹) ^ p * t ^ p := Real.mul_rpow (by positivity) ht
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hη : 0 ≤ (1 + δ) ^ p - 1 := sub_nonneg.2 (Real.one_le_rpow (by linarith) hp)
  rw [abs_sub_le_iff]
  constructor
  · have hab : ‖a + b‖ ≤ ‖b‖ + ‖a‖ := (norm_add_le a b).trans_eq (add_comm _ _)
    have h := (Real.rpow_le_rpow (norm_nonneg _) hab hp).trans (key (norm_nonneg b) (norm_nonneg a))
    linarith
  · rcases le_total ‖a + b‖ ‖b‖ with hab | hab
    · have hb : ‖b‖ ≤ ‖a + b‖ + ‖a‖ := by
        simpa [add_comm ‖a + b‖] using norm_add_le (-a) (a + b)
      have h := (Real.rpow_le_rpow (norm_nonneg _) hb hp).trans
        (key (norm_nonneg (a + b)) (norm_nonneg a))
      have h' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hab hp) hη
      linarith
    · have := Real.rpow_le_rpow (norm_nonneg _) hab hp
      have : 0 ≤ ((1 + δ) ^ p - 1) * ‖b‖ ^ p + (1 + δ⁻¹) ^ p * ‖a‖ ^ p := by positivity
      linarith

variable [NormedAddCommGroup E] {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- A function in `Lᵖ` with `‖h‖_p ≤ B < ∞` has `∫ ‖h‖ ^ p ≤ B ^ p`. -/
private lemma integral_norm_rpow_le_toReal_rpow {p : ℝ} (hp : 0 < p) {h : X → E}
    (hh : MemLp h (ENNReal.ofReal p) ν) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hhB : eLpNorm h (ENNReal.ofReal p) ν ≤ B) : ∫ x, ‖h x‖ ^ p ∂ν ≤ B.toReal ^ p := by
  rw [hh.eLpNorm_eq_integral_rpow_norm (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.ofReal_le_iff_le_toReal hB] at hhB
  have hI : 0 ≤ ∫ x, ‖h x‖ ^ p ∂ν := integral_nonneg fun x ↦ by positivity
  calc ∫ x, ‖h x‖ ^ p ∂ν = ((∫ x, ‖h x‖ ^ p ∂ν) ^ p⁻¹) ^ p := (Real.rpow_inv_rpow hI hp.ne').symm
    _ ≤ B.toReal ^ p := Real.rpow_le_rpow (by positivity) hhB hp.le

/-- The elementary inequality in the form used for the Brezis–Lieb lemma: for `0 < p` and `ε > 0`
there is `K ≥ 0` with `|‖u‖ ^ p - ‖u - v‖ ^ p - ‖v‖ ^ p| ≤ ε ‖u - v‖ ^ p + K ‖v‖ ^ p`. -/
private lemma exists_abs_norm_rpow_sub_sub_le {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ u v : E, |‖u‖ ^ p - ‖u - v‖ ^ p - ‖v‖ ^ p| ≤ ε * ‖u - v‖ ^ p + K * ‖v‖ ^ p := by
  -- Take `δ` with `(1 + δ) ^ p - 1 = ε`.
  set δ := (1 + ε) ^ p⁻¹ - 1
  have hδ : 0 < δ := sub_pos.2 (Real.one_lt_rpow (by linarith) (inv_pos.2 hp))
  have hηδ : (1 + δ) ^ p - 1 = ε := by
    simp [δ, Real.rpow_inv_rpow (by linarith : 0 ≤ 1 + ε) hp.ne']
  refine ⟨1 + (1 + δ⁻¹) ^ p, by positivity, fun u v ↦ ?_⟩
  have h := abs_norm_add_rpow_sub_norm_rpow_le hp.le hδ v (u - v)
  rw [add_sub_cancel, hηδ] at h
  have h' := abs_sub (‖u‖ ^ p - ‖u - v‖ ^ p) (‖v‖ ^ p)
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖v‖ ^ p)] at h'
  linarith

/-- The dominated convergence step of the Brezis–Lieb lemma: the positive part of
`|‖f n‖ ^ p - ‖f n - g‖ ^ p - ‖g‖ ^ p| - ε ‖f n - g‖ ^ p` is integrable, and its integral tends
to `0`. -/
private lemma tendsto_integral_max_zero_abs_norm_rpow_sub_sub_sub_mul {p ε : ℝ} (hp : 0 < p)
    (hε : 0 < ε) {f : ℕ → X → E} {g : X → E} (hf : ∀ n, AEStronglyMeasurable (f n) ν)
    (hg : AEStronglyMeasurable g ν) (hgi : Integrable (fun x ↦ ‖g x‖ ^ p) ν)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    let F : E × E → ℝ :=
      fun z ↦ max 0 (|‖z.1‖ ^ p - ‖z.1 - z.2‖ ^ p - ‖z.2‖ ^ p| - ε * ‖z.1 - z.2‖ ^ p)
    (∀ n, Integrable (fun x ↦ F (f n x, g x)) ν) ∧
      Tendsto (fun n ↦ ∫ x, F (f n x, g x) ∂ν) atTop (𝓝 0) := by
  intro F
  obtain ⟨K, hK0, hK⟩ := exists_abs_norm_rpow_sub_sub_le (E := E) hp hε
  have hF : Continuous F := by
    have := Real.continuous_rpow_const hp.le
    fun_prop
  have hFmeas (n : ℕ) : AEStronglyMeasurable (fun x ↦ F (f n x, g x)) ν :=
    hF.comp_aestronglyMeasurable ((hf n).prodMk hg)
  -- `F (u, v)` is dominated by `K ‖v‖ ^ p`.
  have hFbound (n : ℕ) : ∀ᵐ x ∂ν, ‖F (f n x, g x)‖ ≤ K * ‖g x‖ ^ p :=
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (by positivity) (by linarith [hK (f n x) (g x)])
  refine ⟨fun n ↦ (hgi.const_mul K).mono' (hFmeas n) (hFbound n), ?_⟩
  -- `F (f n, g) → F (g, g) = 0` almost everywhere.
  have h := tendsto_integral_of_dominated_convergence (fun x ↦ K * ‖g x‖ ^ p) hFmeas
    (hgi.const_mul K) hFbound (f := fun _ ↦ 0) (hlim.mono fun x hx ↦ by
      have h0 : F (g x, g x) = 0 := by simp [F, Real.zero_rpow hp.ne']
      simpa only [h0, Function.comp_def] using
        (hF.tendsto (g x, g x)).comp (hx.prodMk_nhds tendsto_const_nhds))
  simpa using h

/-- **The Brezis–Lieb lemma.** Let `0 < p`, and let `f n` be bounded in `Lᵖ` and converge almost
everywhere to `g`. Then `∫ |‖f n‖ ^ p - ‖f n - g‖ ^ p - ‖g‖ ^ p| → 0`. -/
theorem tendsto_integral_abs_norm_rpow_sub_sub {p : ℝ} (hp : 0 < p) {f : ℕ → X → E} {g : X → E}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hbdd : ∀ n, eLpNorm (f n) (ENNReal.ofReal p) ν ≤ C)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ∂ν) atTop (𝓝 0) := by
  set q := ENNReal.ofReal p
  have hfL (n : ℕ) : MemLp (f n) q ν := (hbdd n).trans_lt hC.lt_top
  have hf (n : ℕ) : AEStronglyMeasurable (f n) ν := (hfL n).aestronglyMeasurable
  have hg : AEStronglyMeasurable g ν := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hgC : eLpNorm g q ν ≤ C :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbdd) hf hg hlim
  have hgL : MemLp g q ν := hgC.trans_lt hC.lt_top
  have hfg (n : ℕ) : MemLp (f n - g) q ν := (hfL n).sub hgL
  have hint {h : X → E} (hh : MemLp h q ν) : Integrable (fun x ↦ ‖h x‖ ^ p) ν := by
    simpa [q, hp.le] using hh.integrable_norm_rpow (by simpa [q] using hp) ENNReal.ofReal_ne_top
  have hfgi (n : ℕ) : Integrable (fun x ↦ ‖f n x - g x‖ ^ p) ν := hint (hfg n)
  -- A uniform bound `M` for `∫ ‖f n - g‖ ^ p`.
  set M := (ENNReal.LpAddConst q * (C + C)).toReal ^ p
  have hM (n : ℕ) : ∫ x, ‖f n x - g x‖ ^ p ∂ν ≤ M :=
    integral_norm_rpow_le_toReal_rpow hp (hfg n)
      (ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top q).ne (ENNReal.add_ne_top.2 ⟨hC, hC⟩))
      ((eLpNorm_sub_le' q).trans (by gcongr; exact hbdd n))
  have hM0 : 0 ≤ M := by positivity
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (integral_nonneg fun x ↦ abs_nonneg _), fun b hb ↦ ?_⟩
  -- Take `ε` with `ε M < b / 2`; the rest of the integral is eventually below `b / 2`.
  set ε := b / (2 * (M + 1))
  have hε : 0 < ε := by positivity
  have hεM : ε * M + ε = b / 2 := by
    simp only [ε]
    field_simp
  obtain ⟨hFint, hFlim⟩ :=
    tendsto_integral_max_zero_abs_norm_rpow_sub_sub_sub_mul hp hε hf hg (hint hgL) hlim
  filter_upwards [hFlim.eventually (gt_mem_nhds (half_pos hb))] with n hn
  calc ∫ x, |‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| ∂ν
      ≤ ∫ x, (ε * ‖f n x - g x‖ ^ p + max 0
          (|‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| - ε * ‖f n x - g x‖ ^ p)) ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun x ↦ abs_nonneg _)
          (((hfgi n).const_mul ε).add (hFint n))
          (Eventually.of_forall fun x ↦ by
            have := le_max_right 0
              (|‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| - ε * ‖f n x - g x‖ ^ p)
            linarith)
    _ = ε * ∫ x, ‖f n x - g x‖ ^ p ∂ν + ∫ x, max 0
          (|‖f n x‖ ^ p - ‖f n x - g x‖ ^ p - ‖g x‖ ^ p| - ε * ‖f n x - g x‖ ^ p) ∂ν := by
        rw [integral_add ((hfgi n).const_mul ε) (hFint n), integral_const_mul]
    _ < b := by nlinarith [hM n]

/-- **The Brezis–Lieb lemma, integrated form.** Let `0 < p`, and let `f n` be bounded in `Lᵖ` and
converge almost everywhere to `g`. Then `∫ ‖f n‖ ^ p - ∫ ‖f n - g‖ ^ p → ∫ ‖g‖ ^ p`, that is,
`‖f n‖_p ^ p - ‖f n - g‖_p ^ p → ‖g‖_p ^ p`. -/
theorem tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow {p : ℝ} (hp : 0 < p)
    {f : ℕ → X → E} {g : X → E} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbdd : ∀ n, eLpNorm (f n) (ENNReal.ofReal p) ν ≤ C)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, ‖f n x‖ ^ p ∂ν - ∫ x, ‖f n x - g x‖ ^ p ∂ν) atTop
      (𝓝 (∫ x, ‖g x‖ ^ p ∂ν)) := by
  set q := ENNReal.ofReal p
  have hfL (n : ℕ) : MemLp (f n) q ν := (hbdd n).trans_lt hC.lt_top
  have hf (n : ℕ) : AEStronglyMeasurable (f n) ν := (hfL n).aestronglyMeasurable
  have hgL : MemLp g q ν :=
    (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbdd) hf
      (aestronglyMeasurable_of_tendsto_ae atTop hf hlim) hlim).trans_lt hC.lt_top
  have hint {h : X → E} (hh : MemLp h q ν) : Integrable (fun x ↦ ‖h x‖ ^ p) ν := by
    simpa [q, hp.le] using hh.integrable_norm_rpow (by simpa [q] using hp) ENNReal.ofReal_ne_top
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_integral_abs_norm_rpow_sub_sub hp hC hbdd hlim)
  have hfgi : Integrable (fun x ↦ ‖f n x - g x‖ ^ p) ν := hint ((hfL n).sub hgL)
  have hdiff : Integrable (fun x ↦ ‖f n x‖ ^ p - ‖f n x - g x‖ ^ p) ν := (hint (hfL n)).sub hfgi
  rw [← integral_sub (hint (hfL n)) hfgi, ← integral_sub hdiff (hint hgL)]
  exact norm_integral_le_integral_norm _

end TauCeti
