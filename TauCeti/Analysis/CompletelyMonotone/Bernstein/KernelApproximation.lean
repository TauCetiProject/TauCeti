/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation

/-!
# Bernstein approximation of the Laplace kernel

For order `n ≥ 2`, the Bernstein kernel is the positive part of `1 - xp/(n-1)` raised
to the power `n-1`. It tends pointwise to `exp (-xp)`. On the nonnegative half-line
the approximation is uniform for fixed `x ≥ 0`, so the integral error tends to zero even
when the measure varies with `n`, provided the masses are eventually bounded.

## Main declarations

* `TauCeti.bernsteinKernel`, `TauCeti.continuous_bernsteinKernel`,
  `TauCeti.bernsteinKernel_nonneg`, `TauCeti.bernsteinKernel_le_one`,
  `TauCeti.bernsteinKernelBoundedContinuous`,
  `TauCeti.bernsteinKernelBoundedContinuous_apply`, `TauCeti.integrable_bernsteinKernel`,
  `TauCeti.bernsteinKernel_tendsto`: the rescaled Laplace kernel, its bundled
  bounded-continuous `p`-dependence on the nonnegative half-line, and its pointwise limit
  `e^{-xp}` (bundled as `TauCeti.laplaceKernelBoundedContinuous` in
  `CompletelyMonotone/Laplace/Kernel.lean`).
* `TauCeti.tendstoUniformlyOn_bernsteinKernel`: uniform convergence on the nonnegative half-line.
* `TauCeti.integral_bernsteinKernel_sub_laplaceKernel_tendsto_zero_of_mass_bound`:
  Bernstein-kernel to Laplace-kernel error tends to `0`.

## References

* D. Chafaï, *Aspects of the Bernstein theorem* (2013).
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions* (de Gruyter, 2nd ed. 2012), Ch. 1.
-/

public section

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction NNReal Topology

namespace TauCeti

/-- The Bernstein kernel `φ_n(x,p) = max(1 - xp/(n-1), 0)ⁿ⁻¹` for `n ≥ 2`. After the change of
variable `p = (n-1)/t`, the Taylor integral kernel on `[0, T]` becomes `φ_n(x, p)`, which
converges pointwise to `e^{-xp}` as `n → ∞` (the classical `(1-x/n)ⁿ → e^{-x}` limit). -/
noncomputable def bernsteinKernel (n : ℕ) (x p : ℝ) : ℝ :=
  if n ≤ 1 then 0 else (max (1 - x * p / (↑(n - 1) : ℝ)) 0) ^ (n - 1)

/-- The Bernstein kernel vanishes for `n ≤ 1`. -/
@[simp] lemma bernsteinKernel_of_le_one {n : ℕ} (hn : n ≤ 1) (x p : ℝ) :
    bernsteinKernel n x p = 0 := by
  rw [bernsteinKernel, ite_eq_left hn]

/-- The defining formula for the Bernstein kernel at `2 ≤ n`. -/
@[simp]
lemma bernsteinKernel_of_two_le {n : ℕ} (hn : 2 ≤ n) (x p : ℝ) :
    bernsteinKernel n x p = (max (1 - x * p / (↑(n - 1) : ℝ)) 0) ^ (n - 1) := by
  have hnle : ¬ n ≤ 1 := by omega
  rw [bernsteinKernel, ite_eq_right hnle]

/-- The Bernstein kernel is continuous in `p` for fixed `n` and `x`. -/
lemma continuous_bernsteinKernel (n : ℕ) (x : ℝ) : Continuous (bernsteinKernel n x) := by
  unfold bernsteinKernel
  split_ifs <;> fun_prop

/-- The Bernstein kernel is nonnegative. -/
@[simp] lemma bernsteinKernel_nonneg (n : ℕ) (x p : ℝ) : 0 ≤ bernsteinKernel n x p := by
  rw [bernsteinKernel]; split_ifs <;> positivity

/-- The truncated Bernstein kernel is bounded above by the exponential for every order
and both signs of its arguments. -/
lemma bernsteinKernel_le_exp (n : ℕ) (x p : ℝ) :
    bernsteinKernel n x p ≤ Real.exp (-(x * p)) := by
  by_cases hn : n ≤ 1
  · simpa [bernsteinKernel_of_le_one hn] using (Real.exp_pos (-(x * p))).le
  have hm : 0 < n - 1 := by omega
  rw [bernsteinKernel_of_two_le (by omega : 2 ≤ n)]
  by_cases h : x * p ≤ (n - 1 : ℕ)
  · rw [max_eq_left (sub_nonneg.2 ((div_le_one (Nat.cast_pos.2 hm)).2 h))]
    exact Real.one_sub_div_pow_le_exp_neg h
  · rw [max_eq_right (sub_nonpos.2 ((one_le_div (Nat.cast_pos.2 hm)).2 (le_of_not_ge h))),
      zero_pow hm.ne']
    exact (Real.exp_pos _).le

/-- If the product of the arguments is nonnegative, the Bernstein kernel is at most one. -/
lemma bernsteinKernel_le_one {n : ℕ} {x p : ℝ} (h : 0 ≤ x * p) :
    bernsteinKernel n x p ≤ 1 :=
  (bernsteinKernel_le_exp n x p).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 h))

/-- The Bernstein kernel as a bundled bounded continuous test function of the nonnegative
variable `p`, for fixed `n` and nonnegative `x`. -/
noncomputable def bernsteinKernelBoundedContinuous (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ℝ≥0 →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun p => bernsteinKernel n x (p : ℝ))
    ((continuous_bernsteinKernel n x).comp NNReal.continuous_coe) 1 fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bernsteinKernel_nonneg n x p)]
      exact bernsteinKernel_le_one (mul_nonneg hx p.val_nonneg)

/-- The bundled Bernstein kernel evaluates to the unbundled kernel on `ℝ≥0`. -/
@[simp]
lemma bernsteinKernelBoundedContinuous_apply (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (p : ℝ≥0) :
    bernsteinKernelBoundedContinuous n hx p = bernsteinKernel n x (p : ℝ) := by
  rw [bernsteinKernelBoundedContinuous, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- **The Bernstein kernel at a nonnegative point is integrable against a finite measure.** For
`0 ≤ x`, the map `p ↦ bernsteinKernel n x p` is integrable against any finite measure on `ℝ≥0`.
The companion of `TauCeti.integrable_exp_neg_mul`, which says the same of the Laplace kernel. -/
lemma integrable_bernsteinKernel (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) : Integrable (fun p : ℝ≥0 => bernsteinKernel n x (p : ℝ)) μ := by
  have h := (bernsteinKernelBoundedContinuous n hx).integrable μ
  rwa [funext (bernsteinKernelBoundedContinuous_apply n hx)] at h

/-- **Pointwise convergence of the Bernstein kernel** to the Laplace kernel:
`φ_n(x,p) → e^{-xp}` as `n → ∞`. -/
lemma bernsteinKernel_tendsto (x p : ℝ) :
    Tendsto (fun n : ℕ => bernsteinKernel n x p) atTop (nhds (Real.exp (-(x * p)))) := by
  set g := fun n : ℕ => (1 + (-(x * p)) / (↑n : ℝ)) ^ n with hg_def
  have hg_tendsto : Tendsto g atTop (nhds (Real.exp (-(x * p)))) :=
    Real.tendsto_one_add_div_pow_exp (-(x * p))
  have hshift : Tendsto (fun n : ℕ => g (n - 1)) atTop (nhds (Real.exp (-(x * p)))) :=
    hg_tendsto.comp (tendsto_atTop_atTop.mpr (fun b => ⟨b + 1, fun n hn => by omega⟩))
  apply Tendsto.congr' _ hshift
  rw [eventuallyEq_iff_exists_mem]
  refine ⟨{n : ℕ | n ≥ Nat.ceil (x * p) + 2}, mem_atTop _, ?_⟩
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [hg_def, bernsteinKernel_of_two_le (by omega : 2 ≤ n)]
  have hn1_pos : (0 : ℝ) < ↑(n - 1) := Nat.cast_pos.mpr (by omega)
  have hn1_ge : x * p ≤ ↑(n - 1) := by
    calc x * p ≤ ↑(Nat.ceil (x * p)) := Nat.le_ceil _
    _ ≤ ↑(n - 1) := by exact_mod_cast (by omega : Nat.ceil (x * p) ≤ n - 1)
  congr 1
  rw [max_eq_left]
  · ring
  · rw [sub_nonneg]; exact div_le_one_of_le₀ hn1_ge hn1_pos.le

/-- **Compact-support tail estimate.** Once `M` exceeds `C + 2C²/ε`, the error parameter
`xp² / (M - xp)` stays below `ε / 2` for every `0 ≤ xp ≤ C`. Positivity of `M - C` follows
from the size hypothesis, so the only inputs are the pointwise bounds on `xp`. -/
private lemma sq_div_sub_lt_div_two (xp C ε M : ℝ) (hxp_nn : 0 ≤ xp) (hxp_le_C : xp ≤ C)
    (hε : 0 < ε) (hM : 2 * C ^ 2 / ε < M - C) :
    xp ^ 2 / (M - xp) < ε / 2 := by
  have haux : 0 ≤ 2 * C ^ 2 / ε := div_nonneg (by positivity) hε.le
  have hMC_pos : 0 < M - C := by linarith
  -- Monotone in the numerator and the denominator: `xp²/(M-xp) ≤ C²/(M-C)`.
  have hmono : xp ^ 2 / (M - xp) ≤ C ^ 2 / (M - C) :=
    div_le_div₀ (sq_nonneg C) (sq_le_sq' (by linarith) hxp_le_C) hMC_pos (by linarith)
  -- The size hypothesis on `M` forces `C²/(M-C) < ε/2`.
  have hsmall : C ^ 2 / (M - C) < ε / 2 := by
    rw [div_lt_div_iff₀ hMC_pos (by positivity : (0 : ℝ) < 2)]
    have h2 : ε * (M - C) > ε * (2 * C ^ 2 / ε) := mul_lt_mul_of_pos_left hM hε
    rw [mul_div_cancel₀ _ (ne_of_gt hε)] at h2
    linarith
  linarith

private lemma kernel_error_lt_of_mul_le (C ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x p : ℝ, 0 ≤ x * p → x * p ≤ C →
      |bernsteinKernel n x p - Real.exp (-(x * p))| < ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C + 2 + 2 * C ^ 2 / ε)
  refine ⟨N₀, fun n hn x p hxp_nn hxp_le_C => ?_⟩
  have hn_gt : (↑n : ℝ) > C + 2 + 2 * C ^ 2 / ε := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
  have haux : 0 ≤ 2 * C ^ 2 / ε := div_nonneg (by positivity) hε.le
  have hn_ge2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) < ↑n by linarith).le
  have hle := bernsteinKernel_le_exp n x p
  rw [abs_of_nonpos (by linarith), neg_sub]
  set m := n - 1
  have hm_pos : (0 : ℝ) < ↑m := Nat.cast_pos.mpr (by omega)
  have hm_eq : (↑m : ℝ) = ↑n - 1 := by rw [Nat.cast_sub (show 1 ≤ n by omega)]; simp
  set u := x * p / ↑m with hu_def
  have hu_nn : 0 ≤ u := div_nonneg hxp_nn hm_pos.le
  have hu_lt_1 : u < 1 := by rw [div_lt_one hm_pos]; linarith [hm_eq]
  have hkernel_eq : bernsteinKernel n x p = (1 - u) ^ m := by
    rw [bernsteinKernel_of_two_le hn_ge2]
    congr 1
    exact max_eq_left (by
      -- `max_eq_left` needs the truncated factor `1 - x*p/m` nonneg; expose it as the defeq goal.
      change 0 ≤ 1 - x * p / (↑m : ℝ)
      rw [← hu_def]; linarith)
  rw [hkernel_eq]
  set b := ↑m * u ^ 2 / (1 - u) with hb_def
  have hmu : ↑m * u = x * p := by simp only [hu_def]; field_simp [hm_pos.ne']
  -- The local error is at most `b`, and `b < ε / 2` when `x * p ≤ C`.
  have hstep : Real.exp (-(x * p)) - (1 - u) ^ m ≤ b := by
    rw [hb_def, ← hmu]
    exact (Real.exp_neg_mul_sub_one_sub_pow_le hu_nn (by linarith) m).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.2 hu_lt_1) (by linarith))
  have hb_eq : b = (x * p) ^ 2 / (↑m - x * p) := by
    simp only [hb_def, hu_def]
    field_simp [hm_pos.ne']
  have hb_small : b < ε / 2 := by
    rw [hb_eq]
    exact sq_div_sub_lt_div_two (x * p) C ε ↑m hxp_nn hxp_le_C hε (by linarith [hm_eq])
  linarith

/-- For each nonnegative parameter, the Bernstein kernels converge uniformly on the closed
nonnegative half-line to the Laplace kernel. -/
lemma tendstoUniformlyOn_bernsteinKernel {x : ℝ} (hx : 0 ≤ x) :
    TendstoUniformlyOn (fun n p => bernsteinKernel n x p) (fun p => Real.exp (-(x * p)))
      atTop (Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨C, hC⟩ := Metric.tendsto_atTop.mp Real.tendsto_exp_neg_atTop_nhds_zero ε hε
  obtain ⟨N, hN⟩ := kernel_error_lt_of_mul_le C ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro p hp
  rw [Real.dist_eq, abs_sub_comm]
  by_cases h : x * p ≤ C
  · exact hN n hn x p (mul_nonneg hx hp) h
  · rw [abs_of_nonpos (sub_nonpos.2 (bernsteinKernel_le_exp n x p))]
    have htail := hC (x * p) (le_of_not_ge h)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htail
    linarith [bernsteinKernel_nonneg n x p]

/-- For `x ≥ 0`, if the measures `σ n` on `ℝ≥0` eventually have total mass at most
`ENNReal.ofReal C`, then the integral of `bernsteinKernel n x p - Real.exp (-(x * p))` against
`σ n` tends to zero as `n → ∞`. -/
lemma integral_bernsteinKernel_sub_laplaceKernel_tendsto_zero_of_mass_bound
    {C : ℝ} (σ : ℕ → Measure ℝ≥0)
    (hmass : ∀ᶠ n in atTop, (σ n) univ ≤ ENNReal.ofReal C) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => ∫ p : ℝ≥0,
        (bernsteinKernel n x (p : ℝ) - Real.exp (-(x * (p : ℝ)))) ∂(σ n))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmax : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hδ : 0 < ε / (2 * max C 1) := div_pos hε (by positivity)
  have hunif := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_bernsteinKernel hx) _ hδ
  apply eventually_atTop.1
  filter_upwards [hunif, hmass] with n hn hmass_n
  have : IsFiniteMeasure (σ n) := ⟨hmass_n.trans_lt ENNReal.ofReal_lt_top⟩
  rw [dist_zero_right]
  calc
    _ ≤ ε / (2 * max C 1) * (σ n).real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun p => by
        simpa only [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using
          (hn (p : ℝ) p.val_nonneg).le)
    _ ≤ ε / (2 * max C 1) * max C 1 :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hmax.le
        (hmass_n.trans (ENNReal.ofReal_le_ofReal (le_max_left C 1)))) hδ.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end TauCeti
