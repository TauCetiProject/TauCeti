/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Phragmén–Lindelöf principle on half-planes

A function that is bounded on the open upper half-plane, holomorphic there and continuous up to
the real axis is bounded on the closed upper half-plane by any bound it satisfies on the real
axis. This is the rotation by `I` of Mathlib's right half-plane principle
`PhragmenLindelof.right_half_plane_of_bounded_on_real`, specialised to bounded functions.

It is the form of the maximum principle used for correlation functions that continue
analytically into the upper half-plane, such as those of ground states of C⋆-dynamics.

The file also proves the uniqueness statement behind Watson's lemma: a function holomorphic on a
half-plane `a < Re z` with `‖f z‖ ≤ K exp (-A ‖z‖)` there for some `A > 0` vanishes
(`TauCeti.PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_neg_mul_norm`). Multiplication by
`exp (-(2 A / π) z log (1 + z))`, of norm at most `exp (A ‖z‖)` on the right half-plane, leaves a
bounded function that decays faster than every exponential on the positive real axis, to which
Mathlib's `PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay` applies.
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TauCeti.PhragmenLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {C : ℝ} {z : ℂ}

/-- **Phragmén–Lindelöf principle on the upper half-plane.** If `f` is bounded on the open upper
half-plane, holomorphic there, continuous on its closure, and bounded by `C` on the real axis,
then `f` is bounded by `C` on the closed upper half-plane. -/
theorem upper_half_plane_of_isBounded (hd : DiffContOnCl ℂ f {z | 0 < z.im})
    (hb : Bornology.IsBounded (f '' {z | 0 < z.im})) (hre : ∀ x : ℝ, ‖f x‖ ≤ C)
    (hz : 0 ≤ z.im) : ‖f z‖ ≤ C := by
  -- rotate the right half-plane onto the upper half-plane by `w ↦ I * w`
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  have hmaps : MapsTo (fun w : ℂ => I * w) {w | 0 < w.re} {z | 0 < z.im} := fun w hw => by
    simpa using hw
  have hbound {w : ℂ} (hw : 0 < w.re) : ‖f (I * w)‖ ≤ M := hM _ (mem_image_of_mem f (hmaps hw))
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := fun w => f (I * w))
    (C := C) (z := -I * z) (hd.comp (differentiable_id.const_mul I).diffContOnCl hmaps)
    ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound M (eventually_inf_principal.mpr <|
      .of_forall fun w hw => by simpa using hbound hw)⟩
    ⟨M, eventually_map.mpr <| (eventually_gt_atTop 0).mono fun x hx => hbound (by simpa)⟩
    (fun x => by rw [mul_left_comm, I_mul_I, mul_neg_one]; simpa using hre (-x))
    (by simpa using hz)
  rwa [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] at h

private theorem norm_exp_smul_rotated (a : ℝ) (w : ℂ) :
    ‖Complex.exp (-(a : ℂ) * w) • f (I * w)‖ =
      Real.exp (-a * w.re) * ‖f (I * w)‖ := by
  rw [norm_smul, Complex.norm_exp, ← ofReal_neg, re_ofReal_mul]

private theorem norm_twist_le_exp {a B : ℝ}
    (hB : ∀ w : ℂ, ‖f w‖ ≤ B * Real.exp (a * ‖w‖)) (w : ℂ) :
    ‖Complex.exp (-(a : ℂ) * w) • f (I * w)‖ ≤ B * Real.exp ((|a| + a) * ‖w‖) := by
  have hle : -a * w.re ≤ |a| * ‖w‖ := calc
    _ ≤ |(-a) * w.re| := le_abs_self _
    _ = |a| * |w.re| := by rw [abs_mul, abs_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_re_le_norm w) (abs_nonneg a)
  rw [norm_exp_smul_rotated]
  calc
    _ ≤ Real.exp (|a| * ‖w‖) * (B * Real.exp (a * ‖w‖)) := by
      have hb := hB (I * w)
      rw [norm_mul, Complex.norm_I, one_mul] at hb
      exact mul_le_mul (Real.exp_le_exp.mpr hle) hb (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

private theorem norm_twist_le_on_real {a B : ℝ} (hB : ∀ w : ℂ, ‖f w‖ ≤ B * Real.exp (a * ‖w‖))
    {x : ℝ} (hx : 0 ≤ x) : ‖Complex.exp (-(a : ℂ) * x) • f (I * x)‖ ≤ B := by
  have hb := hB (I * (x : ℂ))
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hx] at hb
  rw [norm_exp_smul_rotated, ofReal_re]
  calc
    _ ≤ Real.exp (-a * x) * (B * Real.exp (a * x)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = B := by rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- An entire function of exponential type bounded by `C` on the real axis is bounded by
`C exp(a Im z)` in the closed upper half-plane, provided it has radial growth at most
`B exp(a ‖z‖)`. -/
theorem norm_le_mul_exp_im_of_norm_le_exp {a B : ℝ} (hf : Differentiable ℂ f)
    (hB : ∀ w : ℂ, ‖f w‖ ≤ B * Real.exp (a * ‖w‖)) (hre : ∀ x : ℝ, ‖f x‖ ≤ C)
    (hz : 0 ≤ z.im) : ‖f z‖ ≤ C * Real.exp (a * z.im) := by
  let g : ℂ → E := fun w ↦ Complex.exp (-(a : ℂ) * w) • f (I * w)
  have hg : Differentiable ℂ g :=
    (differentiable_id.const_mul _).cexp.smul (hf.comp (differentiable_id.const_mul I))
  have hright := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := g)
    (C := C) (z := -I * z) hg.diffContOnCl
    ⟨1, by norm_num, |a| + a, Asymptotics.IsBigO.of_bound B
      (Filter.Eventually.of_forall fun w ↦ by
        simpa only [g, Real.rpow_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
          norm_twist_le_exp hB w)⟩
    ⟨B, eventually_map.mpr <| (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦
      norm_twist_le_on_real hB hx⟩
    (fun x ↦ by
      dsimp only [g]
      rw [norm_exp_smul_rotated, mul_I_re, ofReal_im, neg_zero, mul_zero, Real.exp_zero, one_mul,
        mul_left_comm, I_mul_I, mul_neg_one, ← ofReal_neg]
      exact hre (-x))
    (by simpa [neg_mul, mul_re] using hz)
  have hrot : I * (-I * z) = z := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have him : (-I * z).re = z.im := by simp [neg_mul, mul_re]
  dsimp only [g] at hright
  rw [norm_exp_smul_rotated, hrot, him] at hright
  rw [neg_mul, Real.exp_neg, mul_comm, ← div_eq_mul_inv] at hright
  exact (div_le_iff₀ (Real.exp_pos _)).mp hright

/-- An entire function with radial exponential growth at most `B exp(a ‖z‖)` and real-axis
bound `C` satisfies the uniform horizontal bound `C exp(a |Im z|)`. -/
theorem norm_le_mul_exp_abs_im_of_norm_le_exp {a B : ℝ} (hf : Differentiable ℂ f)
    (hB : ∀ w : ℂ, ‖f w‖ ≤ B * Real.exp (a * ‖w‖)) (hre : ∀ x : ℝ, ‖f x‖ ≤ C)
    (z : ℂ) : ‖f z‖ ≤ C * Real.exp (a * |z.im|) := by
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h]
    exact norm_le_mul_exp_im_of_norm_le_exp hf hB hre h
  · have hneg : Differentiable ℂ (fun w ↦ f (-w)) := hf.comp differentiable_neg
    have hgrowth (w : ℂ) : ‖f (-w)‖ ≤ B * Real.exp (a * ‖w‖) := by simpa using hB (-w)
    have hreal (x : ℝ) : ‖f (-(x : ℂ))‖ ≤ C := by exact_mod_cast hre (-x)
    simpa only [neg_neg, neg_im, abs_of_nonpos h] using
      norm_le_mul_exp_im_of_norm_le_exp hneg hgrowth hreal (z := -z) (by simpa using h)

/-- The sharp horizontal bound for an entire function bounded on the real axis whose radial
exponential growth has type at most `a`. -/
theorem norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp {a : ℝ} (hf : Differentiable ℂ f)
    (h : ∀ ε > 0, ∃ B : ℝ, ∀ w : ℂ, ‖f w‖ ≤ B * Real.exp ((a + ε) * ‖w‖))
    (hre : ∀ x : ℝ, ‖f x‖ ≤ C) (z : ℂ) :
    ‖f z‖ ≤ C * Real.exp (a * |z.im|) := by
  have hc : Continuous (fun ε : ℝ ↦ C * Real.exp ((a + ε) * |z.im|)) := by fun_prop
  have ht : Tendsto (fun ε : ℝ ↦ C * Real.exp ((a + ε) * |z.im|)) (𝓝[>] 0)
      (𝓝 (C * Real.exp (a * |z.im|))) := by
    simpa only [add_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨B, hB⟩ := h ε hε
  exact norm_le_mul_exp_abs_im_of_norm_le_exp hf hB hre z

/-- On the closed right half-plane `z log (1 + z)` has real part at least `-(π / 2) ‖z‖`, since
`log ‖1 + z‖ ≥ 0` and `|arg (1 + z)| ≤ π / 2` there. -/
private theorem neg_mul_norm_le_re_mul_log_one_add (hz : 0 ≤ z.re) :
    -(π / 2 * ‖z‖) ≤ (z * log (1 + z)).re := by
  have hre : 1 ≤ (1 + z).re := by simpa using hz
  have hlog : 0 ≤ z.re * (log (1 + z)).re := by
    rw [log_re]
    exact mul_nonneg hz (Real.log_nonneg (hre.trans (re_le_norm _)))
  have harg : |z.im * (log (1 + z)).im| ≤ π / 2 * ‖z‖ := by
    rw [abs_mul, log_im, mul_comm]
    exact mul_le_mul (abs_arg_le_pi_div_two_iff.2 (zero_le_one.trans hre)) (abs_im_le_norm z)
      (abs_nonneg _) (by positivity)
  rw [mul_re]
  linarith [le_abs_self (z.im * (log (1 + z)).im)]

/-- For `c > 0` the function `exp (-c x log (1 + x))` decays faster than every exponential as
`x → ∞`. -/
private theorem superpolynomialDecay_exp_neg_mul_mul_log_one_add {c : ℝ} (hc : 0 < c) :
    Asymptotics.SuperpolynomialDecay atTop Real.exp
      fun x : ℝ ↦ Real.exp (-c * (x * Real.log (1 + x))) := fun n ↦ by
  refine squeeze_zero' (.of_forall fun x ↦ by positivity) ?_ Real.tendsto_exp_neg_atTop_nhds_zero
  have hlog : ∀ᶠ x : ℝ in atTop, (n + 1 : ℝ) ≤ c * Real.log (1 + x) :=
    ((Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul_atTop
      hc).eventually_ge_atTop _
  filter_upwards [hlog, eventually_ge_atTop 0] with x hx hx0
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith [mul_le_mul_of_nonneg_left hx hx0]

/-- The closed right half-plane version of `eqOn_zero_of_norm_le_mul_exp_neg_mul_norm`, with
differentiability within the closed half-plane and the bound up to the boundary. -/
private theorem eqOn_zero_of_norm_le_mul_exp_neg_mul_norm_aux {K A : ℝ} (hA : 0 < A)
    (hd : DifferentiableOn ℂ f {z | 0 ≤ z.re})
    (hb : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ K * Real.exp (-A * ‖z‖)) : EqOn f 0 {z | 0 ≤ z.re} := by
  set c : ℝ := 2 * A / π with hc_def
  have hc : 0 < c := by positivity
  have hcA : c * (π / 2) = A := by
    rw [hc_def]
    field_simp
  have hK : 0 ≤ K := (norm_nonneg (f 0)).trans (by simpa using hb 0 (by simp))
  set g : ℂ → E := fun z ↦ cexp (-(c : ℂ) * (z * log (1 + z))) • f z
  have hnorm (z : ℂ) : ‖g z‖ = Real.exp (-c * (z * log (1 + z)).re) * ‖f z‖ := by
    rw [norm_smul, norm_exp, ← ofReal_neg, re_ofReal_mul]
  -- The factor has norm at most `exp (A ‖z‖)`, so `g` is bounded by `K`.
  have hgK (z : ℂ) (hz : 0 ≤ z.re) : ‖g z‖ ≤ K := by
    have hexp : Real.exp (-c * (z * log (1 + z)).re) ≤ Real.exp (A * ‖z‖) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (neg_mul_norm_le_re_mul_log_one_add hz) hc.le
      rw [← hcA]
      linarith
    calc ‖g z‖ ≤ Real.exp (A * ‖z‖) * (K * Real.exp (-A * ‖z‖)) := by
          rw [hnorm]
          exact mul_le_mul hexp (hb z hz) (norm_nonneg _) (Real.exp_pos _).le
      _ = K := by
          rw [mul_left_comm, ← Real.exp_add]
          simp
  have hgd : DifferentiableOn ℂ g {z | 0 ≤ z.re} := by
    refine DifferentiableOn.smul (DifferentiableOn.cexp ?_) hd
    refine (differentiableOn_id.mul (DifferentiableOn.clog (by fun_prop) fun z hz ↦ ?_)).const_mul _
    exact mem_slitPlane_iff.2 (.inl <| by simpa using add_pos_of_pos_of_nonneg one_pos hz)
  -- On the positive real axis `g` decays faster than every exponential.
  have hgre : Asymptotics.SuperpolynomialDecay atTop Real.exp fun x : ℝ ↦ ‖g x‖ := by
    refine Asymptotics.SuperpolynomialDecay.trans_eventuallyLE
      (.of_forall fun x ↦ (Real.exp_pos x).le) (Asymptotics.superpolynomialDecay_zero _ _)
      ((superpolynomialDecay_exp_neg_mul_mul_log_one_add hc).const_mul K)
      (.of_forall fun x ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have hre : ((x : ℂ) * log (1 + x)).re = x * Real.log (1 + x) := by
      rw [re_ofReal_mul, ← ofReal_one, ← ofReal_add]
      simp only [← ofReal_log (show 0 ≤ 1 + x by positivity), ofReal_re]
    have hfx : ‖f x‖ ≤ K := (hb x (by simpa using hx)).trans
      (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by
        rw [neg_mul]; exact neg_nonpos.2 (by positivity))))
    rw [hnorm, hre, mul_comm K]
    gcongr
  have hzero := _root_.PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay
    (f := g) (hgd.mono (by rw [closure_setOfPred_lt_re])).diffContOnCl
    ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound K (eventually_inf_principal.2 <|
      .of_forall fun z hz ↦ by simpa using hgK z (le_of_lt hz))⟩
    hgre ⟨K, fun x ↦ hgK _ (by simp)⟩
  exact fun z hz ↦ (smul_eq_zero.1 (hzero hz)).resolve_left (exp_ne_zero _)

/-- **Uniqueness for exponentially small functions on a half-plane.** If `f` is holomorphic on the
half-plane `a < Re z` and `‖f z‖ ≤ K exp (-A ‖z‖)` there with `A > 0`, then `f` vanishes there. No
continuity up to the boundary line is assumed. -/
theorem eqOn_zero_of_norm_le_mul_exp_neg_mul_norm {a K A : ℝ} (hA : 0 < A)
    (hd : DifferentiableOn ℂ f {z | a < z.re})
    (hb : ∀ z : ℂ, a < z.re → ‖f z‖ ≤ K * Real.exp (-A * ‖z‖)) : EqOn f 0 {z | a < z.re} := by
  intro z hz
  obtain ⟨b, hab, hbz⟩ := exists_between (show a < z.re from hz)
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb z hz)) (Real.exp_pos _)
  -- Translate by `b`, between `a` and `Re z`; this changes the bound by a constant factor.
  have hmaps (w : ℂ) (hw : 0 ≤ w.re) : a < (w + b).re := by
    rw [add_re, ofReal_re]
    linarith
  have h := eqOn_zero_of_norm_le_mul_exp_neg_mul_norm_aux (f := fun w ↦ f (w + b))
    (K := K * Real.exp (A * |b|)) hA
    (hd.comp (by fun_prop) hmaps) (fun w hw ↦ by
      have hnorm : ‖w‖ - |b| ≤ ‖w + b‖ := by
        simpa only [norm_neg, sub_neg_eq_add, norm_real, Real.norm_eq_abs] using
          norm_sub_norm_le w (-(b : ℂ))
      refine (hb _ (hmaps w hw)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hnorm hA.le])
  simpa using h (x := z - b) (by simpa using hbz.le)

end TauCeti.PhragmenLindelof
