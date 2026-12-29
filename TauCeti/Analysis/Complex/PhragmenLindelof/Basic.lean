/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The Phragmén–Lindelöf principle on half-planes

A function that is bounded on the open upper half-plane, holomorphic there and continuous up to
the real axis is bounded on the closed upper half-plane by any bound it satisfies on the real
axis. This is the rotation by `I` of Mathlib's right half-plane principle
`PhragmenLindelof.right_half_plane_of_bounded_on_real`, specialised to bounded functions.

It is the form of the maximum principle used for correlation functions that continue
analytically into the upper half-plane, such as those of ground states of C⋆-dynamics.

For functions of exponential type at most `a` the principle gives horizontal bounds. If `f` is
holomorphic on the upper half-plane, continuous up to the real axis, of exponential type at most
`a`, and `‖f x‖ ≤ C (1 + |x|) ^ N` on the real axis for a real number `N`, then

`‖f z‖ ≤ 2 ^ |N| C (1 + ‖z‖) ^ N exp (a Im z)`

on the closed upper half-plane. The exponent `N` is preserved, and may be negative. An entire
function satisfies this bound on the whole plane, with `|Im z|` in place of `Im z`. For `N = 0` this
is the bound `‖f z‖ ≤ C exp (a |Im z|)` for an entire function that is bounded on the real axis.

On the right half-plane, bounds for a function of exponential type on both axes combine: if
`‖f x‖ ≤ C exp (a x)` for real `x > 0` and `‖f (i y)‖ ≤ C exp (c |y|)` for real `y`, then
`‖f z‖ ≤ C exp (a Re z + c |Im z|)`. This is the principle in the two quadrants.

The file also proves the uniqueness statement behind Watson's lemma: a function holomorphic on a
half-plane `a < Re z` with `‖f z‖ ≤ K exp (-A ‖z‖)` there for some `A > 0` vanishes
(`TauCeti.PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_neg_mul_norm`). Multiplication by
`exp (-(2 A / π) z log (1 + z))`, of norm at most `exp (A ‖z‖)` on the right half-plane, leaves a
bounded function that decays faster than every exponential on the positive real axis, to which
Mathlib's `PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay` applies. The
bound `‖f z‖ ≤ K exp (τ Re z - δ |Im z|)` with `δ > 0` suffices too, for any real `τ`.

## Main results

* `TauCeti.PhragmenLindelof.upper_half_plane_of_isBounded`: the principle for bounded functions on
  the upper half-plane.
* `TauCeti.PhragmenLindelof.norm_le_mul_exp_im_of_norm_le_exp`: the horizontal bound on the upper
  half-plane for a function bounded on the real axis.
* `TauCeti.PhragmenLindelof.norm_le_mul_rpow_mul_exp_im_of_forall_pos_norm_le_exp`,
  `TauCeti.PhragmenLindelof.norm_le_mul_rpow_mul_exp_abs_im_of_forall_pos_norm_le_exp`: the
  horizontal bound for a function of exponential type with polynomial growth on the real axis, on
  the upper half-plane and for entire functions.
* `TauCeti.PhragmenLindelof.norm_le_mul_exp_abs_im_of_norm_le_exp`,
  `TauCeti.PhragmenLindelof.norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp`: the horizontal bound
  for entire functions bounded on the real axis.
* `TauCeti.PhragmenLindelof.norm_le_mul_exp_re_add_abs_im_of_norm_le_exp`: the bound on the right
  half-plane for a function of exponential type with exponential bounds on the positive real axis
  and on the imaginary axis.
* `TauCeti.PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_neg_mul_norm`: uniqueness for
  exponentially small functions on a half-plane.
* `TauCeti.PhragmenLindelof.eqOn_zero_of_norm_le_mul_exp_re_sub_abs_im`: uniqueness for functions on
  a half-plane that are exponentially small in the vertical direction.

## References

* A. I. Zayed, *Handbook of Function and Generalized Function Transformations*, CRC Press, 1996,
  Theorem 12.28, p. 253, for entire functions of exponential type with polynomial growth on the
  real axis.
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
    (hB : ∀ w : ℂ, 0 < w.im → ‖f w‖ ≤ B * Real.exp (a * ‖w‖)) {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.exp (-(a : ℂ) * w) • f (I * w)‖ ≤ B * Real.exp ((|a| + a) * ‖w‖) := by
  have hle : -a * w.re ≤ |a| * ‖w‖ := calc
    _ ≤ |(-a) * w.re| := le_abs_self _
    _ = |a| * |w.re| := by rw [abs_mul, abs_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_re_le_norm w) (abs_nonneg a)
  rw [norm_exp_smul_rotated]
  calc
    _ ≤ Real.exp (|a| * ‖w‖) * (B * Real.exp (a * ‖w‖)) := by
      have hb := hB (I * w) (by simpa using hw)
      rw [norm_mul, Complex.norm_I, one_mul] at hb
      exact mul_le_mul (Real.exp_le_exp.mpr hle) hb (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

private theorem norm_twist_le_on_real {a B : ℝ}
    (hB : ∀ w : ℂ, 0 < w.im → ‖f w‖ ≤ B * Real.exp (a * ‖w‖)) {x : ℝ} (hx : 0 < x) :
    ‖Complex.exp (-(a : ℂ) * x) • f (I * x)‖ ≤ B := by
  have hb := hB (I * (x : ℂ)) (by simpa using hx)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hx.le] at hb
  rw [norm_exp_smul_rotated, ofReal_re]
  calc
    _ ≤ Real.exp (-a * x) * (B * Real.exp (a * x)) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = B := by rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- If `f` is holomorphic on the open upper half-plane with `‖f w‖ ≤ B exp(a ‖w‖)` there,
continuous on its closure, and bounded by `C` on the real axis, then `‖f z‖ ≤ C exp(a Im z)` in the
closed upper half-plane. -/
theorem norm_le_mul_exp_im_of_norm_le_exp {a B : ℝ} (hf : DiffContOnCl ℂ f {z | 0 < z.im})
    (hB : ∀ w : ℂ, 0 < w.im → ‖f w‖ ≤ B * Real.exp (a * ‖w‖)) (hre : ∀ x : ℝ, ‖f x‖ ≤ C)
    (hz : 0 ≤ z.im) : ‖f z‖ ≤ C * Real.exp (a * z.im) := by
  let g : ℂ → E := fun w ↦ Complex.exp (-(a : ℂ) * w) • f (I * w)
  have hg : DiffContOnCl ℂ g {w | 0 < w.re} :=
    (differentiable_id.const_mul _).cexp.diffContOnCl.smul
      (hf.comp (differentiable_id.const_mul I).diffContOnCl fun w hw ↦ by simpa using hw)
  have hright := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := g)
    (C := C) (z := -I * z) hg
    ⟨1, by norm_num, |a| + a, Asymptotics.IsBigO.of_bound B
      (eventually_inf_principal.mpr <| .of_forall fun w hw ↦ by
        simpa only [g, Real.rpow_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
          norm_twist_le_exp hB hw)⟩
    ⟨B, eventually_map.mpr <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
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

/-- The horizontal bound in the closed upper half-plane for a function of exponential type at most
`a` that is bounded by `C` on the real axis. -/
private theorem norm_le_mul_exp_im_of_forall_pos_norm_le_exp {a : ℝ}
    (hf : DiffContOnCl ℂ f {z | 0 < z.im})
    (h : ∀ ε > 0, ∃ B : ℝ, ∀ w : ℂ, 0 < w.im → ‖f w‖ ≤ B * Real.exp ((a + ε) * ‖w‖))
    (hre : ∀ x : ℝ, ‖f x‖ ≤ C) (hz : 0 ≤ z.im) : ‖f z‖ ≤ C * Real.exp (a * z.im) := by
  have hc : Continuous (fun ε : ℝ ↦ C * Real.exp ((a + ε) * z.im)) := by fun_prop
  have ht : Tendsto (fun ε : ℝ ↦ C * Real.exp ((a + ε) * z.im)) (𝓝[>] 0)
      (𝓝 (C * Real.exp (a * z.im))) := by
    simpa only [add_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨B, hB⟩ := h ε hε
  exact norm_le_mul_exp_im_of_norm_le_exp hf hB hre hz

/-! ### Polynomial growth on the real axis

Division by the power `(1 - I z) ^ N`, holomorphic on the upper half-plane and of size comparable
to `(1 + ‖z‖) ^ N`, reduces polynomial growth on the real axis to boundedness. -/

/-- On the closed upper half-plane `1 - I z` has positive real part. -/
private theorem re_one_sub_I_mul_pos (hz : 0 ≤ z.im) : 0 < (1 - I * z).re := by
  simpa using add_pos_of_pos_of_nonneg one_pos hz

/-- On the closed upper half-plane the real powers of `‖1 - I z‖` and of `1 + ‖z‖` are comparable,
up to the factor `√2 ^ |p|`. -/
private theorem rpow_norm_one_sub_I_mul_bounds (hz : 0 ≤ z.im) (p : ℝ) :
    ‖1 - I * z‖ ^ p ≤ √2 ^ |p| * (1 + ‖z‖) ^ p ∧
      (1 + ‖z‖) ^ p ≤ √2 ^ |p| * ‖1 - I * z‖ ^ p := by
  have hpos : 0 < ‖1 - I * z‖ := (re_one_sub_I_mul_pos hz).trans_le (re_le_norm _)
  have hle : ‖1 - I * z‖ ≤ √2 * (1 + ‖z‖) := by
    have h : ‖1 - I * z‖ ≤ 1 + ‖z‖ := (norm_sub_le _ _).trans (by simp)
    exact h.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.2 one_le_two))
  have hge : 1 + ‖z‖ ≤ √2 * ‖1 - I * z‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt zero_le_two, Complex.sq_norm, normSq_apply]
    have hzz : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, normSq_apply]
    simp only [sub_re, one_re, I_mul_re, sub_im, one_im, I_mul_im]
    nlinarith [sq_nonneg (1 - ‖z‖)]
  exact ⟨Real.rpow_le_rpow_abs_mul_rpow hpos (by positivity) hle hge p,
    Real.rpow_le_rpow_abs_mul_rpow (by positivity) hpos hge hle p⟩

/-- On the closed upper half-plane a real power of `‖1 - I z‖` grows more slowly than every
exponential. -/
private theorem exists_rpow_norm_one_sub_I_mul_le (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, 0 ≤ M ∧ ∀ w : ℂ, 0 ≤ w.im → ‖1 - I * w‖ ^ p ≤ M * Real.exp (δ * ‖w‖) := by
  obtain ⟨M, hM₀, hM⟩ := exists_rpow_mul_exp_neg_mul_le (abs_nonneg p) hδ
  refine ⟨√2 ^ |p| * (M * Real.exp δ), by positivity, fun w hw ↦ ?_⟩
  have hMw := hM (1 + ‖w‖) (by positivity)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_add, mul_one,
    Real.exp_add, ← mul_assoc] at hMw
  calc ‖1 - I * w‖ ^ p ≤ √2 ^ |p| * (1 + ‖w‖) ^ p := (rpow_norm_one_sub_I_mul_bounds hw p).1
    _ ≤ √2 ^ |p| * (1 + ‖w‖) ^ |p| := by
        gcongr
        exacts [by simp, le_abs_self p]
    _ ≤ √2 ^ |p| * (M * Real.exp δ * Real.exp (δ * ‖w‖)) := by gcongr
    _ = √2 ^ |p| * (M * Real.exp δ) * Real.exp (δ * ‖w‖) := (mul_assoc _ _ _).symm

/-- **The Phragmén–Lindelöf principle with polynomial growth on the real axis.** Let `f` be
holomorphic on the open upper half-plane, of exponential type at most `a` there, and continuous on
its closure. If `‖f x‖ ≤ C (1 + |x|) ^ N` for real `x`, where `N` is any real number, then
`‖f z‖ ≤ 2 ^ |N| C (1 + ‖z‖) ^ N exp(a Im z)` in the closed upper half-plane. -/
theorem norm_le_mul_rpow_mul_exp_im_of_forall_pos_norm_le_exp {a N : ℝ}
    (hf : DiffContOnCl ℂ f {z | 0 < z.im})
    (h : ∀ ε > 0, ∃ B : ℝ, ∀ w : ℂ, 0 < w.im → ‖f w‖ ≤ B * Real.exp ((a + ε) * ‖w‖))
    (hre : ∀ x : ℝ, ‖f x‖ ≤ C * (1 + |x|) ^ N) (hz : 0 ≤ z.im) :
    ‖f z‖ ≤ 2 ^ |N| * C * (1 + ‖z‖) ^ N * Real.exp (a * z.im) := by
  set g : ℂ → E := fun w ↦ (1 - I * w) ^ ((-N : ℝ) : ℂ) • f w
  have hgnorm (w : ℂ) : ‖g w‖ = ‖1 - I * w‖ ^ (-N) * ‖f w‖ := by
    rw [norm_smul, norm_cpow_real]
  have hg : DiffContOnCl ℂ g {z | 0 < z.im} := by
    refine DiffContOnCl.smul (DifferentiableOn.diffContOnCl fun w hw ↦ ?_) hf
    rw [closure_setOfPred_lt_im] at hw
    exact (((differentiable_id.const_mul I).const_sub 1).differentiableAt.cpow_const
      (.inl (re_one_sub_I_mul_pos hw))).differentiableWithinAt
  have hgre (x : ℝ) : ‖g x‖ ≤ √2 ^ |N| * C := by
    have hx := (rpow_norm_one_sub_I_mul_bounds (z := x) (by simp) (-N)).1
    rw [abs_neg, norm_real, Real.norm_eq_abs] at hx
    calc ‖g x‖ ≤ √2 ^ |N| * (1 + |x|) ^ (-N) * (C * (1 + |x|) ^ N) := by
          rw [hgnorm]; gcongr; exact hre x
      _ = √2 ^ |N| * C * ((1 + |x|) ^ (-N) * (1 + |x|) ^ N) := by ring
      _ = √2 ^ |N| * C := by
          rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one]
  -- The factor grows more slowly than every exponential, so `g` has exponential type at most `a`.
  have hgz : ‖g z‖ ≤ √2 ^ |N| * C * Real.exp (a * z.im) := by
    refine norm_le_mul_exp_im_of_forall_pos_norm_le_exp hg (fun ε hε ↦ ?_) hgre hz
    obtain ⟨B, hB⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨M, hM₀, hM⟩ := exists_rpow_norm_one_sub_I_mul_le (-N) (half_pos hε)
    refine ⟨M * B, fun w hw ↦ ?_⟩
    calc ‖g w‖ ≤ M * Real.exp (ε / 2 * ‖w‖) * (B * Real.exp ((a + ε / 2) * ‖w‖)) := by
          rw [hgnorm]
          gcongr
          exacts [hM w hw.le, hB w hw]
      _ = M * B * Real.exp ((a + ε) * ‖w‖) := by
          rw [show (a + ε) * ‖w‖ = ε / 2 * ‖w‖ + (a + ε / 2) * ‖w‖ by ring, Real.exp_add]
          ring
  have hpos : 0 < ‖1 - I * z‖ := (re_one_sub_I_mul_pos hz).trans_le (re_le_norm _)
  calc ‖f z‖ = ‖1 - I * z‖ ^ N * ‖g z‖ := by
        rw [hgnorm, ← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ √2 ^ |N| * (1 + ‖z‖) ^ N * (√2 ^ |N| * C * Real.exp (a * z.im)) := by
        gcongr
        exact (rpow_norm_one_sub_I_mul_bounds hz N).1
    _ = (√2 ^ |N| * √2 ^ |N|) * C * (1 + ‖z‖) ^ N * Real.exp (a * z.im) := by ring
    _ = 2 ^ |N| * C * (1 + ‖z‖) ^ N * Real.exp (a * z.im) := by
        rw [← Real.mul_rpow (by positivity) (by positivity), Real.mul_self_sqrt zero_le_two]

/-- **Entire functions of exponential type with polynomial growth on the real axis.** Let `f` be
entire of exponential type at most `a`. If `‖f x‖ ≤ C (1 + |x|) ^ N` for real `x`, where `N` is any
real number, then `‖f z‖ ≤ 2 ^ |N| C (1 + ‖z‖) ^ N exp(a |Im z|)` for every `z`. -/
theorem norm_le_mul_rpow_mul_exp_abs_im_of_forall_pos_norm_le_exp {a N : ℝ}
    (hf : Differentiable ℂ f)
    (h : ∀ ε > 0, ∃ B : ℝ, ∀ w : ℂ, ‖f w‖ ≤ B * Real.exp ((a + ε) * ‖w‖))
    (hre : ∀ x : ℝ, ‖f x‖ ≤ C * (1 + |x|) ^ N) (z : ℂ) :
    ‖f z‖ ≤ 2 ^ |N| * C * (1 + ‖z‖) ^ N * Real.exp (a * |z.im|) := by
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]
    exact norm_le_mul_rpow_mul_exp_im_of_forall_pos_norm_le_exp hf.diffContOnCl
      (fun ε hε ↦ (h ε hε).imp fun B hB w _ ↦ hB w) hre hz
  · -- Reflect the lower half-plane onto the upper one.
    simpa only [neg_neg, neg_im, norm_neg, abs_of_nonpos hz] using
      norm_le_mul_rpow_mul_exp_im_of_forall_pos_norm_le_exp (f := fun w ↦ f (-w)) (z := -z)
        (hf.comp differentiable_neg).diffContOnCl
        (fun ε hε ↦ (h ε hε).imp fun B hB w _ ↦ by simpa only [norm_neg] using hB (-w))
        (fun x ↦ by simpa only [ofReal_neg, abs_neg] using hre (-x)) (by simpa using hz)

/-- The sharp horizontal bound for an entire function bounded on the real axis whose radial
exponential growth has type at most `a`. -/
theorem norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp {a : ℝ} (hf : Differentiable ℂ f)
    (h : ∀ ε > 0, ∃ B : ℝ, ∀ w : ℂ, ‖f w‖ ≤ B * Real.exp ((a + ε) * ‖w‖))
    (hre : ∀ x : ℝ, ‖f x‖ ≤ C) (z : ℂ) :
    ‖f z‖ ≤ C * Real.exp (a * |z.im|) := by
  simpa using norm_le_mul_rpow_mul_exp_abs_im_of_forall_pos_norm_le_exp (N := 0) hf h
    (by simpa using hre) z

/-- An entire function with radial exponential growth at most `B exp(a ‖z‖)` and real-axis
bound `C` satisfies the uniform horizontal bound `C exp(a |Im z|)`. -/
theorem norm_le_mul_exp_abs_im_of_norm_le_exp {a B : ℝ} (hf : Differentiable ℂ f)
    (hB : ∀ w : ℂ, ‖f w‖ ≤ B * Real.exp (a * ‖w‖)) (hre : ∀ x : ℝ, ‖f x‖ ≤ C)
    (z : ℂ) : ‖f z‖ ≤ C * Real.exp (a * |z.im|) := by
  have hB₀ : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0)
  refine norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp hf (fun ε hε ↦ ⟨B, fun w ↦ ?_⟩) hre z
  refine (hB w).trans ?_
  gcongr
  exact le_add_of_nonneg_right hε.le

/-! ### Exponential bounds on the right half-plane -/

private theorem norm_exp_mul_smul (a b : ℝ) (w : ℂ) (v : E) :
    ‖Complex.exp ((-a + b * I) * w) • v‖ = Real.exp (-(a * w.re + b * w.im)) * ‖v‖ := by
  rw [norm_smul, Complex.norm_exp]
  congr 2
  simp [mul_re]
  ring

private theorem norm_exp_mul_smul_le_iff {a b : ℝ} {w : ℂ} {v : E} :
    ‖Complex.exp ((-a + b * I) * w) • v‖ ≤ C ↔ ‖v‖ ≤ C * Real.exp (a * w.re + b * w.im) := by
  rw [norm_exp_mul_smul, Real.exp_neg, inv_mul_le_iff₀' (Real.exp_pos _)]

private theorem isBigO_exp_mul_smul {τ B : ℝ} {s : Set ℂ}
    (hB : ∀ w ∈ s, ‖f w‖ ≤ B * Real.exp (τ * ‖w‖)) (a b : ℝ) :
    (fun w ↦ Complex.exp ((-a + b * I) * w) • f w) =O[Bornology.cobounded ℂ ⊓ 𝓟 s]
      fun w ↦ Real.exp ((|a| + |b| + τ) * ‖w‖ ^ (1 : ℝ)) := by
  refine .of_bound B (eventually_inf_principal.2 <| .of_forall fun w hw ↦ ?_)
  have ha : -(a * w.re) ≤ |a| * ‖w‖ := (neg_le_abs _).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_le_norm w) (abs_nonneg a)
  have hb : -(b * w.im) ≤ |b| * ‖w‖ := (neg_le_abs _).trans <| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_im_le_norm w) (abs_nonneg b)
  rw [norm_exp_mul_smul, Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-(a * w.re + b * w.im)) * ‖f w‖
      ≤ Real.exp ((|a| + |b|) * ‖w‖) * (B * Real.exp (τ * ‖w‖)) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hB w hw) (norm_nonneg _) (Real.exp_pos _).le
    _ = B * Real.exp ((|a| + |b| + τ) * ‖w‖) := by
        rw [mul_left_comm, ← Real.exp_add, ← add_mul]

/-- **Exponential bound on the right half-plane.** Let `f` be holomorphic on the open right
half-plane, continuous on its closure and of exponential type. If `‖f x‖ ≤ C exp (a x)` on the
positive real axis and `‖f (i y)‖ ≤ C exp (c |y|)` on the imaginary axis, then
`‖f z‖ ≤ C exp (a Re z + c |Im z|)` on the closed right half-plane. -/
theorem norm_le_mul_exp_re_add_abs_im_of_norm_le_exp {τ B a c : ℝ}
    (hf : DiffContOnCl ℂ f {z | 0 < z.re})
    (hB : ∀ z : ℂ, 0 < z.re → ‖f z‖ ≤ B * Real.exp (τ * ‖z‖))
    (hre : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ C * Real.exp (a * x))
    (him : ∀ y : ℝ, ‖f (y * I)‖ ≤ C * Real.exp (c * |y|)) (hz : 0 ≤ z.re) :
    ‖f z‖ ≤ C * Real.exp (a * z.re + c * |z.im|) := by
  have hd (b : ℝ) : DiffContOnCl ℂ (fun w ↦ Complex.exp ((-a + b * I) * w) • f w) {z | 0 < z.re} :=
    (differentiable_id.const_mul _).cexp.diffContOnCl.smul hf
  have hreal (b x : ℝ) (hx : 0 ≤ x) : ‖Complex.exp ((-a + b * I) * x) • f x‖ ≤ C := by
    rw [norm_exp_mul_smul_le_iff]
    rcases hx.eq_or_lt with rfl | hx
    · simpa using him 0
    · simpa using hre x hx
  have himag (b y : ℝ) (hy : b * y = c * |y|) :
      ‖Complex.exp ((-a + b * I) * (y * I)) • f (y * I)‖ ≤ C :=
    norm_exp_mul_smul_le_iff.2 (by simpa [hy] using him y)
  -- Bound the twisted function with `b = ± c`, according to the sign of `Im z`.
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h, ← norm_exp_mul_smul_le_iff]
    exact _root_.PhragmenLindelof.quadrant_I ((hd c).mono fun w hw ↦ hw.1)
      ⟨1, one_lt_two, _, isBigO_exp_mul_smul (fun w hw ↦ hB w (mem_reProdIm.1 hw).1) a c⟩
      (hreal c) (fun y hy ↦ himag c y (by rw [abs_of_nonneg hy])) hz h
  · rw [abs_of_nonpos h, ← neg_mul_comm, ← norm_exp_mul_smul_le_iff]
    exact _root_.PhragmenLindelof.quadrant_IV ((hd (-c)).mono fun w hw ↦ hw.1)
      ⟨1, one_lt_two, _, isBigO_exp_mul_smul (fun w hw ↦ hB w (mem_reProdIm.1 hw).1) a (-c)⟩
      (hreal (-c)) (fun y hy ↦ himag (-c) y (by rw [abs_of_nonpos hy, neg_mul_comm])) hz h

/-! ### Uniqueness for exponentially small functions -/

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

/-- **Uniqueness for functions exponentially small in the vertical direction.** If `f` is
holomorphic on the half-plane `a < Re z` and `‖f z‖ ≤ K exp (τ Re z - δ |Im z|)` there with `δ > 0`,
then `f` vanishes there. The number `τ` may have any sign, so `f` may grow exponentially in the
horizontal direction. -/
theorem eqOn_zero_of_norm_le_mul_exp_re_sub_abs_im {a K τ δ : ℝ} (hδ : 0 < δ)
    (hd : DifferentiableOn ℂ f {z | a < z.re})
    (hb : ∀ z : ℂ, a < z.re → ‖f z‖ ≤ K * Real.exp (τ * z.re - δ * |z.im|)) :
    EqOn f 0 {z | a < z.re} := by
  -- Multiplied by `exp (-(τ + δ) z)`, the function is exponentially small in every direction.
  have h0 : EqOn (fun w ↦ Complex.exp (-((τ + δ : ℝ) : ℂ) * w) • f w) 0 {w | a < w.re} := by
    refine eqOn_zero_of_norm_le_mul_exp_neg_mul_norm hδ (K := K * Real.exp (2 * δ * |a|))
      (DifferentiableOn.smul (by fun_prop) hd) fun w hw ↦ ?_
    have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb w hw)) (Real.exp_pos _)
    have hre : |w.re| ≤ w.re + 2 * |a| :=
      abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [abs_nonneg a]⟩
    have hnorm : ‖w‖ ≤ w.re + 2 * |a| + |w.im| :=
      (norm_le_abs_re_add_abs_im w).trans (by gcongr)
    have hexp : Real.exp (-(τ + δ) * w.re) * Real.exp (τ * w.re - δ * |w.im|) ≤
        Real.exp (2 * δ * |a|) * Real.exp (-δ * ‖w‖) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hnorm hδ.le]
    calc ‖Complex.exp (-((τ + δ : ℝ) : ℂ) * w) • f w‖
        = Real.exp (-(τ + δ) * w.re) * ‖f w‖ := by
          rw [norm_smul, norm_exp, ← ofReal_neg, re_ofReal_mul]
      _ ≤ Real.exp (-(τ + δ) * w.re) * (K * Real.exp (τ * w.re - δ * |w.im|)) := by
          gcongr
          exact hb w hw
      _ = K * (Real.exp (-(τ + δ) * w.re) * Real.exp (τ * w.re - δ * |w.im|)) := by ring
      _ ≤ K * (Real.exp (2 * δ * |a|) * Real.exp (-δ * ‖w‖)) := by gcongr
      _ = K * Real.exp (2 * δ * |a|) * Real.exp (-δ * ‖w‖) := by ring
  exact fun w hw ↦ (smul_eq_zero.1 (h0 hw)).resolve_left (exp_ne_zero _)

end TauCeti.PhragmenLindelof
