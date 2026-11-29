/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# The Phragmén–Lindelöf principle on the upper half-plane

A function that is bounded on the open upper half-plane, holomorphic there and continuous up to
the real axis is bounded on the closed upper half-plane by any bound it satisfies on the real
axis. This is the rotation by `I` of Mathlib's right half-plane principle
`PhragmenLindelof.right_half_plane_of_bounded_on_real`, specialised to bounded functions.

It is the form of the maximum principle used for correlation functions that continue
analytically into the upper half-plane, such as those of ground states of C⋆-dynamics.
-/

public section

open Complex Filter Set
open scoped Topology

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
  rw [show g (-I * z) = Complex.exp (-(a : ℂ) * (-I * z)) • f (I * (-I * z)) from rfl,
    norm_exp_smul_rotated, hrot, him] at hright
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

end TauCeti.PhragmenLindelof
