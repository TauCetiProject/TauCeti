/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Orthogonality of a function on the line and its derivative

Let `f : ℝ → F` be differentiable and square integrable, with values in a real inner product space.
If `⟪f, f'⟫` is integrable on the line, then `2 ⟪f, f'⟫` is the integrable derivative of the
integrable function `‖f‖²`, so its integral vanishes. This applies when `f'` is also square
integrable, and then the `L²` norm of `f' - a f`, for a real number `a`, is given by Pythagoras'
theorem. This is the energy of `f` for the first-order operators
with constant coefficients to which scale-invariant operators reduce in logarithmic coordinates.

## Main results

* `MeasureTheory.MemLp.deriv_of_integrable_inner_deriv_deriv` gives square integrability of
  the derivative when the pairing with the second derivative is integrable.
* `MeasureTheory.integral_inner_self_deriv_eq_zero`: `∫ ⟪f, f'⟫ = 0` for `f` square integrable.
* `MeasureTheory.integral_norm_deriv_sub_smul_sq`: `∫ ‖f' - a f‖² = ∫ ‖f'‖² + a² ∫ ‖f‖²` for `f`
  and `f'` square integrable.
-/

public section

open scoped RealInnerProductSpace

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : ℝ → F}

/-- A differentiable function on the line that is square integrable is orthogonal to its derivative:
`∫ ⟪f, f'⟫ = 0`. The derivative need not be square integrable; if `⟪f, f'⟫` is not integrable, the
statement holds because its Bochner integral is zero by convention. -/
theorem integral_inner_self_deriv_eq_zero (hd : Differentiable ℝ f) (hf : MemLp f 2) :
    ∫ t, ⟪f t, deriv f t⟫ = 0 := by
  by_cases hi : Integrable fun t ↦ ⟪f t, deriv f t⟫
  swap
  · exact integral_undef hi
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t ↦ (hd t).hasDerivAt.norm_sq) (hi.const_mul 2)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
  rwa [integral_const_mul, mul_eq_zero_iff_left two_ne_zero] at h

/-- For a differentiable function `f` on the line that is square integrable together with its
derivative, and a real number `a`, `∫ ‖f' - a f‖² = ∫ ‖f'‖² + a² ∫ ‖f‖²`. -/
theorem integral_norm_deriv_sub_smul_sq (hd : Differentiable ℝ f) (hf : MemLp f 2)
    (hf' : MemLp (deriv f) 2) (a : ℝ) :
    ∫ t, ‖deriv f t - a • f t‖ ^ 2 = (∫ t, ‖deriv f t‖ ^ 2) + a ^ 2 * ∫ t, ‖f t‖ ^ 2 := by
  have h1 : Integrable fun t ↦ ‖f t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h2 : Integrable fun t ↦ ‖deriv f t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf'.aestronglyMeasurable).1 hf'
  have h3 : Integrable fun t ↦ ⟪f t, deriv f t⟫ := hf.integrable_inner hf'
  have h (t : ℝ) : ‖deriv f t - a • f t‖ ^ 2 =
      ‖deriv f t‖ ^ 2 + a ^ 2 * ‖f t‖ ^ 2 - 2 * a * ⟪f t, deriv f t⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [h]
  rw [integral_sub (f := fun t ↦ ‖deriv f t‖ ^ 2 + a ^ 2 * ‖f t‖ ^ 2) (h2.add (h1.const_mul _))
    (h3.const_mul _), integral_add h2 (h1.const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_self_deriv_eq_zero hd hf, mul_zero, sub_zero]

open Filter Set in
/-- Symmetric intervals exhausting the line on which the boundary term from integrating
`⟪f, f''⟫` by parts is bounded above. -/
private theorem exists_inner_deriv_sub_le (hd : Differentiable ℝ f) (hf : MemLp f 2) (a : ℝ) :
    ∃ b ≥ a, ⟪f b, deriv f b⟫ - ⟪f (-b), deriv f (-b)⟫ ≤ 1 := by
  let g (x : ℝ) := ‖f x‖ ^ 2 + ‖f (-x)‖ ^ 2
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg : Integrable g := hi.add hi.comp_neg
  -- Some point beyond a + 1 has small mass, since the tail has infinite measure.
  obtain ⟨y, hy, hgy⟩ : ∃ y > a + 1, g y < 1 := by
    by_contra! h
    have hc : IntegrableOn (fun _ ↦ (1 : ℝ)) (Ioi (a + 1)) := by
      refine hg.integrableOn.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simpa using h x hx
    simp [integrableOn_const_iff, Real.volume_Ioi] at hc
  have dg (x : ℝ) := ((hd x).hasDerivAt.norm_sq).add
    (((hd (-x)).hasDerivAt.norm_sq).comp x (hasDerivAt_neg x))
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (dg x).continuousAt
  obtain ⟨b, hb, he⟩ := exists_hasDerivAt_eq_slope g _ (show a < y by linarith)
    cg.continuousOn (fun x _ ↦ dg x)
  refine ⟨b, hb.1.le, ?_⟩
  have hga : 0 ≤ g a := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs : (g y - g a) / (y - a) ≤ 1 := (div_le_iff₀ (by linarith : 0 < y - a)).mpr (by linarith)
  linarith

open Filter in
/-- The derivative of a square-integrable path is square integrable if the pairing of the
path with its second derivative is integrable. In particular this applies to solutions of
`f'' = V f` for bounded coefficients. -/
theorem MemLp.deriv_of_integrable_inner_deriv_deriv (hf : MemLp f 2)
    (hd : Differentiable ℝ f) (hdd : Differentiable ℝ (deriv f))
    (hi : Integrable fun x ↦ ⟪f x, deriv (deriv f) x⟫) : MemLp (deriv f) 2 := by
  choose b hb hboundary using exists_inner_deriv_sub_le hd hf
  have ht : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  let q (x : ℝ) := ⟪f x, deriv (deriv f) x⟫
  have hc : Continuous (fun x ↦ ‖deriv f x‖ ^ 2) := hdd.continuous.norm.pow 2
  rw [memLp_two_iff_integrable_sq_norm hdd.continuous.aestronglyMeasurable]
  refine integrable_of_intervalIntegral_norm_bounded (1 + ∫ x, ‖q x‖)
    (fun _ ↦ hc.integrableOn_Ioc) (tendsto_neg_atTop_atBot.comp ht) ht ?_
  refine Eventually.of_forall fun a ↦ ?_
  have hder (x : ℝ) : HasDerivAt (fun t ↦ ⟪f t, deriv f t⟫)
      (q x + ‖deriv f x‖ ^ 2) x := by
    rw [← real_inner_self_eq_norm_sq]
    exact (hd x).hasDerivAt.inner ℝ (hdd x).hasDerivAt
  have hq : IntervalIntegrable q volume (-(b a)) (b a) := hi.intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x)
    (hq.add (hc.intervalIntegrable _ _))
  rw [intervalIntegral.integral_add hq (hc.intervalIntegrable _ _)] at he
  have hbound : ‖∫ x in -(b a)..b a, q x‖ ≤ ∫ x, ‖q x‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_le_integral hi.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
  simp only [Function.comp_apply, norm_pow, norm_norm]
  rw [Real.norm_eq_abs] at hbound
  linarith [(abs_le.mp hbound).1, hboundary a]

end MeasureTheory
