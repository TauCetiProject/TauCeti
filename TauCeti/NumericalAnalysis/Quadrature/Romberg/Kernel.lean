/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Peano kernels of Romberg integration

The error of a Romberg entry is the integral of a derivative of the integrand against a kernel.
Measured in units of the coarsest mesh width that enters the entry, the kernel of column `k` is a
function `TauCeti.rombergKernel k : ℝ → ℝ` of period one. Column `0` is the trapezoidal rule, with
kernel `{u} (1 - {u}) / 2`. One step of the extrapolation halves the mesh and combines two entries,
so that, after two integrations by parts, the kernels satisfy

`K_{k+1}''(u) = (K_k(2 u) - K_k(u)) / (4 ^ (k + 1) - 1)`, `K_{k+1}(0) = K_{k+1}'(0) = 0`,

and this recursion is taken as the definition.

The kernels do not change sign: each is even, periodic, zero at the integers and nondecreasing on
`[0, 1/2]`. In the induction, `φ = K_k` nondecreasing on `[0, 1/2]` and symmetric about `1/2`
makes `φ(2 u) - φ(u)` nonnegative on `[0, 1/3]` and nonpositive on `[1/3, 1/2]`. So `K_{k+1}'`
first increases and then decreases on `[0, 1/2]`; it vanishes at both ends, hence it is
nonnegative there.

## Main definitions

* `TauCeti.rombergKernel k`: the kernel of column `k`, normalized to period one.

## Main statements

* `TauCeti.hasDerivAt_rombergKernel_succ` and `TauCeti.hasDerivAt_deriv_rombergKernel_succ`: the
  first two derivatives of `rombergKernel (k + 1)`.
* `TauCeti.rombergKernel_nonneg`: the kernels are nonnegative.
* `TauCeti.monotoneOn_rombergKernel`: they are nondecreasing on `[0, 1/2]`.

## References

* H. Brass and K. Petras, *Quadrature Theory*, AMS, 2011, Theorem 7.6.5, for the error of the
  Romberg rules, which rests on the constant sign of their Peano kernels.
-/

open Set MeasureTheory

namespace TauCeti

/-! ### The shape preserved by the recursion -/

/-- The properties of the kernel of one column that give the same properties of the next. -/
private structure IsKernelShape (φ : ℝ → ℝ) : Prop where
  continuous : Continuous φ
  periodic : Function.Periodic φ 1
  even : Function.Even φ
  map_zero : φ 0 = 0
  monotoneOn : MonotoneOn φ (Icc 0 (1 / 2))

namespace IsKernelShape

variable {φ : ℝ → ℝ} (hφ : IsKernelShape φ)

include hφ

private theorem map_one_sub (u : ℝ) : φ (1 - u) = φ u := by
  rw [hφ.periodic.sub_eq', hφ.even]

private theorem nonneg (u : ℝ) : 0 ≤ φ u := by
  have key {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (1 / 2)) : 0 ≤ φ v :=
    hφ.map_zero ▸ hφ.monotoneOn (left_mem_Icc.2 (by norm_num)) hv hv.1
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  rw [← hφ.periodic.apply_fract u]
  rcases le_total (Int.fract u) (1 / 2) with h | h
  · exact key ⟨h0, h⟩
  · rw [← hφ.map_one_sub]
    exact key ⟨by linarith, by linarith⟩

private theorem continuous_sub : Continuous fun u ↦ φ (2 * u) - φ u := by
  have := hφ.continuous
  fun_prop

private theorem periodic_sub : Function.Periodic (fun u ↦ φ (2 * u) - φ u) 1 := fun u ↦ by
  have h := hφ.periodic.nat_mul 2 (2 * u)
  simp only [Nat.cast_ofNat] at h
  simp only [mul_add, hφ.periodic u, h]

private theorem even_sub : Function.Even fun u ↦ φ (2 * u) - φ u := fun u ↦ by
  simp only [mul_neg, hφ.even _]

private theorem sub_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 3)) : 0 ≤ φ (2 * u) - φ u := by
  obtain ⟨h0, h3⟩ := hu
  rw [_root_.sub_nonneg]
  rcases le_total u (1 / 4) with h4 | h4
  · exact hφ.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · rw [← hφ.map_one_sub (2 * u)]
    exact hφ.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

private theorem sub_nonpos {u : ℝ} (hu : u ∈ Icc (1 / 3 : ℝ) (1 / 2)) :
    φ (2 * u) - φ u ≤ 0 := by
  obtain ⟨h3, h2⟩ := hu
  rw [_root_.sub_nonpos, ← hφ.map_one_sub (2 * u)]
  exact hφ.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h2⟩ (by linarith)

/-- The primitive of `φ (2 u) - φ u` has mean-zero integrand over a period, so it is periodic. -/
private theorem periodic_integral_sub :
    Function.Periodic (fun u ↦ ∫ v in (0 : ℝ)..u, (φ (2 * v) - φ v)) 1 := by
  have hzero : ∫ v in (0 : ℝ)..1, (φ (2 * v) - φ v) = 0 := by
    have hc := hφ.continuous
    have h2 : ∫ v in (0 : ℝ)..2, φ v = 2 * ∫ v in (0 : ℝ)..1, φ v := by
      simpa using hφ.periodic.intervalIntegral_add_zsmul_eq 2 0 fun a b ↦ hc.intervalIntegrable a b
    have hc2 : Continuous fun v ↦ φ (2 * v) := by fun_prop
    rw [intervalIntegral.integral_sub (hc2.intervalIntegrable 0 1) (hc.intervalIntegrable 0 1),
      intervalIntegral.integral_comp_mul_left φ two_ne_zero, mul_zero, mul_one, h2, smul_eq_mul]
    ring
  intro u
  have h := hφ.periodic_sub.intervalIntegral_add_eq_add 0 u
    fun a b ↦ hφ.continuous_sub.intervalIntegrable a b
  simpa only [zero_add, hzero, add_zero] using h

private theorem odd_integral_sub :
    Function.Odd fun u ↦ ∫ v in (0 : ℝ)..u, (φ (2 * v) - φ v) := fun u ↦
  intervalIntegral.integral_zero_neg_of_even (Filter.Eventually.of_forall fun v ↦ hφ.even_sub v) u

private theorem continuous_integral_sub :
    Continuous fun u ↦ ∫ v in (0 : ℝ)..u, (φ (2 * v) - φ v) :=
  intervalIntegral.continuous_primitive (fun a b ↦ hφ.continuous_sub.intervalIntegrable a b) 0

private theorem integral_sub_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ ∫ v in (0 : ℝ)..u, (φ (2 * v) - φ v) := by
  rcases le_total u (1 / 3) with h3 | h3
  · exact intervalIntegral.integral_nonneg hu.1 fun v hv ↦ hφ.sub_nonneg ⟨hv.1, hv.2.trans h3⟩
  -- The primitive is odd and periodic, so it vanishes at `1/2`.
  have hhalf : ∫ v in (0 : ℝ)..(1 / 2), (φ (2 * v) - φ v) = 0 := by
    have hper := hφ.periodic_integral_sub (-(1 / 2))
    have hodd := hφ.odd_integral_sub (1 / 2)
    beta_reduce at hper hodd
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, hodd] at hper
    linarith
  have hneg : ∫ v in u..(1 / 2), (φ (2 * v) - φ v) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hu.2 fun v hv ↦
      neg_nonneg.2 (hφ.sub_nonpos ⟨h3.trans hv.1, hv.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hφ.continuous_sub.intervalIntegrable 0 u) (hφ.continuous_sub.intervalIntegrable u _)] at hhalf
  linarith

/-- Up to a nonnegative factor, the recursion for the Romberg kernels preserves their shape. -/
private theorem integral_integral_sub {c : ℝ} (hc : 0 ≤ c) :
    IsKernelShape fun u ↦ c * ∫ w in (0 : ℝ)..u, ∫ v in (0 : ℝ)..w, (φ (2 * v) - φ v) := by
  have hD := hφ.continuous_integral_sub
  have hint (a b : ℝ) := hD.intervalIntegrable (μ := volume) a b
  refine ⟨continuous_const.mul (intervalIntegral.continuous_primitive hint 0), fun u ↦ ?_,
    fun u ↦ ?_, by simp, fun u hu w hw huw ↦ mul_le_mul_of_nonneg_left ?_ hc⟩
  · -- An odd function of period one has integral zero over every period.
    have h := hφ.periodic_integral_sub.intervalIntegral_add_eq 0 (-(1 / 2))
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, intervalIntegral.integral_eq_zero_of_odd
      (Filter.Eventually.of_forall fun v ↦ hφ.odd_integral_sub v)] at h
    simp only [hφ.periodic_integral_sub.intervalIntegral_add_eq_add 0 u hint, h, add_zero]
  · have h := intervalIntegral.integral_comp_neg (a := 0) (b := u)
      fun w ↦ ∫ v in (0 : ℝ)..w, (φ (2 * v) - φ v)
    simp only [hφ.odd_integral_sub _, intervalIntegral.integral_neg, neg_zero] at h
    rw [intervalIntegral.integral_symm, ← h, neg_neg]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u w)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg huw fun v hv ↦
      hφ.integral_sub_nonneg ⟨hu.1.trans hv.1, hv.2.trans hw.2⟩)

end IsKernelShape

private theorem isKernelShape_fract :
    IsKernelShape fun u ↦ Int.fract u * (1 - Int.fract u) / 2 where
  continuous := by
    exact (show ContinuousOn (fun x : ℝ ↦ x * (1 - x) / 2) (Icc 0 1) by fun_prop).comp_fract''
      (by norm_num)
  periodic u := by simp only [Int.fract_add_one]
  even u := by
    rcases eq_or_ne (Int.fract u) 0 with h | h
    · simp only [h, Int.fract_neg_eq_zero.2 h]
    · simp only [Int.fract_neg h]
      ring
  map_zero := by simp
  monotoneOn u hu v hv huv := by
    have hfract {w : ℝ} (hw : w ∈ Icc (0 : ℝ) (1 / 2)) : Int.fract w = w :=
      Int.fract_eq_self.2 ⟨hw.1, hw.2.trans_lt (by norm_num)⟩
    simp only [hfract hu, hfract hv]
    nlinarith [hu.2, hv.2]

/-! ### The kernels -/

public section

/-- The **Romberg kernel** of column `k`, normalized to period one: `K_0(u) = {u} (1 - {u}) / 2` is
the kernel of the trapezoidal rule on the unit mesh, and `K_{k+1}` is the solution of
`(4 ^ (k + 1) - 1) K_{k+1}''(u) = K_k(2 u) - K_k(u)` with `K_{k+1}(0) = K_{k+1}'(0) = 0`. -/
noncomputable def rombergKernel : ℕ → ℝ → ℝ
  | 0, u => Int.fract u * (1 - Int.fract u) / 2
  | k + 1, u => (4 ^ (k + 1) - 1)⁻¹ *
      ∫ w in (0 : ℝ)..u, ∫ v in (0 : ℝ)..w, (rombergKernel k (2 * v) - rombergKernel k v)

/-- The kernel of the trapezoidal rule. -/
theorem rombergKernel_zero (u : ℝ) :
    rombergKernel 0 u = Int.fract u * (1 - Int.fract u) / 2 := by
  rw [rombergKernel]

/-- The kernel of column `k + 1` as an iterated integral of the kernel of column `k`. -/
theorem rombergKernel_succ (k : ℕ) (u : ℝ) :
    rombergKernel (k + 1) u = (4 ^ (k + 1) - 1)⁻¹ *
      ∫ w in (0 : ℝ)..u, ∫ v in (0 : ℝ)..w, (rombergKernel k (2 * v) - rombergKernel k v) := by
  rw [rombergKernel]

private theorem isKernelShape_rombergKernel (k : ℕ) : IsKernelShape (rombergKernel k) := by
  induction k with
  | zero => simpa only [← rombergKernel_zero] using isKernelShape_fract
  | succ k ih =>
    have hc : (0 : ℝ) ≤ (4 ^ (k + 1) - 1)⁻¹ :=
      inv_nonneg.2 (_root_.sub_nonneg.2 (one_le_pow₀ (by norm_num)))
    simpa only [← rombergKernel_succ] using ih.integral_integral_sub hc

/-- The Romberg kernels are continuous. -/
@[fun_prop]
theorem continuous_rombergKernel (k : ℕ) : Continuous (rombergKernel k) :=
  (isKernelShape_rombergKernel k).continuous

/-- The Romberg kernels have period one. -/
theorem periodic_rombergKernel (k : ℕ) : Function.Periodic (rombergKernel k) 1 :=
  (isKernelShape_rombergKernel k).periodic

/-- The Romberg kernels are even. -/
theorem even_rombergKernel (k : ℕ) : Function.Even (rombergKernel k) :=
  (isKernelShape_rombergKernel k).even

/-- The Romberg kernels vanish at the integers. -/
@[simp]
theorem rombergKernel_intCast (k : ℕ) (n : ℤ) : rombergKernel k n = 0 := by
  have h := (periodic_rombergKernel k).int_mul n 0
  rwa [zero_add, mul_one, (isKernelShape_rombergKernel k).map_zero] at h

/-- The Romberg kernels vanish at the origin. -/
@[simp]
theorem rombergKernel_apply_zero (k : ℕ) : rombergKernel k 0 = 0 :=
  (isKernelShape_rombergKernel k).map_zero

/-- **The Romberg kernels do not change sign**: they are nonnegative. -/
theorem rombergKernel_nonneg (k : ℕ) (u : ℝ) : 0 ≤ rombergKernel k u :=
  (isKernelShape_rombergKernel k).nonneg u

/-- The Romberg kernels are nondecreasing on `[0, 1/2]`. -/
theorem monotoneOn_rombergKernel (k : ℕ) : MonotoneOn (rombergKernel k) (Icc 0 (1 / 2)) :=
  (isKernelShape_rombergKernel k).monotoneOn

/-- The first derivative of the kernel of column `k + 1`. -/
theorem hasDerivAt_rombergKernel_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (rombergKernel (k + 1)) ((4 ^ (k + 1) - 1)⁻¹ *
      ∫ v in (0 : ℝ)..u, (rombergKernel k (2 * v) - rombergKernel k v)) u := by
  have hD := (isKernelShape_rombergKernel k).continuous_integral_sub
  simpa only [← rombergKernel_succ] using
    (hD.integral_hasStrictDerivAt 0 u).hasDerivAt.const_mul (4 ^ (k + 1) - 1 : ℝ)⁻¹

/-- The second derivative of the kernel of column `k + 1`: the recursion for the Romberg kernels in
differential form. -/
theorem hasDerivAt_deriv_rombergKernel_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (deriv (rombergKernel (k + 1)))
      ((4 ^ (k + 1) - 1)⁻¹ * (rombergKernel k (2 * u) - rombergKernel k u)) u := by
  rw [funext fun u ↦ (hasDerivAt_rombergKernel_succ k u).deriv]
  exact ((isKernelShape_rombergKernel k).continuous_sub.integral_hasStrictDerivAt 0 u).hasDerivAt
    |>.const_mul _

/-- The derivatives of the Romberg kernels vanish at the integers, where the kernels attain their
minimum. For column `0`, which is not differentiable there, `deriv` is `0` by convention. -/
@[simp]
theorem deriv_rombergKernel_intCast (k : ℕ) (n : ℤ) : deriv (rombergKernel k) n = 0 :=
  IsLocalMin.deriv_eq_zero <| Filter.Eventually.of_forall fun u ↦ by
    rw [rombergKernel_intCast]
    exact rombergKernel_nonneg k u

/-- The derivatives of the Romberg kernels vanish at the origin. For column `0`, which is not
differentiable there, `deriv` is `0` by convention. -/
@[simp]
theorem deriv_rombergKernel_apply_zero (k : ℕ) : deriv (rombergKernel k) 0 = 0 :=
  mod_cast deriv_rombergKernel_intCast k 0

end

end TauCeti
