/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.Multilinear.Basis
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Multivariate Taylor polynomials

For a function `u : E → F` between real normed spaces, the **Taylor polynomial of degree `m` of
`u` centred at `y`** is

`T^m_y u (x) = ∑_{k ≤ m} (1/k!) D^k u(y) (x - y, …, x - y)`,

where `D^k u(y) = iteratedFDeriv ℝ k u y`. This file defines it as `TauCeti.taylorPolynomial m u y`
and records its basic properties:

* the **integral form of the remainder**: if `u` is `C^(m + 1)` along the segment from `y` to `x`,
  then
  `u x - T^m_y u x = (1/m!) ∫₀¹ (1 - t)^m D^(m+1) u(y + t (x - y)) (x - y, …, x - y) dt`;
* reversing the segment parameter gives the integral remainder along the segment from `x` to
  `y`, with weight `t^m`;
* the norm of the remainder is bounded by the segment integral of the norm of the top derivative
  weighted by the `m`th power of the distance from `x`, times `‖x - y‖ / m!`;
* for a `C^m` function on an open set, the Taylor polynomial is jointly continuous in its centre and
  in the point at which it is evaluated;
* the Taylor polynomial is linear in the function and depends only on its germ at the centre, and
  away from the centre it grows at most like the next power of the distance; so the remainder
  `u - w T^m_y u` after Taylor subtraction with a bounded cutoff `w` equal to one near `y` is
  `O(‖x - y‖ ^ (m + 1))` everywhere;
* the Taylor polynomial commutes with composition on the right by a continuous linear map;
* the Taylor polynomial of degree two is written in terms of `fderiv`, and the Taylor polynomials of
  a function of a real variable are Mathlib's `taylorWithinEval`;
* the second-order remainder of a `C²` function, written in terms of `fderiv`, is jointly continuous
  in the centre and in the evaluation point;
* on a space of finite dimension `d`, the Taylor polynomials of degree `m` centred at `y` of all
  functions with values in `F` are combinations, with coefficients in `F`, of the same
  `(m + d).choose d` real functions;
* on `EuclideanSpace ℝ ι`, `T^m_y u` is a polynomial function of total degree at most `m`, for
  every real-valued `u : EuclideanSpace ℝ ι → ℝ` and every `y`;
* a polynomial function of total degree at most `m` is its own Taylor polynomial of degree `m` at
  every centre.

Averaging `T^m_y u` over centres `y` in a ball against a bump function gives the averaged Taylor
polynomial used in polynomial approximation of Sobolev functions (Bramble–Hilbert estimates); the
integral remainder is the starting point of the Sobolev representation formula for the error.

## Main declarations

* `TauCeti.taylorPolynomial`: the Taylor polynomial of degree `m` of `u` centred at `y`.
* `TauCeti.taylorPolynomial_add`, `TauCeti.taylorPolynomial_const_smul`,
  `Filter.EventuallyEq.taylorPolynomial_eq`: linearity, and dependence on the germ only.
* `TauCeti.taylorPolynomial_comp_continuousLinearMap`: composition with a continuous linear map.
* `TauCeti.norm_taylorPolynomial_le_of_le_norm`: the growth bound away from the centre.
* `TauCeti.exists_norm_sub_smul_taylorPolynomial_le`: the bound for Taylor subtraction with a
  cutoff.
* `TauCeti.sub_taylorPolynomial_eq_integral`: the integral form of the remainder.
* `TauCeti.sub_taylorPolynomial_eq_integral_rev`: the reversed integral form of the remainder.
* `TauCeti.eNorm_sub_taylorPolynomial_le_lintegral`: the pointwise norm bound for the remainder.
* `ContDiffOn.continuousOn_taylorPolynomial`, `ContDiff.continuous_taylorPolynomial`: joint
  continuity in the centre and in the evaluation point.
* `ContDiff.continuous_taylorRemainder_fderiv`: joint continuity of the second-order remainder.
* `ContDiffOn.continuousOn_taylorPolynomial_center`: continuity in the centre.
* `TauCeti.taylorPolynomial_two`: the Taylor polynomial of degree two in terms of `fderiv`.
* `TauCeti.taylorPolynomial_eq_taylorWithinEval`: the comparison with Mathlib's Taylor polynomials
  of a function of a real variable.
* `TauCeti.exists_taylorPolynomial_eq_sum_smul`: separability of the Taylor polynomials.
* `TauCeti.taylorPolynomial_mem_polynomialsDegLE`: on Euclidean space the Taylor polynomial of
  degree `m` lies in `polynomialsDegLE ι m`.
* `TauCeti.taylorPolynomial_eq_of_mem_polynomialsDegLE`: polynomial functions of degree at most `m`
  are fixed by taking the Taylor polynomial of degree `m`.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer (2008), §4.1.
-/

public section

noncomputable section

open scoped Nat ENNReal Topology
open MeasureTheory Set

namespace TauCeti

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Taylor polynomial** of degree `m` of `u : E → F` centred at `y`, as a function of `x`:
`∑_{k ≤ m} (1/k!) D^k u(y) (x - y, …, x - y)`, with `D^k u(y) = iteratedFDeriv ℝ k u y`. -/
def taylorPolynomial (m : ℕ) (u : E → F) (y : E) : E → F := fun x ↦
  ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y)

theorem taylorPolynomial_apply (m : ℕ) (u : E → F) (y x : E) :
    taylorPolynomial m u y x =
      ∑ k ∈ Finset.range (m + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y) :=
  (rfl)

/-- The Taylor polynomial of degree `0` is the constant function with value `u y`. -/
@[simp]
theorem taylorPolynomial_zero (u : E → F) (y : E) : taylorPolynomial 0 u y = fun _ ↦ u y := by
  ext x
  simp [taylorPolynomial_apply]

/-- Raising the degree by one adds the next term of the Taylor expansion. -/
theorem taylorPolynomial_succ (m : ℕ) (u : E → F) (y x : E) :
    taylorPolynomial (m + 1) u y x = taylorPolynomial m u y x +
      ((m + 1)! : ℝ)⁻¹ • iteratedFDeriv ℝ (m + 1) u y (fun _ ↦ x - y) := by
  rw [taylorPolynomial_apply, Finset.sum_range_succ, ← taylorPolynomial_apply]

/-- A Taylor polynomial takes the value `u y` at its centre `y`. -/
@[simp]
theorem taylorPolynomial_self (m : ℕ) (u : E → F) (y : E) : taylorPolynomial m u y y = u y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [taylorPolynomial_succ, ih, sub_self,
      (iteratedFDeriv ℝ (m + 1) u y).map_coord_zero 0 rfl, smul_zero, add_zero]

/-- The Taylor polynomial depends only on the germ of the function at the centre. -/
theorem _root_.Filter.EventuallyEq.taylorPolynomial_eq {m : ℕ} {u v : E → F} {y : E}
    (h : u =ᶠ[𝓝 y] v) : taylorPolynomial m u y = taylorPolynomial m v y := by
  ext x
  simp only [taylorPolynomial_apply, (h.iteratedFDeriv ℝ _).eq_of_nhds]

/-- The Taylor polynomial of the zero function is zero. -/
@[simp]
theorem taylorPolynomial_zero_right (m : ℕ) (y : E) :
    taylorPolynomial m (0 : E → F) y = 0 := by
  ext x
  simp [taylorPolynomial_apply]

/-- The Taylor polynomial is additive in the function. -/
theorem taylorPolynomial_add {m : ℕ} {u v : E → F} {y : E} (hu : ContDiffAt ℝ m u y)
    (hv : ContDiffAt ℝ m v y) :
    taylorPolynomial m (u + v) y = taylorPolynomial m u y + taylorPolynomial m v y := by
  ext x
  simp only [taylorPolynomial_apply, Pi.add_apply, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : (j : WithTop ℕ∞) ≤ m := mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [iteratedFDeriv_add_apply (hu.of_le hjm) (hv.of_le hjm),
    add_apply]

/-- The Taylor polynomial commutes with multiplying the function by a constant. -/
theorem taylorPolynomial_const_smul {R : Type*} [DistribSMul R F] [ContinuousConstSMul R F]
    {m : ℕ} {u : E → F} {y : E} (c : R) (hu : ContDiffAt ℝ m u y) :
    taylorPolynomial m (c • u) y = c • taylorPolynomial m u y := by
  -- A continuous additive action commutes with real scalars.
  have : SMulCommClass ℝ R F := ⟨fun t c' x ↦
    (map_real_smul (DistribSMul.toAddMonoidHom F c') (continuous_const_smul c') t x).symm⟩
  ext x
  simp only [taylorPolynomial_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : (j : WithTop ℕ∞) ≤ m := mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [iteratedFDeriv_const_smul_apply (hu.of_le hjm), smul_apply,
    smul_comm ((j ! : ℝ)⁻¹) c]

/-- The Taylor polynomial of `g ∘ L`, for a continuous linear map `L` and a function `g` that is
`C^m` at `L y`, is the Taylor polynomial of `g` centred at `L y`, evaluated at `L x`. -/
theorem taylorPolynomial_comp_continuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {m : ℕ} {g : E' → F} (L : E →L[ℝ] E') {y : E}
    (hg : ContDiffAt ℝ m g (L y)) (x : E) :
    taylorPolynomial m (g ∘ L) y x = taylorPolynomial m g (L y) (L x) := by
  obtain ⟨u, hu, hyu, hgu⟩ := hg.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ _), univ_inter] at hgu
  have hu' : IsOpen (L ⁻¹' u) := hu.preimage L.continuous
  simp only [taylorPolynomial_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← iteratedFDerivWithin_of_isOpen k hu' hyu, ← iteratedFDerivWithin_of_isOpen k hu hyu,
    L.iteratedFDerivWithin_comp_right hgu hu.uniqueDiffOn hu'.uniqueDiffOn hyu
      (mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  simp [map_sub]

/-- Away from its centre `y`, the Taylor polynomial of degree `m` grows at most like
`‖x - y‖ ^ (m + 1)`: if the derivatives of `u` of order at most `m` are bounded by `M` at `y`, then
its norm is at most `(m + 1) M (r⁻¹ ‖x - y‖) ^ (m + 1)` outside the ball of radius `r ≤ 1`. -/
theorem norm_taylorPolynomial_le_of_le_norm {m : ℕ} {u : E → F} {y x : E} {M r : ℝ}
    (hM : ∀ j ≤ m, ‖iteratedFDeriv ℝ j u y‖ ≤ M) (hr : 0 < r) (hr1 : r ≤ 1) (hx : r ≤ ‖x - y‖) :
    ‖taylorPolynomial m u y x‖ ≤ (m + 1) * M * (r⁻¹ * ‖x - y‖) ^ (m + 1) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 m.zero_le)
  have h1 : 1 ≤ r⁻¹ * ‖x - y‖ := by rwa [inv_mul_eq_div, one_le_div hr]
  have h2 : ‖x - y‖ ≤ r⁻¹ * ‖x - y‖ :=
    le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hr).2 hr1)
  rw [taylorPolynomial_apply]
  calc _ ≤ ∑ _j ∈ Finset.range (m + 1), M * (r⁻¹ * ‖x - y‖) ^ (m + 1) := by
        refine norm_sum_le_of_le _ fun j hj ↦ ?_
        have hjk : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hfac : ‖((j ! : ℝ))⁻¹‖ ≤ 1 := by
          rw [norm_inv, Real.norm_natCast]
          exact inv_le_one_of_one_le₀ (mod_cast j.factorial_pos)
        have hterm : ‖iteratedFDeriv ℝ j u y fun _ ↦ x - y‖ ≤ M * (r⁻¹ * ‖x - y‖) ^ (m + 1) :=
          calc _ ≤ ‖iteratedFDeriv ℝ j u y‖ * ‖x - y‖ ^ j := by
                simpa using (iteratedFDeriv ℝ j u y).le_opNorm fun _ ↦ x - y
            _ ≤ M * (r⁻¹ * ‖x - y‖) ^ j := by gcongr; exact hM j hjk
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by lia)) hM0
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hfac).trans hterm
    _ = _ := by simp [mul_assoc]

/-- **Taylor subtraction with a cutoff.** Let `w` be bounded and equal to one near `a`. The
remainder `u - w T^k_a u` of a function `u` of class `C^(k + 1)`, whose derivatives of order at most
`k + 1` are bounded by `M`, is at most `C M ‖x - a‖ ^ (k + 1)` for all `x`, with `C` independent
of `u`. -/
theorem exists_norm_sub_smul_taylorPolynomial_le {w : E → ℝ} {a : E} {W : ℝ}
    (hW : ∀ x, |w x| ≤ W) (hw : ∀ᶠ x in 𝓝 a, w x = 1) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : E → F) (M : ℝ), ContDiff ℝ (k + 1) u →
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ M) →
      ∀ x, ‖u x - w x • taylorPolynomial k u a x‖ ≤ C * M * ‖x - a‖ ^ (k + 1) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hw
  set r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ one_pos
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW a)
  refine ⟨1 + (1 + W) * ((k + 1) * r⁻¹ ^ (k + 1)), by positivity, fun u M hu hM x ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) a)
  have hrem : ‖u x - taylorPolynomial k u a x‖ ≤ M * ‖x - a‖ ^ (k + 1) := by
    have h := norm_map_add_sub_sum_iteratedFDeriv_le (n := k) (y := x - a)
      (fun t _ ↦ hu.contDiffAt) (fun t _ ↦ hM (k + 1) le_rfl (a + t • (x - a)))
    rw [add_sub_cancel, ← taylorPolynomial_apply] at h
    exact h.trans (div_le_self (by positivity) (mod_cast (k + 1).factorial_pos))
  have hcut : ‖(1 - w x) • taylorPolynomial k u a x‖ ≤
      (1 + W) * ((k + 1) * r⁻¹ ^ (k + 1)) * M * ‖x - a‖ ^ (k + 1) := by
    rcases lt_or_ge ‖x - a‖ r with hx | hx
    · rw [hball x (mem_ball_iff_norm.2 (hx.trans_le (min_le_left _ _))), sub_self,
        zero_smul, norm_zero]
      positivity
    · have hwx : ‖1 - w x‖ ≤ 1 + W := (norm_sub_le _ _).trans (by simpa using hW x)
      calc _ ≤ (1 + W) * ((k + 1) * M * (r⁻¹ * ‖x - a‖) ^ (k + 1)) := by
            rw [norm_smul]
            gcongr
            exact norm_taylorPolynomial_le_of_le_norm (fun j hj ↦ hM j (by lia) a) hr
              (min_le_right _ _) hx
        _ = _ := by rw [mul_pow]; ring
  calc _ = ‖(u x - taylorPolynomial k u a x) + (1 - w x) • taylorPolynomial k u a x‖ := by
        congr 1; module
    _ ≤ _ := (norm_add_le_of_le hrem hcut).trans_eq (by ring)

/-- The Taylor polynomial of degree two, in terms of `fderiv`. -/
theorem taylorPolynomial_two (u : E → F) (y x : E) :
    taylorPolynomial 2 u y x = u y + fderiv ℝ u y (x - y) +
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ u) y (x - y) (x - y) := by
  simp [taylorPolynomial_apply, Finset.sum_range_succ, iteratedFDeriv_two_apply]

/-- For a function of a real variable, the Taylor polynomial is Mathlib's `taylorWithinEval` on the
whole line. -/
theorem taylorPolynomial_eq_taylorWithinEval (m : ℕ) (u : ℝ → F) (y x : ℝ) :
    taylorPolynomial m u y x = taylorWithinEval u m univ y x := by
  simp [taylorPolynomial_apply, taylor_within_apply, iteratedDerivWithin_univ, mul_smul,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]

/-- **Taylor's formula with integral remainder.** If `u` is `C^(m + 1)` at every point of the
segment from `y` to `x`, then
`u x - T^m_y u x = (1/m!) ∫₀¹ (1 - t)^m D^(m+1) u(y + t (x - y)) (x - y, …, x - y) dt`. -/
theorem sub_taylorPolynomial_eq_integral [CompleteSpace F] {m : ℕ} {u : E → F} {y x : E}
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) u (y + t • (x - y))) :
    u x - taylorPolynomial m u y x = (m ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) u (y + t • (x - y)) (fun _ ↦ x - y) := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv hu
  rw [add_sub_cancel] at h
  rw [taylorPolynomial_apply]
  exact sub_eq_of_eq_add' h

/-- If `u` is `C^m` on an open set, the Taylor polynomial of degree `m` is jointly continuous in its
centre, on that set, and in the point at which it is evaluated. -/
theorem _root_.ContDiffOn.continuousOn_taylorPolynomial {m : ℕ} {u : E → F} {s : Set E}
    (hu : ContDiffOn ℝ m u s) (hs : IsOpen s) :
    ContinuousOn (fun p : E × E ↦ taylorPolynomial m u p.1 p.2) (s ×ˢ univ) := by
  simp only [taylorPolynomial_apply]
  refine continuousOn_finsetSum _ fun j hj ↦ ContinuousOn.const_smul ?_ _
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hc : ContinuousOn (fun p : E × E ↦ iteratedFDeriv ℝ j u p.1) (s ×ˢ univ) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hu hs (by exact_mod_cast hjm)).comp
      continuousOn_fst fun _ hp ↦ hp.1
  exact hc.eval (continuous_pi fun _ ↦ continuous_snd.sub continuous_fst).continuousOn

/-- If `u` is `C^m`, the Taylor polynomial of degree `m` is jointly continuous in its centre and in
the point at which it is evaluated. -/
theorem _root_.ContDiff.continuous_taylorPolynomial {m : ℕ} {u : E → F} (hu : ContDiff ℝ m u) :
    Continuous fun p : E × E ↦ taylorPolynomial m u p.1 p.2 := by
  rw [← continuousOn_univ, ← univ_prod_univ]
  exact hu.contDiffOn.continuousOn_taylorPolynomial isOpen_univ

/-- The second-order Taylor remainder of a map of class `C²` is a continuous function of the base
point and of the evaluation point. -/
theorem _root_.ContDiff.continuous_taylorRemainder_fderiv {u : E → F} (hu : ContDiff ℝ 2 u) :
    Continuous fun p : E × E ↦ u p.2 - u p.1 - fderiv ℝ u p.1 (p.2 - p.1) -
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ u) p.1 (p.2 - p.1) (p.2 - p.1) := by
  refine ((hu.continuous.comp continuous_snd).sub
    (hu.continuous_taylorPolynomial (m := 2))).congr fun p ↦ ?_
  simp only [Pi.sub_apply, Function.comp_apply, taylorPolynomial_two, ← sub_sub]

/-- If `u` is `C^m` on an open set, the Taylor polynomial evaluated at a fixed
point depends continuously on its centre. -/
theorem _root_.ContDiffOn.continuousOn_taylorPolynomial_center {m : ℕ} {u : E → F} {s : Set E}
    (hu : ContDiffOn ℝ m u s) (hs : IsOpen s) (x : E) :
    ContinuousOn (fun y ↦ taylorPolynomial m u y x) s :=
  (hu.continuousOn_taylorPolynomial hs).comp (f := fun y ↦ (y, x)) (by fun_prop)
    fun _ hy ↦ ⟨hy, mem_univ x⟩

/-- The Taylor remainder, integrated along the segment starting at the evaluation point
rather than at the centre, with the parameter weight `t^m`. -/
theorem sub_taylorPolynomial_eq_integral_rev [CompleteSpace F] {m : ℕ} {u : E → F} {y x : E}
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) u (x + t • (y - x))) :
    u x - taylorPolynomial m u y x = (m ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      t ^ m • iteratedFDeriv ℝ (m + 1) u (x + t • (y - x)) (fun _ ↦ x - y) := by
  have he (t : ℝ) : x + (1 - t) • (y - x) = y + t • (x - y) := by module
  rw [sub_taylorPolynomial_eq_integral (fun t ht ↦ by
    rw [← he]
    exact hu (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
  simp_rw [← he]
  simpa using congrArg ((m ! : ℝ)⁻¹ • ·)
    (intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ m • iteratedFDeriv ℝ (m + 1) u (x + t • (y - x))
        (fun _ ↦ x - y)) (a := 0) (b := 1) 1)

/-- For a function of class `C^(m+1)` along the segment from `x` to `y`, the Taylor remainder at
`x` is bounded by the segment integral of the norm of the top derivative weighted by the
`m`th power of the distance from `x`, times `‖x - y‖ / m!`. -/
theorem eNorm_sub_taylorPolynomial_le_lintegral [CompleteSpace F] {m : ℕ} {u : E → F} {y x : E}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) u (x + t • (y - x))) :
    ‖u x - taylorPolynomial m u y x‖ₑ ≤
      ENNReal.ofReal (m ! : ℝ)⁻¹ *
        ((∫⁻ t in Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (m + 1) u (x + t • (y - x))‖ₑ *
          ‖x - (x + t • (y - x))‖ₑ ^ m) * ‖x - y‖ₑ) := by
  rw [sub_taylorPolynomial_eq_integral_rev hu, eNorm_smul,
    Real.eNorm_of_nonneg (by positivity : 0 ≤ (m ! : ℝ)⁻¹),
    intervalIntegral.integral_of_le zero_le_one]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_mul_const' _ _ eNorm_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
  have hdist : ‖x - (x + t • (y - x))‖ₑ = ENNReal.ofReal t * ‖x - y‖ₑ := by
    simp [sub_add_cancel_left, eNorm_smul, Real.eNorm_of_nonneg ht.1.le, eNorm_sub_rev y x]
  have hnorm := ENNReal.ofReal_le_ofReal
    ((iteratedFDeriv ℝ (m + 1) u (x + t • (y - x))).le_opNorm (fun _ ↦ x - y))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_mul
    (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hnorm
  rw [eNorm_smul, Real.eNorm_of_nonneg (pow_nonneg ht.1.le _), ENNReal.ofReal_pow ht.1.le,
    hdist, mul_pow]
  calc
    _ ≤ ENNReal.ofReal t ^ m *
        (‖iteratedFDeriv ℝ (m + 1) u (x + t • (y - x))‖ₑ * (‖x - y‖ₑ ^ m * ‖x - y‖ₑ)) :=
      mul_le_mul_right (by simpa only [pow_succ] using hnorm) _
    _ = _ := by ac_rfl

/-- **Separability of Taylor polynomials.** On a space `E` of finite dimension `d`, the Taylor
polynomials of degree `n` centred at `x₀` of all functions `u : E → F` are combinations, with
coefficients in `F`, of the same `(n + d).choose d` continuous real functions. Each coefficient
depends continuously on the derivatives through order `n` at the centre. -/
theorem exists_taylorPolynomial_eq_sum_smul [FiniteDimensional ℝ E] (n : ℕ) (x₀ : E) :
    ∃ (p : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) → E → ℝ)
      (c : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) →
        (∀ k : Fin (n + 1), E [×(k : ℕ)]→L[ℝ] F) → F),
      (∀ i, Continuous (p i)) ∧ (∀ i, Continuous (c i)) ∧
      ∀ (u : E → F) x, taylorPolynomial n u x₀ x =
        ∑ i, p i x • c i (fun k ↦ iteratedFDeriv ℝ k u x₀) := by
  classical
  let B := Module.finBasis ℝ E
  let b := Module.finBasisOfFinrankEq ℝ
    (MvPolynomial.restrictTotalDegree (Fin (Module.finrank ℝ E)) ℝ n)
    (by rw [finrank_restrictTotalDegree, Fintype.card_fin])
  -- The monomial `∏ j, X (σ j)` has degree at most `n`.
  have hmem (k : Fin (n + 1)) (σ : Fin k → Fin (Module.finrank ℝ E)) :
      ∏ j, (MvPolynomial.X (σ j) : MvPolynomial _ ℝ) ∈
        MvPolynomial.restrictTotalDegree (Fin (Module.finrank ℝ E)) ℝ n := by
    refine (MvPolynomial.mem_restrictTotalDegree _ _ _).2
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    simpa [MvPolynomial.totalDegree_X] using Nat.lt_succ_iff.1 k.isLt
  refine ⟨fun i x ↦ MvPolynomial.eval (B.repr (x - x₀)) (b i),
    fun i D ↦ ∑ k : Fin (n + 1), ∑ σ : Fin k → Fin (Module.finrank ℝ E),
      b.repr ⟨_, hmem k σ⟩ i • ((k : ℕ)! : ℝ)⁻¹ •
        D k fun j ↦ B (σ j), ?_, ?_, fun u x ↦ ?_⟩
  · intro i
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun j ↦ ?_)
    exact (B.coord j).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  · intro i
    fun_prop
  have hmon (k : Fin (n + 1)) (σ : Fin k → Fin (Module.finrank ℝ E)) :
      ∏ j, B.repr (x - x₀) (σ j) =
        ∑ i, b.repr ⟨_, hmem k σ⟩ i * MvPolynomial.eval (B.repr (x - x₀)) (b i) := by
    have h := b.sum_repr_mul_apply
      ((MvPolynomial.aeval (B.repr (x - x₀))).toLinearMap.comp (Submodule.subtype _))
      ⟨_, hmem k σ⟩
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
      map_prod, MvPolynomial.aeval_eq_eval, MvPolynomial.eval_X] using h.symm
  -- Expand `x - x₀` in the basis `B` in every argument, and every monomial in the basis `b`.
  have hterm (k : Fin (n + 1)) : iteratedFDeriv ℝ k u x₀ (fun _ ↦ x - x₀) =
      ∑ σ : Fin k → Fin (Module.finrank ℝ E),
        (∏ j, B.repr (x - x₀) (σ j)) • iteratedFDeriv ℝ k u x₀ fun j ↦ B (σ j) := by
    exact (iteratedFDeriv ℝ k u x₀).toMultilinearMap.apply_eq_sum_prod_repr_smul
      (fun _ ↦ B) (fun _ ↦ x - x₀)
  simp only [taylorPolynomial_apply, Finset.sum_range, hterm, hmon, Finset.smul_sum,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm (γ := Fin _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun σ _ ↦ by congr 1; ring

/-- **Separability of the Taylor polynomials of a kernel.** On a space `E` of finite dimension `d`,
the Taylor polynomial of degree `n` about `x₀` of `κ(·, y)` is a sum of `(n + d).choose d` products
of a real function of `x` and a function of `y`. No regularity of `κ` is needed. -/
theorem exists_taylorPolynomial_kernel_eq_sum_smul [FiniteDimensional ℝ E] {G : Type*}
    (κ : E → G → F) (x₀ : E) (n : ℕ) :
    ∃ (p : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) → E → ℝ)
      (c : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) → G → F),
      ∀ x y, taylorPolynomial n (fun ξ ↦ κ ξ y) x₀ x = ∑ i, p i x • c i y := by
  obtain ⟨p, c, _, _, h⟩ := exists_taylorPolynomial_eq_sum_smul (F := F) n x₀
  exact ⟨p, fun i y ↦ c i (fun k ↦ iteratedFDeriv ℝ k (fun ξ ↦ κ ξ y) x₀), fun x y ↦ h _ x⟩

/-- For a kernel jointly `C^n` on an open set containing `{x₀} × Y`, the separated Taylor
expansion has continuous first factors and coefficients continuous on `Y`. -/
theorem _root_.ContDiffOn.exists_taylorPolynomial_kernel_eq_sum_smul [FiniteDimensional ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {κ : E → G → F}
    {x₀ : E} {n : ℕ} {W : Set (E × G)} {Y : Set G}
    (hκ : ContDiffOn ℝ n (Function.uncurry κ) W) (hW : IsOpen W)
    (hY : ∀ y ∈ Y, (x₀, y) ∈ W) :
    ∃ (p : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) → E → ℝ)
      (c : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) → G → F),
      (∀ i, Continuous (p i)) ∧ (∀ i, ContinuousOn (c i) Y) ∧
      ∀ x y, taylorPolynomial n (fun ξ ↦ κ ξ y) x₀ x = ∑ i, p i x • c i y := by
  obtain ⟨p, c, hp, hc, h⟩ := exists_taylorPolynomial_eq_sum_smul (F := F) n x₀
  refine ⟨p, fun i y ↦ c i (fun k ↦ iteratedFDeriv ℝ k (fun ξ ↦ κ ξ y) x₀),
    hp, fun i ↦ (hc i).comp_continuousOn ?_, fun x y ↦ h _ x⟩
  refine continuousOn_pi.mpr fun k ↦ ?_
  exact (hκ.continuousOn_iteratedFDeriv_partial hW (k := k)
    (by exact_mod_cast Nat.le_of_lt_succ k.isLt)).comp
      (continuousOn_const.prodMk continuousOn_id) hY

end Normed

section Euclidean

variable {ι : Type*} [Fintype ι]

/-- A polynomial function of total degree at most `m` on `EuclideanSpace ℝ ι` is its own Taylor
polynomial of degree `m`, at every centre `y`. -/
theorem taylorPolynomial_eq_of_mem_polynomialsDegLE {m : ℕ} {q : EuclideanSpace ℝ ι → ℝ}
    (hq : q ∈ polynomialsDegLE ι m) (y : EuclideanSpace ℝ ι) :
    taylorPolynomial m q y = q := by
  ext x
  have hcd : ContDiff ℝ (m + 1) q := contDiff_of_mem_polynomialsDegLE hq
  have h := sub_taylorPolynomial_eq_integral (m := m) (y := y) (x := x)
    fun _ _ ↦ hcd.contDiffAt
  rw [iteratedFDeriv_eq_zero_of_mem_polynomialsDegLE (Nat.lt_succ_self m) hq] at h
  have h0 : q x - taylorPolynomial m q y x = 0 := by simpa using h
  exact (sub_eq_zero.1 h0).symm

/-- On `EuclideanSpace ℝ ι`, the Taylor polynomial of degree `m` of any real-valued function, at
any centre, is a polynomial function of total degree at most `m`. -/
theorem taylorPolynomial_mem_polynomialsDegLE (m : ℕ) (u : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    taylorPolynomial m u y ∈ polynomialsDegLE ι m := by
  let p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ ι) ℝ :=
    fun k ↦ (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k u y
  have hexp : taylorPolynomial m u y = fun x ↦ p.partialSum (m + 1) (x + -y) := by
    ext x
    simp [taylorPolynomial_apply, FormalMultilinearSeries.partialSum, p, sub_eq_add_neg]
  rw [hexp]
  exact comp_add_mem_polynomialsDegLE
    (by simpa using p.partialSum_mem_polynomialsDegLE (m + 1)) (-y)

end Euclidean

end TauCeti
