/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
public import TauCeti.NumberTheory.LSeries.Lerch.Series
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Functional equations of the Lerch zeta function for real parameters

For real `a` and `c`, the even and odd *Lerch theta kernels*
`lerchEvenKernel a c x = ∑_{n ∈ ℤ} e^{2πina} e^{-π(n+c)²x}` and
`lerchOddKernel a c x = ∑_{n ∈ ℤ} e^{2πina} (n + c) e^{-π(n+c)²x}` are the two Gaussian lattice
sums whose Mellin transforms are the completed Lerch zeta functions
`Λ₊(s, a, c) = π^{-s/2} Γ(s/2) (L(s, a, c) + e^{-2πia} L(s, 1 - a, 1 - c))` and
`Λ₋(s, a, c) = π^{-(s+1)/2} Γ((s+1)/2) (L(s, a, c) - e^{-2πia} L(s, 1 - a, 1 - c))`,
where `L(s, a, c) = TauCeti.lerchZeta s a c = ∑_{n ≥ 0} e^{2πina} (n + c)^{-s}`.

Writing the kernels as Jacobi theta functions at `z = a + c i x`, `τ = i x`, Mathlib's
`jacobiTheta₂_functional_equation` and `jacobiTheta₂'_functional_equation` give the twisted
Poisson summation formulas `lerchEvenKernel_functional_equation` and
`lerchOddKernel_functional_equation`: under `x ↦ 1 / x` each kernel becomes its dual kernel at
`(c, -a)`, with root numbers `e^{-2πiac}` and `-i e^{-2πiac}`. The kernels decay exponentially at
infinity (the odd kernel always, the even kernel when `c` is not an integer), so with their duals
they form strong FE-pairs in the sense of Mathlib's `WeakFEPair`. This yields:

* the completed functions `completedLerchZetaEven s a c` and `completedLerchZetaOdd s a c`, defined
  as Mellin transforms of the kernels; they are entire (`differentiable_completedLerchZetaEven`,
  for `a, c ∉ ℤ`, and `differentiable_completedLerchZetaOdd`), with no removable Gamma poles to
  fill;
* the functional equations `completedLerchZetaEven_functional_equation`,
  `Λ₊(s, a, c) = e^{-2πiac} Λ₊(1 - s, 1 - c, a)`, and
  `completedLerchZetaOdd_functional_equation`, `Λ₋(s, a, c) = i e^{-2πiac} Λ₋(1 - s, 1 - c, a)`,
  together with the dual-kernel forms `completedLerchZetaEven_one_sub` and
  `completedLerchZetaOdd_one_sub`;
* the identification with Dirichlet series for `1 < re s`: over `ℤ`
  (`hasSum_int_completedLerchZetaEven`, `hasSum_int_completedLerchZetaOdd`) and, for `0 < c < 1`,
  with `lerchZeta` (`completedLerchZetaEven_eq_Gammaℝ_mul`, `completedLerchZetaOdd_eq_Gammaℝ_mul`).

These are the real-parameter Lerch functional equations; continuing them to complex `a` and `c`
on the polycylinder `0 < re a, re c < 1` uses the principal Lerch branch.

The construction follows Mathlib's even and odd Hurwitz zeta functions
(`HurwitzZeta.hurwitzEvenFEPair`, `HurwitzZeta.hurwitzOddFEPair` in
`Mathlib.NumberTheory.LSeries.HurwitzZetaEven` and `Mathlib.NumberTheory.LSeries.HurwitzZetaOdd`),
which are the cases `a = 0` and `c = 0` of these kernels.

## References

* M. Lerch, *Note sur la fonction `𝔎(w, x, s) = ∑ e^{2kπix} / (w + k)^s`*, Acta Math. 11 (1887),
  19–24.
* J. C. Lagarias and W.-C. W. Li, *The Lerch zeta function I. Zeta integrals*, Forum Math. 24
  (2012), 1–48, Theorem 2.1 and §3.
-/

public section

open Complex Filter Asymptotics Real Set
open scoped Topology

namespace TauCeti

/-- The even Lerch theta kernel `∑_{n ∈ ℤ} e^{2πina} e^{-π(n+c)²x}`, for real phase `a`, shift
`c` and `0 < x` (for `x ≤ 0` the series diverges and the value is the junk value of `tsum`). Its
Mellin transform at `s / 2` is `completedLerchZetaEven s a c`. -/
noncomputable def lerchEvenKernel (a c x : ℝ) : ℂ :=
  ∑' n : ℤ, cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x)

/-- The odd Lerch theta kernel `∑_{n ∈ ℤ} e^{2πina} (n + c) e^{-π(n+c)²x}`, for real phase `a`,
shift `c` and `0 < x` (for `x ≤ 0` the series diverges and the value is the junk value of
`tsum`). Its Mellin transform at `(s + 1) / 2` is `completedLerchZetaOdd s a c`. -/
noncomputable def lerchOddKernel (a c x : ℝ) : ℂ :=
  ∑' n : ℤ, cexp (2 * π * I * n * a) * (n + c) * rexp (-π * (n + c) ^ 2 * x)

/-- The defining series of `lerchEvenKernel`. -/
theorem lerchEvenKernel_def (a c x : ℝ) : lerchEvenKernel a c x =
    ∑' n : ℤ, cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x) := (rfl)

/-- The defining series of `lerchOddKernel`. -/
theorem lerchOddKernel_def (a c x : ℝ) : lerchOddKernel a c x =
    ∑' n : ℤ, cexp (2 * π * I * n * a) * (n + c) * rexp (-π * (n + c) ^ 2 * x) := (rfl)

/-! ### Jacobi theta form of the kernels -/

/-- Each term of the Lerch theta kernels is a Jacobi theta term at `z = a + c i x`, `τ = i x`. -/
private theorem lerchTerm_eq_jacobiTheta₂_term (a c x : ℝ) (n : ℤ) :
    cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x) =
      cexp (-π * c ^ 2 * x) * jacobiTheta₂_term n (a + c * I * x) (I * x) := by
  rw [jacobiTheta₂_term, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination -(2 * π * n * c * x + π * n ^ 2 * x) * I_sq

private theorem hasSum_lerchEvenKernel_jacobiTheta₂ (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x))
      (cexp (-π * c ^ 2 * x) * jacobiTheta₂ (a + c * I * x) (I * x)) :=
  ((hasSum_jacobiTheta₂_term (a + c * I * x) (by simpa using hx)).mul_left
    (cexp (-π * c ^ 2 * x))).congr_fun fun n ↦ lerchTerm_eq_jacobiTheta₂_term a c x n

private theorem hasSum_lerchOddKernel_jacobiTheta₂ (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * n * a) * (n + c) * rexp (-π * (n + c) ^ 2 * x))
      (cexp (-π * c ^ 2 * x) * (jacobiTheta₂' (a + c * I * x) (I * x) / (2 * π * I) +
        c * jacobiTheta₂ (a + c * I * x) (I * x))) := by
  have h1 := hasSum_jacobiTheta₂_term (a + c * I * x) (τ := I * x) (by simpa using hx)
  have h2 := hasSum_jacobiTheta₂'_term (a + c * I * x) (τ := I * x) (by simpa using hx)
  refine (((h2.div_const (2 * π * I)).add (h1.mul_left (c : ℂ))).mul_left
    (cexp (-π * c ^ 2 * x))).congr_fun fun n ↦ ?_
  have h := lerchTerm_eq_jacobiTheta₂_term a c x n
  have h' (T : ℂ) : 2 * π * I * n * T / (2 * π * I) = n * T := by
    field_simp
  rw [jacobiTheta₂'_term, h']
  linear_combination (n + c : ℂ) * h

/-- The defining series of `lerchEvenKernel` converges for `0 < x`. -/
theorem hasSum_lerchEvenKernel (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * n * a) * rexp (-π * (n + c) ^ 2 * x))
      (lerchEvenKernel a c x) :=
  (hasSum_lerchEvenKernel_jacobiTheta₂ a c hx).summable.hasSum

/-- The defining series of `lerchOddKernel` converges for `0 < x`. -/
theorem hasSum_lerchOddKernel (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * n * a) * (n + c) * rexp (-π * (n + c) ^ 2 * x))
      (lerchOddKernel a c x) :=
  (hasSum_lerchOddKernel_jacobiTheta₂ a c hx).summable.hasSum

private theorem lerchEvenKernel_eq_jacobiTheta₂ (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    lerchEvenKernel a c x = cexp (-π * c ^ 2 * x) * jacobiTheta₂ (a + c * I * x) (I * x) :=
  (hasSum_lerchEvenKernel_jacobiTheta₂ a c hx).tsum_eq

private theorem lerchOddKernel_eq_jacobiTheta₂ (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    lerchOddKernel a c x = cexp (-π * c ^ 2 * x) *
      (jacobiTheta₂' (a + c * I * x) (I * x) / (2 * π * I) +
        c * jacobiTheta₂ (a + c * I * x) (I * x)) :=
  (hasSum_lerchOddKernel_jacobiTheta₂ a c hx).tsum_eq

/-! ### Twisted Poisson summation: the kernel functional equations -/

/-- The modular transformation `τ ↦ -1 / τ` at `τ = i / x` moves `z = a + c i / x` to
`c - a i x`, and its automorphy factor combines with the Gaussian factors of the kernels. -/
private theorem lerch_modular_data (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    (a + c * I * ↑(1 / x)) / (I * ↑(1 / x)) = c + ↑(-a) * I * x ∧
    -1 / (I * ↑(1 / x)) = I * x ∧
    1 / (-I * (I * ↑(1 / x))) ^ (1 / 2 : ℂ) = ↑(x ^ (1 / 2 : ℝ)) ∧
    cexp (-π * c ^ 2 * ↑(1 / x)) * cexp (-π * I * (a + c * I * ↑(1 / x)) ^ 2 / (I * ↑(1 / x))) =
      cexp (-2 * π * I * a * c) * cexp (-π * ↑(-a) ^ 2 * x) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · push_cast
    field_simp
    linear_combination (a * x : ℂ) * I_sq
  · push_cast
    field_simp
    linear_combination (-1 : ℂ) * I_sq
  · rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity),
      Real.div_rpow zero_le_one hx.le, Real.one_rpow, ofReal_div, ofReal_one, one_div_one_div]
  · rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination (-c ^ 2 : ℂ) * I_sq

/-- The functional equation of the even Lerch theta kernel, an instance of twisted Poisson
summation for the Gaussian. -/
theorem lerchEvenKernel_functional_equation (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    lerchEvenKernel a c (1 / x) =
      cexp (-2 * π * I * a * c) * ↑(x ^ (1 / 2 : ℝ)) * lerchEvenKernel c (-a) x := by
  obtain ⟨hz, hτ, hpow, hexp⟩ := lerch_modular_data a c hx
  rw [lerchEvenKernel_eq_jacobiTheta₂ a c (one_div_pos.mpr hx),
    lerchEvenKernel_eq_jacobiTheta₂ c (-a) hx,
    jacobiTheta₂_functional_equation (a + c * I * ↑(1 / x)) (I * ↑(1 / x)), hz, hτ, hpow]
  linear_combination ↑(x ^ (1 / 2 : ℝ)) * jacobiTheta₂ (c + ↑(-a) * I * x) (I * x) * hexp

/-- The functional equation of the odd Lerch theta kernel, an instance of twisted Poisson
summation for `x ↦ x e^{-π x²}`. -/
theorem lerchOddKernel_functional_equation (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    lerchOddKernel a c (1 / x) =
      -I * cexp (-2 * π * I * a * c) * ↑(x ^ (3 / 2 : ℝ)) * lerchOddKernel c (-a) x := by
  obtain ⟨hz, hτ, hpow, hexp⟩ := lerch_modular_data a c hx
  rw [lerchOddKernel_eq_jacobiTheta₂ a c (one_div_pos.mpr hx),
    lerchOddKernel_eq_jacobiTheta₂ c (-a) hx,
    jacobiTheta₂'_functional_equation (a + c * I * ↑(1 / x)) (I * ↑(1 / x)),
    jacobiTheta₂_functional_equation (a + c * I * ↑(1 / x)) (I * ↑(1 / x)), hz, hτ, hpow]
  generalize cexp (-π * I * (a + c * I * ↑(1 / x)) ^ 2 / (I * ↑(1 / x))) = E at hexp ⊢
  have hX : ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) = ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * x := by
    rw [← ofReal_mul, ← Real.rpow_add_one hx.ne']
    norm_num
  rw [hX]
  generalize ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) = X
  generalize jacobiTheta₂ (c + ↑(-a) * I * x) (I * x) = T
  generalize jacobiTheta₂' (c + ↑(-a) * I * x) (I * x) = T'
  generalize cexp (-π * c ^ 2 * ↑(1 / x)) = E₁ at hexp ⊢
  generalize cexp (-2 * π * I * a * c) = R at hexp ⊢
  generalize cexp (-π * ↑(-a) ^ 2 * x) = Q at hexp ⊢
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  push_cast
  field_simp
  linear_combination (X * x * T' - 2 * X * x * π * I * a * T) * hexp +
    (R * Q * X * x * T' - 2 * R * Q * X * x * π * I * a * T) * I_sq

/-! ### Symmetries of the kernels -/

/-- The even Lerch kernel is `1`-periodic in its phase `a`. -/
@[simp]
theorem lerchEvenKernel_add_intCast_left (a c x : ℝ) (k : ℤ) :
    lerchEvenKernel (a + k) c x = lerchEvenKernel a c x := by
  rw [lerchEvenKernel_def, lerchEvenKernel_def]
  refine tsum_congr fun n ↦ ?_
  rw [show 2 * π * I * n * ↑(a + k) = 2 * π * I * (n * a + ((n * k : ℤ) : ℂ)) by push_cast; ring,
    exp_two_pi_mul_I_mul_add_intCast, mul_assoc _ (n : ℂ)]

/-- The odd Lerch kernel is `1`-periodic in its phase `a`. -/
@[simp]
theorem lerchOddKernel_add_intCast_left (a c x : ℝ) (k : ℤ) :
    lerchOddKernel (a + k) c x = lerchOddKernel a c x := by
  rw [lerchOddKernel_def, lerchOddKernel_def]
  refine tsum_congr fun n ↦ ?_
  rw [show 2 * π * I * n * ↑(a + k) = 2 * π * I * (n * a + ((n * k : ℤ) : ℂ)) by push_cast; ring,
    exp_two_pi_mul_I_mul_add_intCast, mul_assoc _ (n : ℂ)]

/-- The even Lerch kernel is invariant under `(a, c) ↦ (-a, -c)`. -/
@[simp]
theorem lerchEvenKernel_neg_neg (a c x : ℝ) :
    lerchEvenKernel (-a) (-c) x = lerchEvenKernel a c x := by
  rw [lerchEvenKernel_def, lerchEvenKernel_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply]
  push_cast
  ring_nf

/-- The odd Lerch kernel changes sign under `(a, c) ↦ (-a, -c)`. -/
@[simp]
theorem lerchOddKernel_neg_neg (a c x : ℝ) :
    lerchOddKernel (-a) (-c) x = -lerchOddKernel a c x := by
  rw [lerchOddKernel_def, lerchOddKernel_def, ← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply]
  push_cast
  ring_nf

/-! ### Continuity and decay of the kernels -/

private theorem continuousOn_lerchEvenKernel (a c : ℝ) :
    ContinuousOn (lerchEvenKernel a c) (Ioi 0) := by
  refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  have heq : (fun y : ℝ ↦ cexp (-π * c ^ 2 * y) * jacobiTheta₂ (a + c * I * y) (I * y)) =ᶠ[𝓝 x]
      lerchEvenKernel a c := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (lerchEvenKernel_eq_jacobiTheta₂ a c hy).symm
  refine ContinuousAt.congr ?_ heq
  have hθ := continuousAt_jacobiTheta₂ (a + c * I * x) (τ := I * x) (by simpa using hx)
  exact (by fun_prop : ContinuousAt (fun y : ℝ ↦ cexp (-π * c ^ 2 * y)) x).mul
    (hθ.comp (f := fun y : ℝ ↦ ((a : ℂ) + c * I * y, I * y)) (by fun_prop))

private theorem continuousOn_lerchOddKernel (a c : ℝ) :
    ContinuousOn (lerchOddKernel a c) (Ioi 0) := by
  refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  have heq : (fun y : ℝ ↦ cexp (-π * c ^ 2 * y) *
      (jacobiTheta₂' (a + c * I * y) (I * y) / (2 * π * I) +
        c * jacobiTheta₂ (a + c * I * y) (I * y))) =ᶠ[𝓝 x] lerchOddKernel a c := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (lerchOddKernel_eq_jacobiTheta₂ a c hy).symm
  refine ContinuousAt.congr ?_ heq
  have hf : ContinuousAt (fun y : ℝ ↦ ((a : ℂ) + c * I * y, I * y)) x := by fun_prop
  have hθ := (continuousAt_jacobiTheta₂ (a + c * I * x) (τ := I * x) (by simpa using hx)).comp
    (f := fun y : ℝ ↦ ((a : ℂ) + c * I * y, I * y)) hf
  have hθ' := (continuousAt_jacobiTheta₂' (a + c * I * x) (τ := I * x) (by simpa using hx)).comp
    (f := fun y : ℝ ↦ ((a : ℂ) + c * I * y, I * y)) hf
  exact (by fun_prop : ContinuousAt (fun y : ℝ ↦ cexp (-π * c ^ 2 * y)) x).mul
    ((hθ'.div_const _).add (continuousAt_const.mul hθ))

/-- The even kernel is dominated by the Hurwitz kernel bound `∑ e^{-π(n+c)²x}`. -/
private theorem norm_lerchEvenKernel_le (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖lerchEvenKernel a c x‖ ≤ HurwitzKernelBounds.F_int 0 c x := by
  simp only [HurwitzKernelBounds.F_int, Function.Periodic.lift_coe]
  refine tsum_of_norm_bounded (HurwitzKernelBounds.summable_f_int 0 c hx).hasSum fun n ↦ ?_
  rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    HurwitzKernelBounds.f_int, pow_zero, one_mul]
  simp

/-- The odd kernel is dominated by the Hurwitz kernel bound `∑ |n+c| e^{-π(n+c)²x}`. -/
private theorem norm_lerchOddKernel_le (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖lerchOddKernel a c x‖ ≤ HurwitzKernelBounds.F_int 1 c x := by
  simp only [HurwitzKernelBounds.F_int, Function.Periodic.lift_coe]
  refine tsum_of_norm_bounded (HurwitzKernelBounds.summable_f_int 1 c hx).hasSum fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_exp, ← ofReal_intCast, ← ofReal_add, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, HurwitzKernelBounds.f_int, pow_one]
  simp

/-- For `c ∉ ℤ` the even kernel decays faster than every power at infinity. -/
private theorem isBigO_atTop_lerchEvenKernel (a : ℝ) {c : ℝ} (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0)
    (r : ℝ) : (fun x ↦ lerchEvenKernel a c x - 0) =O[atTop] (· ^ r) := by
  have hc' : (c : UnitAddCircle) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hc (-n) (by simp [← hn])
  obtain ⟨p, hp, h⟩ := HurwitzKernelBounds.isBigO_atTop_F_int_zero_sub c
  simp only [hc', ite_false, sub_zero] at h
  simp only [sub_zero]
  refine (IsBigO.of_bound 1 ?_).trans (h.trans (isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO)
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (norm_lerchEvenKernel_le a c hx).trans (by rw [one_mul]; exact le_norm_self _)

/-- The odd kernel decays faster than every power at infinity. -/
private theorem isBigO_atTop_lerchOddKernel (a c r : ℝ) :
    (fun x ↦ lerchOddKernel a c x - 0) =O[atTop] (· ^ r) := by
  obtain ⟨p, hp, h⟩ := HurwitzKernelBounds.isBigO_atTop_F_int_one c
  simp only [sub_zero]
  refine (IsBigO.of_bound 1 ?_).trans (h.trans (isLittleO_exp_neg_mul_rpow_atTop hp r).isBigO)
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (norm_lerchOddKernel_le a c hx).trans (by rw [one_mul]; exact le_norm_self _)

/-! ### The Mellin functional-equation pairs -/

/-- The even kernel and its dual kernel form a strong FE-pair of weight `1 / 2` when neither `c`
nor `a` is an integer. -/
private noncomputable def lerchEvenFEPair {a c : ℝ} (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0)
    (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0) : WeakFEPair ℂ where
  f := lerchEvenKernel a c
  g := lerchEvenKernel c (-a)
  k := 1 / 2
  ε := cexp (-2 * π * I * a * c)
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_lerchEvenKernel a c).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_lerchEvenKernel c (-a)).locallyIntegrableOn measurableSet_Ioi
  hk := one_half_pos
  hε := Complex.exp_ne_zero _
  h_feq x hx := by rw [lerchEvenKernel_functional_equation a c hx, smul_eq_mul]
  hf_top := isBigO_atTop_lerchEvenKernel a hc
  hg_top := isBigO_atTop_lerchEvenKernel c fun n h ↦ ha (-n) (by push_cast; linarith)

private theorem isStrongFEPair_lerchEvenFEPair {a c : ℝ} (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0)
    (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0) : IsStrongFEPair (lerchEvenFEPair ha hc) :=
  ⟨rfl, rfl⟩

/-- The odd kernel and its dual kernel form a strong FE-pair of weight `3 / 2` for all `a, c`. -/
private noncomputable def lerchOddFEPair (a c : ℝ) : WeakFEPair ℂ where
  f := lerchOddKernel a c
  g := lerchOddKernel c (-a)
  k := 3 / 2
  ε := -I * cexp (-2 * π * I * a * c)
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_lerchOddKernel a c).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_lerchOddKernel c (-a)).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _)
  h_feq x hx := by rw [lerchOddKernel_functional_equation a c hx, smul_eq_mul]
  hf_top := isBigO_atTop_lerchOddKernel a c
  hg_top := isBigO_atTop_lerchOddKernel c (-a)

private theorem isStrongFEPair_lerchOddFEPair (a c : ℝ) : IsStrongFEPair (lerchOddFEPair a c) :=
  ⟨rfl, rfl⟩

/-! ### The completed even and odd Lerch zeta functions -/

/-- The completed even Lerch zeta function `Λ₊(s, a, c)`, the Mellin transform of the even Lerch
kernel at `s / 2`. For `0 < c < 1` and `1 < re s` it equals
`π^{-s/2} Γ(s/2) (L(s, a, c) + e^{-2πia} L(s, 1 - a, 1 - c))`
(`completedLerchZetaEven_eq_Gammaℝ_mul`), and when `a` and `c` are not integers it is entire
(`differentiable_completedLerchZetaEven`). -/
noncomputable def completedLerchZetaEven (s : ℂ) (a c : ℝ) : ℂ :=
  mellin (lerchEvenKernel a c) (s / 2)

/-- The definition of `completedLerchZetaEven` as a Mellin transform. -/
theorem completedLerchZetaEven_def (s : ℂ) (a c : ℝ) :
    completedLerchZetaEven s a c = mellin (lerchEvenKernel a c) (s / 2) := (rfl)

/-- The completed odd Lerch zeta function `Λ₋(s, a, c)`, the Mellin transform of the odd Lerch
kernel at `(s + 1) / 2`. For `0 < c < 1` and `1 < re s` it equals
`π^{-(s+1)/2} Γ((s+1)/2) (L(s, a, c) - e^{-2πia} L(s, 1 - a, 1 - c))`
(`completedLerchZetaOdd_eq_Gammaℝ_mul`), and it is entire for all real `a, c`
(`differentiable_completedLerchZetaOdd`). -/
noncomputable def completedLerchZetaOdd (s : ℂ) (a c : ℝ) : ℂ :=
  mellin (lerchOddKernel a c) ((s + 1) / 2)

/-- The definition of `completedLerchZetaOdd` as a Mellin transform. -/
theorem completedLerchZetaOdd_def (s : ℂ) (a c : ℝ) :
    completedLerchZetaOdd s a c = mellin (lerchOddKernel a c) ((s + 1) / 2) := (rfl)

/-- The completed even Lerch zeta function is entire when `a` and `c` are not integers. -/
theorem differentiable_completedLerchZetaEven {a c : ℝ} (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0)
    (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0) : Differentiable ℂ (completedLerchZetaEven · a c) := by
  have h := (isStrongFEPair_lerchEvenFEPair ha hc).differentiable_Λ
  rw [(isStrongFEPair_lerchEvenFEPair ha hc).Λ_eq] at h
  exact h.comp (differentiable_id.div_const 2)

/-- The completed odd Lerch zeta function is entire. -/
theorem differentiable_completedLerchZetaOdd (a c : ℝ) :
    Differentiable ℂ (completedLerchZetaOdd · a c) := by
  have h := (isStrongFEPair_lerchOddFEPair a c).differentiable_Λ
  rw [(isStrongFEPair_lerchOddFEPair a c).Λ_eq] at h
  exact h.comp ((differentiable_id.add_const 1).div_const 2)

/-- The even Lerch functional equation in the form produced by the dual kernel:
`Λ₊(1 - s, a, c) = e^{-2πiac} Λ₊(s, c, -a)`. -/
theorem completedLerchZetaEven_one_sub (s : ℂ) {a c : ℝ} (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0)
    (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0) :
    completedLerchZetaEven (1 - s) a c =
      cexp (-2 * π * I * a * c) * completedLerchZetaEven s c (-a) := by
  have hP := isStrongFEPair_lerchEvenFEPair ha hc
  have h := (lerchEvenFEPair ha hc).functional_equation (s / 2)
  have hk : ((lerchEvenFEPair ha hc).k : ℂ) - s / 2 = (1 - s) / 2 := by
    rw [show (lerchEvenFEPair ha hc).k = 1 / 2 from rfl]
    push_cast
    ring
  rw [hP.Λ_eq, hP.symm_Λ_eq, smul_eq_mul, hk] at h
  rw [completedLerchZetaEven_def, completedLerchZetaEven_def]
  -- The pair's `f`, `g` and `ε` are the two kernels and the root number by definition.
  exact h

/-- The odd Lerch functional equation in the form produced by the dual kernel:
`Λ₋(1 - s, a, c) = -i e^{-2πiac} Λ₋(s, c, -a)`. -/
theorem completedLerchZetaOdd_one_sub (s : ℂ) (a c : ℝ) :
    completedLerchZetaOdd (1 - s) a c =
      -I * cexp (-2 * π * I * a * c) * completedLerchZetaOdd s c (-a) := by
  have hP := isStrongFEPair_lerchOddFEPair a c
  have h := (lerchOddFEPair a c).functional_equation ((s + 1) / 2)
  have hk : ((lerchOddFEPair a c).k : ℂ) - (s + 1) / 2 = (1 - s + 1) / 2 := by
    rw [show (lerchOddFEPair a c).k = 3 / 2 from rfl]
    push_cast
    ring
  rw [hP.Λ_eq, hP.symm_Λ_eq, smul_eq_mul, hk] at h
  rw [completedLerchZetaOdd_def, completedLerchZetaOdd_def]
  -- The pair's `f`, `g` and `ε` are the two kernels and the root number by definition.
  exact h

/-- **The even Lerch functional equation**:
`Λ₊(s, a, c) = e^{-2πiac} Λ₊(1 - s, 1 - c, a)` when `a` and `c` are not integers. -/
theorem completedLerchZetaEven_functional_equation (s : ℂ) {a c : ℝ}
    (ha : ∀ n : ℤ, (n : ℝ) + a ≠ 0) (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0) :
    completedLerchZetaEven s a c =
      cexp (-2 * π * I * a * c) * completedLerchZetaEven (1 - s) (1 - c) a := by
  have hk : lerchEvenKernel (1 - c) a = lerchEvenKernel c (-a) := by
    ext x
    rw [← lerchEvenKernel_neg_neg, ← lerchEvenKernel_add_intCast_left _ _ _ 1]
    congr 1
    push_cast
    ring
  simpa only [sub_sub_cancel, completedLerchZetaEven_def, hk] using
    completedLerchZetaEven_one_sub (1 - s) ha hc

/-- **The odd Lerch functional equation**:
`Λ₋(s, a, c) = i e^{-2πiac} Λ₋(1 - s, 1 - c, a)`. -/
theorem completedLerchZetaOdd_functional_equation (s : ℂ) (a c : ℝ) :
    completedLerchZetaOdd s a c =
      I * cexp (-2 * π * I * a * c) * completedLerchZetaOdd (1 - s) (1 - c) a := by
  have hk : lerchOddKernel (1 - c) a = fun x ↦ -lerchOddKernel c (-a) x := by
    ext x
    rw [← lerchOddKernel_add_intCast_left c _ _ (-1), ← lerchOddKernel_neg_neg, neg_neg]
    congr 1
    push_cast
    ring
  have h := completedLerchZetaOdd_one_sub (1 - s) a c
  rw [sub_sub_cancel] at h
  rw [h, completedLerchZetaOdd_def, completedLerchZetaOdd_def, hk]
  simp only [mellin, smul_neg, MeasureTheory.integral_neg]
  ring

/-! ### Dirichlet series in the half-plane of convergence -/

/-- The completed even Lerch zeta function as a Dirichlet series over `ℤ` for `1 < re s`. -/
theorem hasSum_int_completedLerchZetaEven (a : ℝ) {c : ℝ} (hc : ∀ n : ℤ, (n : ℝ) + c ≠ 0)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ ↦ Gammaℝ s * cexp (2 * π * I * n * a) / (↑|(n : ℝ) + c| : ℂ) ^ s)
      (completedLerchZetaEven s a c) := by
  rw [completedLerchZetaEven_def]
  refine hasSum_mellin_pi_mul_sq (zero_lt_one.trans hs) (fun t ht ↦ ?_)
    (by simpa [norm_exp] using (Real.summable_one_div_int_add_rpow c s.re).mpr hs)
  refine (hasSum_lerchEvenKernel a c ht).congr_fun fun n ↦ ?_
  simp only [hc n, ite_false]

/-- The completed odd Lerch zeta function as a Dirichlet series over `ℤ` for `1 < re s`. -/
theorem hasSum_int_completedLerchZetaOdd (a c : ℝ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ ↦ Gammaℝ (s + 1) * cexp (2 * π * I * n * a) *
      SignType.sign ((n : ℝ) + c) / (↑|(n : ℝ) + c| : ℂ) ^ s)
      (completedLerchZetaOdd s a c) := by
  rw [completedLerchZetaOdd_def]
  refine hasSum_mellin_pi_mul_sq' (zero_lt_one.trans hs) (fun t ht ↦ ?_)
    (by simpa [norm_exp] using (Real.summable_one_div_int_add_rpow c s.re).mpr hs)
  refine (hasSum_lerchOddKernel a c ht).congr_fun fun n ↦ ?_
  push_cast
  ring_nf

/-- A term `n = k ≥ 0` of the Dirichlet series over `ℤ` is the `k`-th term of `L(s, a, c)`. -/
private theorem lerch_term_natCast (a : ℝ) {c : ℝ} (hc : 0 < c) (s : ℂ) (k : ℕ) :
    cexp (2 * π * I * ((k : ℤ) : ℂ) * a) / (↑|((k : ℤ) : ℝ) + c| : ℂ) ^ s =
      cexp (2 * π * I * k * a) * cexp (-s * Complex.log (k + c)) ∧
    SignType.sign (((k : ℤ) : ℝ) + c) = 1 := by
  have hpos : 0 < (k : ℝ) + c := by positivity
  simp only [Int.cast_natCast, abs_of_pos hpos, sign_pos hpos, and_true]
  rw [div_eq_mul_inv, ← cpow_neg, cpow_def_of_ne_zero (by exact_mod_cast hpos.ne')]
  push_cast
  ring_nf

/-- A term `n = -(k + 1) < 0` of the Dirichlet series over `ℤ` is `e^{-2πia}` times the `k`-th
term of `L(s, 1 - a, 1 - c)`. -/
private theorem lerch_term_neg_natCast_add_one (a : ℝ) {c : ℝ} (hc : c < 1) (s : ℂ) (k : ℕ) :
    cexp (2 * π * I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * a) /
        (↑|((-((k : ℤ) + 1) : ℤ) : ℝ) + c| : ℂ) ^ s =
      cexp (-2 * π * I * a) *
        (cexp (2 * π * I * k * (1 - a)) * cexp (-s * Complex.log (k + (1 - c)))) ∧
    SignType.sign (((-((k : ℤ) + 1) : ℤ) : ℝ) + c) = -1 := by
  have hneg : ((-((k : ℤ) + 1) : ℤ) : ℝ) + c < 0 := by
    push_cast
    linarith [k.cast_nonneg (α := ℝ)]
  have habs : |((-((k : ℤ) + 1) : ℤ) : ℝ) + c| = k + (1 - c) := by
    rw [abs_of_neg hneg]
    push_cast
    ring
  refine ⟨?_, sign_neg hneg⟩
  have hpos : (0 : ℝ) < k + (1 - c) := by linarith [k.cast_nonneg (α := ℝ)]
  have he : cexp (2 * π * I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * a) =
      cexp (-2 * π * I * a) * cexp (2 * π * I * k * (1 - a)) := by
    rw [← Complex.exp_add, show -2 * π * I * a + 2 * π * I * k * (1 - a) =
      2 * π * I * ((-((k : ℤ) + 1) : ℤ) : ℂ) * a + k * (2 * π * I) by push_cast; ring,
      Complex.exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
  rw [habs, div_eq_mul_inv, ← cpow_neg, cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), he]
  push_cast
  ring_nf

/-- For `0 < c < 1` and `1 < re s`,
`Λ₊(s, a, c) = π^{-s/2} Γ(s/2) (L(s, a, c) + e^{-2πia} L(s, 1 - a, 1 - c))`. -/
theorem completedLerchZetaEven_eq_Gammaℝ_mul (a : ℝ) {c : ℝ} (hc : c ∈ Ioo 0 1) {s : ℂ}
    (hs : 1 < s.re) :
    completedLerchZetaEven s a c =
      Gammaℝ s * (lerchZeta s a c + cexp (-2 * π * I * a) * lerchZeta s (1 - a) (1 - c)) := by
  have hc' (n : ℤ) : (n : ℝ) + c ≠ 0 := by
    intro hn
    have h1 : (n : ℝ) < 0 := by linarith [hc.1]
    have h2 : (-1 : ℝ) < n := by linarith [hc.2]
    norm_cast at h1 h2
    omega
  refine (hasSum_int_completedLerchZetaEven a hc' hs).unique ?_
  rw [mul_add, ← mul_assoc]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · refine ((hasSum_lerchZeta_of_im_nonneg hs (by simp) c).mul_left (Gammaℝ s)).congr_fun
      fun k ↦ ?_
    rw [mul_div_assoc, (lerch_term_natCast a hc.1 s k).1]
  · refine ((hasSum_lerchZeta_of_im_nonneg hs (by simp) (1 - c)).mul_left
      (Gammaℝ s * cexp (-2 * π * I * a))).congr_fun fun k ↦ ?_
    rw [mul_div_assoc, (lerch_term_neg_natCast_add_one a hc.2 s k).1]
    ring

/-- For `0 < c < 1` and `1 < re s`,
`Λ₋(s, a, c) = π^{-(s+1)/2} Γ((s+1)/2) (L(s, a, c) - e^{-2πia} L(s, 1 - a, 1 - c))`. -/
theorem completedLerchZetaOdd_eq_Gammaℝ_mul (a : ℝ) {c : ℝ} (hc : c ∈ Ioo 0 1) {s : ℂ}
    (hs : 1 < s.re) :
    completedLerchZetaOdd s a c =
      Gammaℝ (s + 1) *
        (lerchZeta s a c - cexp (-2 * π * I * a) * lerchZeta s (1 - a) (1 - c)) := by
  refine (hasSum_int_completedLerchZetaOdd a c hs).unique ?_
  rw [sub_eq_add_neg, mul_add, ← neg_mul, ← mul_assoc]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · refine ((hasSum_lerchZeta_of_im_nonneg hs (by simp) c).mul_left (Gammaℝ (s + 1))).congr_fun
      fun k ↦ ?_
    obtain ⟨h, hsign⟩ := lerch_term_natCast a hc.1 s k
    rw [hsign, SignType.coe_one, mul_one, mul_div_assoc, h]
  · refine ((hasSum_lerchZeta_of_im_nonneg hs (by simp) (1 - c)).mul_left
      (Gammaℝ (s + 1) * -cexp (-2 * π * I * a))).congr_fun fun k ↦ ?_
    obtain ⟨h, hsign⟩ := lerch_term_neg_natCast_add_one a hc.2 s k
    rw [hsign, SignType.coe_neg_one, mul_neg_one, neg_div, mul_div_assoc, h]
    ring

end TauCeti
