/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.ThetaShift.Basic
public import TauCeti.RingTheory.Polynomial.Eulerian
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Topology.Algebra.GroupWithZero

/-!
# Shifted Euler operator on `(1 - z)⁻¹` and nonpositive rational forms

Iterating the shifted Euler differential operator `f ↦ (w ↦ w * deriv f w + c * f w)` on
`w ↦ (1 - w)⁻¹` produces the rational functions
`(shiftedEulerianPolynomial c m).eval z / (1 - z) ^ (m + 1)`.
Because `shiftedEulerianPolynomial c m` evaluates to `m!` at `z = 1` independently of `c`,
removing the pole factor `(1 - z) ^ (m + 1)` yields the nonzero limit `m!` as `z → 1`, so no
totalized iterate is continuous at `1` and the rational identity holds for all `z, c : ℂ` including
at the pole `z = 1`. Moreover, the rational function `(z, c) ↦ P_m(z; c) / (1 - z) ^ (m + 1)` is
jointly analytic on `{p : ℂ × ℂ | p.1 ≠ 1}`.

## Main declarations

* `TauCeti.shiftedEulerOp`, `TauCeti.shiftedEulerOp_apply`: the shifted Euler differential
  operator `f ↦ (w ↦ w * deriv f w + c * f w)`.
* `TauCeti.shiftedEulerOp_eq_thetaShift`: it is the operator `Complex.thetaShift c`.
* `Filter.EventuallyEq.iterate_shiftedEulerOp`: its iterates only depend on germs.
* `TauCeti.tendsto_one_sub_pow_mul_iterate_shiftedEulerOp_inv_one_sub_nhdsNE_one`:
  punctured pole limit `(1 - z) ^ (m + 1) * F_m(z) → m!` as `z → 1` (`z ≠ 1`).
* `TauCeti.iterate_shiftedEulerOp_inv_one_sub`: rational formula for all `z, c : ℂ`, including
  the totalized pole `z = 1`.
* `TauCeti.analyticOnNhd_iterate_shiftedEulerOp`: iterating `shiftedEulerOp` in one coordinate
  preserves joint analyticity.
* `TauCeti.analyticOnNhd_shiftedEulerianPolynomial_div`: joint analyticity of
  `(z, c) ↦ (shiftedEulerianPolynomial c m).eval z / (1 - z) ^ (m + 1)` on `{p | p.1 ≠ 1}`.

## References

* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §1.1, (2)–(3), p. 50.
* J. C. Lagarias and W.-C. W. Li, *The Lerch zeta function III. Polylogarithms and special values*,
  arXiv:1506.06161, §5, Theorem 5.1.
* The rational-form induction, pole limit, and totalized-pole argument are adapted from
  `TauCeti/Analysis/SpecialFunctions/Polylogarithm/Nonpositive.lean`.
-/

public section

open Filter Polynomial Topology

namespace TauCeti

/-- Shifted Euler differential operator `f ↦ (w ↦ w * deriv f w + c * f w)`. -/
noncomputable def shiftedEulerOp (c : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  w * deriv f w + c * f w

/-- Pointwise evaluation of `shiftedEulerOp`. -/
@[simp]
theorem shiftedEulerOp_apply (c : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    shiftedEulerOp c f w = w * deriv f w + c * f w := by rfl

/-- The shifted Euler operator `shiftedEulerOp c` is the operator `ϑ + c`,
`ϑ = z d/dz`. -/
theorem shiftedEulerOp_eq_thetaShift (c : ℂ) :
    shiftedEulerOp c = Complex.thetaShift c := by
  funext g z
  rw [shiftedEulerOp_apply, Complex.thetaShift_apply]

/-- Iterates of `shiftedEulerOp c` depend only on the germ of their argument: if `f` and `g` agree
near `z`, so do `(shiftedEulerOp c)^[k] f` and `(shiftedEulerOp c)^[k] g`. -/
theorem _root_.Filter.EventuallyEq.iterate_shiftedEulerOp {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) (c : ℂ) (k : ℕ) :
    (shiftedEulerOp c)^[k] f =ᶠ[𝓝 z] (shiftedEulerOp c)^[k] g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    filter_upwards [ih.eventuallyEq_nhds] with w hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', shiftedEulerOp_apply,
      shiftedEulerOp_apply, hw.deriv_eq, hw.eq_of_nhds]

/-- Rational formula for the `m`-fold shifted Euler derivative of `(1 - w)⁻¹` away from `z = 1`.
-/
private theorem iterate_shiftedEulerOp_inv_one_sub_of_ne_one (m : ℕ) {z : ℂ} (hz : z ≠ 1)
    (c : ℂ) :
    ((shiftedEulerOp c)^[m]) (fun w => (1 - w)⁻¹) z =
      (shiftedEulerianPolynomial c m).eval z / (1 - z) ^ (m + 1) := by
  induction m generalizing z with
  | zero => simp [div_eq_mul_inv]
  | succ m ih =>
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hloc : ((shiftedEulerOp c)^[m]) (fun w => (1 - w)⁻¹) =ᶠ[𝓝 z]
        fun w => (shiftedEulerianPolynomial c m).eval w / (1 - w) ^ (m + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw; exact ih hw
    have hd := ((shiftedEulerianPolynomial c m).hasDerivAt z).div
      (((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).pow (m + 1)) (pow_ne_zero (m + 1) hne)
    rw [Function.iterate_succ_apply', shiftedEulerOp_apply,
      (hd.congr_of_eventuallyEq hloc).deriv, ih hz]
    simp only [shiftedEulerianPolynomial_succ, pow_succ, eval_add, eval_mul, eval_C, eval_X,
      eval_sub, eval_one, Pi.pow_apply, Pi.sub_apply, id_eq, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]
    field_simp; ring

/-- Removing the pole `(1 - z) ^ (m + 1)` at `z = 1` of the `m`-th iterated shifted Euler
derivative yields the nonzero residue-like limit `m!` independently of `c`. -/
theorem tendsto_one_sub_pow_mul_iterate_shiftedEulerOp_inv_one_sub_nhdsNE_one (m : ℕ) (c : ℂ) :
    Tendsto (fun z : ℂ => (1 - z) ^ (m + 1) * ((shiftedEulerOp c)^[m]) (fun w => (1 - w)⁻¹) z)
      (𝓝[≠] 1) (𝓝 (m.factorial : ℂ)) := by
  have h : Tendsto (fun z : ℂ => (shiftedEulerianPolynomial c m).eval z)
      (𝓝[≠] 1) (𝓝 (m.factorial : ℂ)) := by
    simpa only [shiftedEulerianPolynomial_eval_one] using
      (shiftedEulerianPolynomial c m).continuous.continuousAt
        |>.tendsto.mono_left (nhdsWithin_le_nhds (a := (1 : ℂ)) (s := {1}ᶜ))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z ≠ 1 := by simpa using hz
  have : 1 - z ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [iterate_shiftedEulerOp_inv_one_sub_of_ne_one m hne c]; field_simp

/-- Closed rational form of the `m`-fold shifted Euler derivative of `(1 - w)⁻¹` for all `z, c : ℂ`,
including at the totalized pole `z = 1` where both sides vanish. -/
theorem iterate_shiftedEulerOp_inv_one_sub (m : ℕ) (z c : ℂ) :
    ((shiftedEulerOp c)^[m]) (fun w => (1 - w)⁻¹) z =
      (shiftedEulerianPolynomial c m).eval z / (1 - z) ^ (m + 1) := by
  by_cases hz : z = 1
  · subst z
    induction m with
    | zero => simp
    | succ m ih =>
      -- at the pole the `m`-th iterate is not continuous, so its derivative is `0`
      have hnc : ¬ ContinuousAt ((shiftedEulerOp c)^[m] fun w : ℂ ↦ (1 - w)⁻¹) 1 :=
        not_continuousAt_of_tendsto_mul_nhdsNE (g := fun z : ℂ ↦ (1 - z) ^ (m + 1))
          ((continuous_const.sub continuous_id).pow (m + 1)).continuousAt (by simp)
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
          (tendsto_one_sub_pow_mul_iterate_shiftedEulerOp_inv_one_sub_nhdsNE_one m c)
      rw [Function.iterate_succ_apply', shiftedEulerOp_apply,
        deriv_zero_of_not_differentiableAt (mt DifferentiableAt.continuousAt hnc), ih]
      simp
  · exact iterate_shiftedEulerOp_inv_one_sub_of_ne_one m hz c

/-- Iterating `shiftedEulerOp c` in the middle coordinate preserves joint analyticity: if `F` is
analytic on an open `U ⊆ ℂ × ℂ × ℂ`, so is
`(s, z, c) ↦ (shiftedEulerOp c)^[k] (fun w => F (s, w, c)) z`. -/
theorem analyticOnNhd_iterate_shiftedEulerOp {U : Set (ℂ × ℂ × ℂ)} (hU : IsOpen U)
    {F : ℂ × ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U) (k : ℕ) :
    AnalyticOnNhd ℂ (fun p => (shiftedEulerOp p.2.2)^[k] (fun w => F (p.1, w, p.2.2)) p.2.1) U := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    let G : ℂ × ℂ × ℂ → ℂ := fun p =>
      (shiftedEulerOp p.2.2)^[k] (fun w => F (p.1, w, p.2.2)) p.2.1
    let L : (ℂ × ℂ × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0, 1, 0)
    have hstep : ∀ p ∈ U, p.2.1 * L (fderiv ℂ G p) + p.2.2 * G p =
        (shiftedEulerOp p.2.2)^[k + 1] (fun w => F (p.1, w, p.2.2)) p.2.1 := by
      intro p hp
      have hline : HasDerivAt (fun w : ℂ => ((p.1, w, p.2.2) : ℂ × ℂ × ℂ)) (0, 1, 0) p.2.1 :=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
      have hG : HasFDerivAt G (fderiv ℂ G p) p := (ih p hp).differentiableAt.hasFDerivAt
      -- Elaborating the composite before comparing it with the stated slice avoids a failed
      -- higher-order unification of `G ∘ (p.1, ·, p.2.2)` against `fun w => G (p.1, w, p.2.2)`.
      have hd : HasDerivAt (fun w => G (p.1, w, p.2.2)) (L (fderiv ℂ G p)) p.2.1 := by
        have h := hG.comp_hasDerivAt_of_eq p.2.1 hline rfl
        exact h
      rw [Function.iterate_succ_apply', shiftedEulerOp_apply, hd.deriv]
    refine AnalyticOnNhd.congr hU (fun p hp => ?_) hstep
    exact ((analyticAt_fst.comp analyticAt_snd).mul
      (L.analyticAt _ |>.comp (ih.fderiv p hp))).add ((analyticAt_snd.comp analyticAt_snd).mul
        (ih p hp))

/-- The rational nonpositive-integer continuation `(z, c) ↦ P_m(z; c) / (1 - z) ^ (m + 1)` is
jointly analytic on `{p : ℂ × ℂ | p.1 ≠ 1}` across all `c ∈ ℂ`. -/
theorem analyticOnNhd_shiftedEulerianPolynomial_div (m : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ => (shiftedEulerianPolynomial p.2 m).eval p.1 / (1 - p.1) ^ (m + 1))
      {p : ℂ × ℂ | p.1 ≠ 1} := by
  have hU : IsOpen {p : ℂ × ℂ × ℂ | p.2.1 ≠ 1} := isOpen_ne.preimage continuous_snd.fst
  have hinv : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => (1 - p.2.1)⁻¹) {p | p.2.1 ≠ 1} :=
    DifferentiableOn.analyticOnNhd_of_finiteDimensional
      (((differentiableOn_const (1 : ℂ)).sub differentiable_snd.fst.differentiableOn).inv
        fun p hp => sub_ne_zero.mpr (Ne.symm hp)) hU
  refine AnalyticOnNhd.congr (isOpen_ne.preimage continuous_fst) (fun p hp => ?_)
    fun p _ => iterate_shiftedEulerOp_inv_one_sub m p.1 p.2
  exact (analyticOnNhd_iterate_shiftedEulerOp hU hinv m (0, p.1, p.2) hp).comp
    (f := fun q : ℂ × ℂ => ((0, q.1, q.2) : ℂ × ℂ × ℂ)) (analyticAt_const.prod analyticAt_id)

end TauCeti
