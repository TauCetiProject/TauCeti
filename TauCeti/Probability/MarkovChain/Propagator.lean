/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Order.ProjIcc

/-!
# The propagator of time-dependent rates

For a continuous rate function `Q : ℝ → Matrix S S ℝ` on a finite set `S`, the propagator
`propagator Q s t` is the solution of the forward equation `∂ₜ P(s, t) = P(s, t) Q(t)` with
`P(s, s) = 1`. It is the Dyson series (time-ordered exponential) of the shifted path
`r ↦ Q (s + r)` at time `t - s`, computed in the matrix algebra with the `L∞` operator norm.
Apart from the unfolding lemma `propagator_def`, the statements below involve no norm on
matrices.

For a time-inhomogeneous continuous-time Markov chain with jump rates `Q`, rows index the
starting state and, for `s ≤ t`, `propagator Q s t` is the transition matrix from time `s` to
time `t`: a row vector of masses `p` solving `p' = p ᵥ* Q` on an interval `[a, b]` is
`p t = p a ᵥ* propagator Q a t` there. For `t < s` the propagator is defined as well: for continuous
rates it is the inverse `P(t, s)⁻¹` of the forward propagator, and in general it is not a transition
matrix.

## Main definitions

* `TauCeti.Probability.propagator Q s t`: the propagator of the rate function `Q`.

## Main results

* `TauCeti.Probability.propagator_self`: `P(s, s) = 1`.
* `TauCeti.Probability.propagator_congr`: locality, `P(s, t)` depends only on the rates on
  `[[s, t]]`.
* `TauCeti.Probability.hasDerivAt_propagator_right_apply`: the forward equation
  `∂ₜ P(s, t) = P(s, t) Q(t)`, entry by entry, at every time; `hasDerivAt_propagator_right` is
  the same equation for the matrix-valued function.
* `TauCeti.Probability.hasDerivAt_vecMul_propagator`: for continuous rates, every initial row
  vector `p` gives a solution `t ↦ p ᵥ* P(s, t)` of the forward equation.
* `TauCeti.Probability.propagator_mul_propagator`: the composition law
  `P(r, s) P(s, t) = P(r, t)` for all real `r`, `s`, `t`, in any order;
  `TauCeti.Probability.ringInverse_propagator`: `P(s, t)⁻¹ = P(t, s)`.
* `TauCeti.Probability.hasDerivAt_propagator_left_apply`: the backward equation
  `∂ₛ P(s, t) = -Q(s) P(s, t)`, entry by entry, at every time; `hasDerivAt_propagator_left` is
  the same equation for the matrix-valued function.
* `TauCeti.Probability.hasDerivWithinAt_propagator_left_apply`: the backward equation within
  `[a, b]` for rates continuous only on `[a, b]`.
* `TauCeti.Probability.eq_vecMul_propagator`: for rates continuous on `[a, b]`, a row vector
  solving `p' = p ᵥ* Q` within `[a, b]` is `p t = p a ᵥ* P(a, t)` on `[a, b]`;
  `TauCeti.Probability.eq_mul_propagator` is the same for matrix solutions of `M' = M Q`.
* `TauCeti.Probability.propagator_mulVec_one`: if the rows of the rates sum to zero between `s`
  and `t`, the rows of `P(s, t)` sum to one, in either order of the times.
* `TauCeti.Probability.propagator_mem_rowStochastic`: if `s ≤ t`, `Q` is continuous on `[s, t]`
  and `Q r` is a Q-matrix for every `r ∈ [s, t]`, then `P(s, t)` is a stochastic matrix.
* `TauCeti.Probability.propagator_smul_const`: rates `a r • A` with `a` continuous between `s`
  and `t` have the propagator `exp ((∫ r in s..t, a r) • A)`; in particular
  `TauCeti.Probability.propagator_const`: for constant rates `A`, `P(s, t) = exp ((t - s) A)`.
* `TauCeti.Probability.propagator_smul_of_isIdempotentElem`: for an idempotent `A`, the
  propagator of the rates `a r • A` is `exp (∫ₛᵗ a) • A + (1 - A)`.

## Implementation notes

The `L∞` operator norm `Matrix.linftyOpNormedRing` induces the product topology on matrices
definitionally, so the continuity hypotheses and the matrix-valued derivatives, stated in the
product topology of `Matrix S S ℝ`, transfer unchanged to and from the normed algebra. Entries
of interval integrals and sums in the normed algebra are read off through the continuous linear
map taking a matrix to one of its entries; entries of the matrix-valued derivatives, which live
in the product topology, are read off by `hasDerivAt_pi`.

The uniqueness on intervals is proved without a Lipschitz estimate: for a solution `p` of the
forward equation, `t ↦ p t ᵥ* P(t, a)` has derivative zero by the backward equation, so it is
constant on `[a, b]`. Rates continuous only on `[a, b]` are first replaced by a continuous
extension (`Set.IccExtend`), which leaves the propagator unchanged by locality.

For stochasticity, `c` is chosen with `Q r + c • 1` entrywise nonnegative on `[s, t]`. The
propagator of `Q + c • 1` is `exp (c (t - s))` times that of `Q`, and its Dyson terms, iterated
integrals over `[0, t - s]` of products of nonnegative matrices, are entrywise nonnegative. The
row sums of `P(s, ·)` have derivative zero between `s` and `t` because the rows of `Q r` sum to
zero.

## References

* A. Campbell et al., *A continuous time framework for discrete denoising models*,
  NeurIPS 2022, arXiv:2205.14987v2, Appendix A (the forward and backward equations for
  time-dependent rates).
-/

public section

open Matrix Set

namespace TauCeti.Probability

variable {S : Type*} [Fintype S] [DecidableEq S]

section Normed

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The propagator `P(s, t)` of a rate function `Q`: the Dyson series of the shifted path
`r ↦ Q (s + r)` at time `t - s`. For continuous `Q` it is the solution of the forward equation
`∂ₜ P(s, t) = P(s, t) Q(t)` with `P(s, s) = 1` (`hasDerivAt_propagator_right_apply`,
`propagator_self`). The matrix algebra carries the `L∞` operator norm. -/
noncomputable def propagator (Q : ℝ → Matrix S S ℝ) (s t : ℝ) : Matrix S S ℝ :=
  TauCeti.dysonSeries (fun r ↦ Q (s + r)) (t - s)

/-- The propagator is the Dyson series of the shifted rates, in the `L∞` operator norm. -/
theorem propagator_def (Q : ℝ → Matrix S S ℝ) (s t : ℝ) :
    propagator Q s t = TauCeti.dysonSeries (fun r ↦ Q (s + r)) (t - s) := (rfl)

/-- The propagator from a time to itself is the identity. -/
@[simp]
theorem propagator_self (Q : ℝ → Matrix S S ℝ) (s : ℝ) : propagator Q s s = 1 := by
  rw [propagator_def, sub_self, TauCeti.dysonSeries_zero]

/-- **Locality.** The propagator `P(s, t)` depends only on the rates on `[[s, t]]`. -/
theorem propagator_congr {Q Q' : ℝ → Matrix S S ℝ} {s t : ℝ} (h : EqOn Q Q' (uIcc s t)) :
    propagator Q s t = propagator Q' s t := by
  have hshift : EqOn (fun r ↦ Q (s + r)) (fun r ↦ Q' (s + r)) (uIcc 0 (t - s)) := by
    intro r hr
    refine h (mem_uIcc.2 ?_)
    rcases mem_uIcc.1 hr with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩]
  rw [propagator_def, propagator_def, TauCeti.dysonSeries_congr hshift]

variable {Q : ℝ → Matrix S S ℝ}

/-- **The forward equation** for the matrix-valued function: for continuous rates,
`t ↦ P(s, t)` has derivative `P(s, t) Q(t)` at every time `t`. The derivative is taken in the
product topology on matrices, so no norm is involved; `hasDerivAt_propagator_right_apply` is the
entrywise form. -/
theorem hasDerivAt_propagator_right (hQ : Continuous Q) (s t : ℝ) :
    HasDerivAt (fun t ↦ propagator Q s t) (propagator Q s t * Q t) t := by
  have hs : Continuous fun r ↦ Q (s + r) := hQ.comp (continuous_const.add continuous_id)
  have h := (TauCeti.hasDerivAt_dysonSeries hs (t - s)).scomp t ((hasDerivAt_id t).sub_const s)
  simp only [Function.comp_def, id, one_smul, add_sub_cancel] at h
  exact h

/-- **Composition law.** For continuous rates, `P(r, s) P(s, t) = P(r, t)` for all real `r`, `s`,
`t`, in any order. In particular `P(s, t)` is invertible with inverse `P(t, s)`
(`ringInverse_propagator`). -/
theorem propagator_mul_propagator (hQ : Continuous Q) (r s t : ℝ) :
    propagator Q r s * propagator Q s t = propagator Q r t := by
  refine congrFun (TauCeti.eq_of_hasDerivAt_mul hQ
    (f := fun t ↦ propagator Q r s * propagator Q s t) (g := propagator Q r) (fun t ↦ ?_)
    (hasDerivAt_propagator_right hQ r) (t₀ := s) (by simp)) t
  simpa only [mul_assoc] using (hasDerivAt_propagator_right hQ s t).const_mul (propagator Q r s)

/-- For continuous rates, the propagator `P(s, t)` is invertible. -/
theorem isUnit_propagator (hQ : Continuous Q) (s t : ℝ) : IsUnit (propagator Q s t) :=
  ⟨⟨propagator Q s t, propagator Q t s, by rw [propagator_mul_propagator hQ, propagator_self],
    by rw [propagator_mul_propagator hQ, propagator_self]⟩, rfl⟩

/-- For continuous rates, the inverse of `P(s, t)` is the propagator `P(t, s)` backward in
time. -/
theorem ringInverse_propagator (hQ : Continuous Q) (s t : ℝ) :
    Ring.inverse (propagator Q s t) = propagator Q t s := by
  rw [← (isUnit_propagator hQ s t).unit_spec, Ring.inverse_unit]
  exact (isUnit_propagator hQ s t).unit.inv_eq_of_mul_eq_one_right
    (by rw [IsUnit.unit_spec, propagator_mul_propagator hQ, propagator_self])

/-- **The backward equation** for the matrix-valued function: for continuous rates,
`s ↦ P(s, t)` has derivative `-Q(s) P(s, t)` at every time `s`. The derivative is taken in the
product topology on matrices, so no norm is involved; `hasDerivAt_propagator_left_apply` is the
entrywise form. -/
theorem hasDerivAt_propagator_left (hQ : Continuous Q) (s t : ℝ) :
    HasDerivAt (fun s ↦ propagator Q s t) (-(Q s * propagator Q s t)) s := by
  -- `P(s, t) = P(0, s)⁻¹ P(0, t)`; differentiate the inverse of a forward solution.
  have hfun : (fun s ↦ propagator Q s t) = fun s ↦ Ring.inverse (propagator Q 0 s) *
      propagator Q 0 t := funext fun r ↦ by
    rw [ringInverse_propagator hQ, propagator_mul_propagator hQ]
  have hu := isUnit_propagator hQ 0 s
  have h := ((hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt s
    (hasDerivAt_propagator_right hQ 0 s)).mul_const (propagator Q 0 t)
  rw [hfun]
  refine h.congr_deriv ?_
  have e : propagator Q s 0 * propagator Q 0 s = 1 := by
    rw [propagator_mul_propagator hQ, propagator_self]
  rw [← Ring.inverse_unit, hu.unit_spec, ringInverse_propagator hQ]
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ← propagator_mul_propagator hQ s 0 t, neg_mul, ← mul_assoc, e, one_mul]

/-- **Rates proportional to a fixed matrix.** If `a` is continuous on the interval between `s`
and `t`, the rates `a r • A` have the propagator `P(s, t) = exp ((∫ r in s..t, a r) • A)`. The
rates commute with each other, so the time-ordered exponential is an ordinary exponential. -/
theorem propagator_smul_const {a : ℝ → ℝ} {s t : ℝ} (ha : ContinuousOn a (uIcc s t))
    (A : Matrix S S ℝ) :
    propagator (fun r ↦ a r • A) s t = NormedSpace.exp ((∫ r in s..t, a r) • A) := by
  -- Replace `a` by a continuous extension from `uIcc s t = Icc (s ⊓ t) (s ⊔ t)`.
  rw [uIcc] at ha
  obtain ⟨a', ha', heq⟩ := ha.exists_continuous_eqOn_Icc
  rw [← uIcc] at heq
  rw [propagator_congr (Q' := fun r ↦ a' r • A) fun r hr ↦ by rw [← heq hr],
    intervalIntegral.integral_congr heq.symm]
  have hQ : Continuous fun r ↦ a' r • A := ha'.smul continuous_const
  refine congrFun (TauCeti.eq_of_hasDerivAt_mul hQ (hasDerivAt_propagator_right hQ s)
    (g := fun t ↦ NormedSpace.exp ((∫ r in s..t, a' r) • A)) (fun t ↦ ?_) (t₀ := s)
    (by simp)) t
  have hint : HasDerivAt (fun t ↦ ∫ r in s..t, a' r) (a' t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha'.intervalIntegrable _ _)
      (ha'.stronglyMeasurableAtFilter _ _) ha'.continuousAt
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (∫ r in s..t, a' r)).scomp t hint
  simp only [Function.comp_def] at h
  rw [mul_smul_comm]
  exact h

/-- **Constant rates.** For a constant rate matrix `A`, `P(s, t) = exp ((t - s) A)`. -/
@[simp]
theorem propagator_const (A : Matrix S S ℝ) (s t : ℝ) :
    propagator (fun _ ↦ A) s t = NormedSpace.exp ((t - s) • A) := by
  simpa using propagator_smul_const (a := fun _ ↦ 1) (s := s) (t := t) continuousOn_const A

/-- **Rates proportional to an idempotent.** If `A` is idempotent and `a` is continuous on the
interval between `s` and `t`, the rates `a r • A` have the propagator
`P(s, t) = exp (∫ r in s..t, a r) • A + (1 - A)`: on the range of `A` the masses are multiplied
by the scalar exponential, and on the range of `1 - A` they are unchanged. -/
theorem propagator_smul_of_isIdempotentElem {a : ℝ → ℝ} {s t : ℝ}
    (ha : ContinuousOn a (uIcc s t)) {A : Matrix S S ℝ} (hA : IsIdempotentElem A) :
    propagator (fun r ↦ a r • A) s t = Real.exp (∫ r in s..t, a r) • A + (1 - A) := by
  have h := hA.exp_smul (𝕂 := ℝ) (∫ r in s..t, a r)
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [propagator_smul_const ha]
  exact h

/-- Shifting the rates by a multiple of the identity multiplies the propagator by an
exponential: `P_{Q + c}(s, t) = exp (c (t - s)) P_Q(s, t)`. -/
private theorem propagator_add_smul_one (hQ : Continuous Q) (c s t : ℝ) :
    propagator (fun r ↦ Q r + c • 1) s t = Real.exp (c * (t - s)) • propagator Q s t := by
  have hR : Continuous fun r ↦ Q r + c • (1 : Matrix S S ℝ) := hQ.add continuous_const
  refine congrFun (TauCeti.eq_of_hasDerivAt_mul hR (hasDerivAt_propagator_right hR s)
    (g := fun t ↦ Real.exp (c * (t - s)) • propagator Q s t) (fun t ↦ ?_) (t₀ := s)
    (by simp)) t
  have he : HasDerivAt (fun t ↦ Real.exp (c * (t - s))) (Real.exp (c * (t - s)) * c) t := by
    simpa using (((hasDerivAt_id t).sub_const s).const_mul c).exp
  refine (he.smul (hasDerivAt_propagator_right hQ s t)).congr_deriv ?_
  simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
  rw [mul_comm (Real.exp _) c]

/-- The `(i, j)` entry, as a continuous linear map on the matrix algebra with the `L∞` operator
norm. -/
private noncomputable def entryCLM (i j : S) : Matrix S S ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)

omit [DecidableEq S] in
private theorem entryCLM_apply (i j : S) (A : Matrix S S ℝ) : entryCLM i j A = A i j := by
  rw [entryCLM, LinearMap.coe_toContinuousLinearMap', entryLinearMap_apply]

/-- The Dyson terms of a continuous path whose values are entrywise nonnegative on `[0, T]` are
entrywise nonnegative on `[0, T]`. -/
private theorem dysonTerm_apply_nonneg {p : ℝ → Matrix S S ℝ} (hp : Continuous p) {T : ℝ}
    (hpos : ∀ r ∈ Icc 0 T, ∀ i j, 0 ≤ p r i j) (n : ℕ) :
    ∀ u ∈ Icc 0 T, ∀ i j, 0 ≤ TauCeti.dysonTerm p n u i j := by
  induction n with
  | zero =>
    intro u _ i j
    rw [TauCeti.dysonTerm_zero]
    exact zero_le_one_elem i j
  | succ n ih =>
    intro u hu i j
    have hint := ((TauCeti.continuous_dysonTerm hp n).mul hp).intervalIntegrable
      (μ := MeasureTheory.volume) 0 u
    -- The entry of the interval integral is the integral of the entry.
    have hentry : (∫ r in 0..u, TauCeti.dysonTerm p n r * p r) i j =
        ∫ r in 0..u, (TauCeti.dysonTerm p n r * p r) i j :=
      calc (∫ r in 0..u, TauCeti.dysonTerm p n r * p r) i j
          = entryCLM i j (∫ r in 0..u, TauCeti.dysonTerm p n r * p r) := (entryCLM_apply ..).symm
        _ = ∫ r in 0..u, entryCLM i j (TauCeti.dysonTerm p n r * p r) :=
          ((entryCLM i j).intervalIntegral_comp_comm hint).symm
        _ = ∫ r in 0..u, (TauCeti.dysonTerm p n r * p r) i j := by simp only [entryCLM_apply]
    rw [TauCeti.dysonTerm_succ, hentry]
    refine intervalIntegral.integral_nonneg hu.1 fun r hr ↦ ?_
    have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hu.2⟩
    rw [Matrix.mul_apply']
    exact dotProduct_nonneg_of_nonneg (fun k ↦ ih r hr' i k) (fun k ↦ hpos r hr' k j)

/-- For continuous rates that are entrywise nonnegative on `[s, t]` with `s ≤ t`, the
propagator `P(s, t)` is entrywise nonnegative. -/
private theorem propagator_apply_nonneg {R : ℝ → Matrix S S ℝ} (hR : Continuous R) {s t : ℝ}
    (hst : s ≤ t) (hpos : ∀ r ∈ Icc s t, ∀ i j, 0 ≤ R r i j) (i j : S) :
    0 ≤ propagator R s t i j := by
  have hp : Continuous fun r ↦ R (s + r) := hR.comp (continuous_const.add continuous_id)
  -- The entries of the Dyson series are the sums of the entries of its terms.
  have hentry : HasSum (fun n ↦ TauCeti.dysonTerm (fun r ↦ R (s + r)) n (t - s) i j)
      (propagator R s t i j) := by
    rw [propagator_def]
    simpa only [entryCLM_apply] using
      (TauCeti.hasSum_dysonSeries hp (t - s)).mapL (entryCLM i j)
  exact hentry.nonneg fun n ↦ dysonTerm_apply_nonneg hp (T := t - s) (fun r hr ↦ hpos (s + r)
    ⟨by linarith [hr.1], by linarith [hr.2]⟩) n (t - s) ⟨sub_nonneg.2 hst, le_rfl⟩ i j

end Normed

variable {Q : ℝ → Matrix S S ℝ}

/-- **The forward equation.** For continuous rates, `t ↦ P(s, t)` has derivative
`P(s, t) Q(t)` at every time `t`, entry by entry. -/
theorem hasDerivAt_propagator_right_apply (hQ : Continuous Q) (s t : ℝ) (i j : S) :
    HasDerivAt (fun t ↦ propagator Q s t i j) ((propagator Q s t * Q t) i j) t :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_propagator_right hQ s t) i) j

/-- For continuous rates, the row vector obtained by evolving `p` from time `s` solves the
forward equation at every time `t`. -/
theorem hasDerivAt_vecMul_propagator (hQ : Continuous Q) (p : S → ℝ) (s t : ℝ) :
    HasDerivAt (fun t ↦ p ᵥ* propagator Q s t) ((p ᵥ* propagator Q s t) ᵥ* Q t) t := by
  simpa only [mulVec_transpose, mulVec_zero, add_zero, vecMul_vecMul] using
    Matrix.hasDerivAt_mulVec_of_entries (A := fun t ↦ (propagator Q s t)ᵀ)
      (A' := (propagator Q s t * Q t)ᵀ)
      (fun i j ↦ hasDerivAt_propagator_right_apply hQ s t j i) (hasDerivAt_const t p)

/-- **The backward equation.** For continuous rates, `s ↦ P(s, t)` has derivative
`-Q(s) P(s, t)` at every time `s`, entry by entry. -/
theorem hasDerivAt_propagator_left_apply (hQ : Continuous Q) (s t : ℝ) (i j : S) :
    HasDerivAt (fun s ↦ propagator Q s t i j) (-(Q s * propagator Q s t) i j) s :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_propagator_left hQ s t) i) j

omit [Fintype S] [DecidableEq S] in
/-- A rate function continuous on `[a, b]` agrees there with a continuous rate function. -/
private theorem exists_continuous_eqOn {a b : ℝ} (hab : a ≤ b) (hQ : ContinuousOn Q (Icc a b)) :
    ∃ Q' : ℝ → Matrix S S ℝ, Continuous Q' ∧ EqOn Q Q' (Icc a b) :=
  ⟨IccExtend hab ((Icc a b).domRestrict Q), hQ.domRestrict.Icc_extend', fun x hx ↦ by
    rw [IccExtend_of_mem hab _ hx, domRestrict_apply]⟩

/-- **The backward equation on intervals.** For rates `Q` continuous on `[a, b]` and
`s, t ∈ [a, b]`, `s ↦ P(s, t)` has derivative `-Q(s) P(s, t)` within `[a, b]` at `s`, entry by
entry. At the endpoints the derivative is one-sided. -/
theorem hasDerivWithinAt_propagator_left_apply {a b : ℝ} (hQ : ContinuousOn Q (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (i j : S) :
    HasDerivWithinAt (fun s ↦ propagator Q s t i j) (-(Q s * propagator Q s t) i j)
      (Icc a b) s := by
  obtain ⟨Q', hQ', hQQ'⟩ := exists_continuous_eqOn (hs.1.trans hs.2) hQ
  have heq (r : ℝ) (hr : r ∈ Icc a b) : propagator Q r t = propagator Q' r t :=
    propagator_congr (hQQ'.mono (uIcc_subset_Icc hr ht))
  rw [hQQ' hs, heq s hs]
  exact (hasDerivAt_propagator_left_apply hQ' s t i j).hasDerivWithinAt.congr_of_mem
    (fun r hr ↦ by rw [heq r hr]) hs

/-- `eq_vecMul_propagator` for rates continuous on the whole line. -/
private theorem eq_vecMul_propagator_of_continuous (hQ : Continuous Q) {a b : ℝ}
    {p : ℝ → S → ℝ} (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (p t ᵥ* Q t) (Icc a b) t) :
    ∀ t ∈ Icc a b, p t = p a ᵥ* propagator Q a t := by
  -- `g t = p t ᵥ* P(t, a)` has derivative `(p Q) P - p (Q P) = 0` within `[a, b]`.
  set g : ℝ → S → ℝ := fun t ↦ p t ᵥ* propagator Q t a with hg
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt g 0 (Icc a b) t := by
    rw [hasDerivWithinAt_pi]
    intro j
    simp only [hg, vecMul_apply_eq_sum]
    have h : HasDerivWithinAt (fun t ↦ ∑ i, p t i * propagator Q t a i j)
        (∑ i, ((p t ᵥ* Q t) i * propagator Q t a i j +
          p t i * (-(Q t * propagator Q t a)) i j)) (Icc a b) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ ((hasDerivWithinAt_pi.1 (hp t ht)) i).mul
        (hasDerivAt_propagator_left_apply hQ t a i j).hasDerivWithinAt
    refine h.congr_deriv ?_
    -- Both sums are the `j`-th entry of `p t ᵥ* Q t ᵥ* P(t, a) = p t ᵥ* (Q t * P(t, a))`.
    simp only [Finset.sum_add_distrib, Pi.zero_apply, Matrix.neg_apply, mul_neg,
      Finset.sum_neg_distrib, ← vecMul_apply_eq_sum, vecMul_vecMul, add_neg_cancel]
  have hconst := constant_of_has_deriv_right_zero (f := g)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
  intro t ht
  have h := congrArg (· ᵥ* propagator Q a t) (hconst t ht)
  simp only [hg, vecMul_vecMul, propagator_mul_propagator hQ, propagator_self,
    vecMul_one] at h
  exact h

/-- **Marginals evolve by the propagator.** For rates `Q` continuous on `[a, b]`, a row vector
`p` with derivative `p t ᵥ* Q t` within `[a, b]` at every `t ∈ [a, b]` is
`p t = p a ᵥ* P(a, t)` there. Only the derivatives within `[a, b]` enter, so at the endpoints
they are one-sided. -/
theorem eq_vecMul_propagator {a b : ℝ} (hQ : ContinuousOn Q (Icc a b)) {p : ℝ → S → ℝ}
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (p t ᵥ* Q t) (Icc a b) t) :
    ∀ t ∈ Icc a b, p t = p a ᵥ* propagator Q a t := by
  intro t ht
  have hab := ht.1.trans ht.2
  obtain ⟨Q', hQ', hQQ'⟩ := exists_continuous_eqOn hab hQ
  rw [propagator_congr (hQQ'.mono (uIcc_subset_Icc (left_mem_Icc.2 hab) ht))]
  refine eq_vecMul_propagator_of_continuous hQ' (fun u hu ↦ ?_) t ht
  rw [← hQQ' hu]
  exact hp u hu

/-- **Matrix solutions on intervals.** For rates `Q` continuous on `[a, b]`, a matrix-valued `M`
whose entries have derivatives `(M t * Q t) i j` within `[a, b]` at every `t ∈ [a, b]` is
`M t = M a * P(a, t)` there. The rows of `M` need not be indexed by states. -/
theorem eq_mul_propagator {R : Type*} {a b : ℝ} (hQ : ContinuousOn Q (Icc a b))
    {M : ℝ → Matrix R S ℝ}
    (hM : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun t ↦ M t i j) ((M t * Q t) i j) (Icc a b) t) :
    ∀ t ∈ Icc a b, M t = M a * propagator Q a t := fun t ht ↦ by
  funext i
  rw [mul_apply_eq_vecMul]
  refine eq_vecMul_propagator hQ (p := fun t ↦ M t i) (fun t ht ↦ ?_) t ht
  rw [← mul_apply_eq_vecMul]
  exact hasDerivWithinAt_pi.2 fun j ↦ hM t ht i j

/-- **Row sums.** If `Q` is continuous on the interval between `s` and `t` and the rows of
every `Q r` there sum to zero, then the rows of the propagator `P(s, t)` sum to one, in either
order of the times. -/
theorem propagator_mulVec_one {s t : ℝ} (hQ : ContinuousOn Q (uIcc s t))
    (hq : ∀ r ∈ uIcc s t, Q r *ᵥ 1 = 0) : propagator Q s t *ᵥ 1 = 1 := by
  obtain ⟨Q', hQ', hQQ'⟩ := exists_continuous_eqOn inf_le_sup hQ
  rw [propagator_congr (hQQ'.mono (uIcc_subset_uIcc left_mem_uIcc right_mem_uIcc))]
  funext i
  -- `u ↦ (P(s, u) *ᵥ 1) i` has derivative `(P(s, u) *ᵥ (Q u *ᵥ 1)) i`, which vanishes between
  -- `s` and `t`, so it is constant there.
  have hderiv (u : ℝ) : HasDerivAt (fun u ↦ (propagator Q' s u *ᵥ 1) i)
      (((propagator Q' s u * Q' u) *ᵥ 1) i) u := by
    simp only [mulVec_apply_eq_sum, Pi.one_apply, mul_one]
    exact HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_propagator_right_apply hQ' s u i j
  have hzero (u : ℝ) (hu : u ∈ uIcc s t) : ((propagator Q' s u * Q' u) *ᵥ 1) i = 0 := by
    rw [← mulVec_mulVec, ← hQQ' hu, hq u hu, mulVec_zero, Pi.zero_apply]
  have hconst := constant_of_has_deriv_right_zero (f := fun u ↦ (propagator Q' s u *ᵥ 1) i)
    (a := s ⊓ t) (b := s ⊔ t) (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
    (fun u hu ↦ by simpa only [hzero u (Ico_subset_Icc_self hu)] using
      (hderiv u).hasDerivWithinAt)
  have hs := hconst s left_mem_uIcc
  simp only [propagator_self, one_mulVec] at hs
  exact (hconst t right_mem_uIcc).trans hs.symm

/-- `propagator_mem_rowStochastic` for rates continuous on the whole line. -/
private theorem propagator_mem_rowStochastic_of_continuous (hQ : Continuous Q) {s t : ℝ}
    (hst : s ≤ t) (hq : ∀ r ∈ Icc s t, (Q r).IsQMatrix) :
    propagator Q s t ∈ rowStochastic ℝ S := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · -- Shift by `c` so that `Q r + c • 1` is entrywise nonnegative on `[s, t]`.
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn
      (f := fun r ↦ ∑ k, |Q r k k|)
      (continuous_finsetSum _ fun k _ ↦ (hQ.matrix_elem k k).abs).continuousOn
    have hpos (r : ℝ) (hr : r ∈ Icc s t) (k l : S) :
        0 ≤ (Q r + c • (1 : Matrix S S ℝ)) k l := by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
      rcases eq_or_ne k l with rfl | hkl
      · have h1 : |Q r k k| ≤ ∑ m, |Q r m m| :=
          Finset.single_le_sum (f := fun m ↦ |Q r m m|) (fun m _ ↦ abs_nonneg _)
            (Finset.mem_univ k)
        have h2 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hc r hr))
        simp only [↓reduceIte, smul_eq_mul, mul_one]
        linarith [neg_abs_le (Q r k k)]
      · simpa only [hkl, ↓reduceIte, smul_zero, add_zero] using
          (hq r hr).isMetzler.apply_nonneg hkl
    have h := propagator_apply_nonneg (R := fun r ↦ Q r + c • (1 : Matrix S S ℝ))
      (hQ.add continuous_const) hst hpos i j
    rw [propagator_add_smul_one hQ, Matrix.smul_apply, smul_eq_mul] at h
    exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 h
  · simpa only [mulVec_apply_eq_sum, Pi.one_apply, mul_one] using
      congrFun (propagator_mulVec_one hQ.continuousOn
        fun r hr ↦ (hq r (uIcc_of_le hst ▸ hr)).mulVec_one_eq_zero) i

/-- **Stochasticity.** For rates `Q` continuous on `[s, t]`, `s ≤ t`, with `Q r` a Q-matrix for
every `r ∈ [s, t]`, the propagator `P(s, t)` is a stochastic matrix. For constant rates this is
`Matrix.IsQMatrix.exp_smul_mem_rowStochastic`, by `propagator_const`. -/
theorem propagator_mem_rowStochastic {s t : ℝ} (hst : s ≤ t) (hQ : ContinuousOn Q (Icc s t))
    (hq : ∀ r ∈ Icc s t, (Q r).IsQMatrix) : propagator Q s t ∈ rowStochastic ℝ S := by
  obtain ⟨Q', hQ', hQQ'⟩ := exists_continuous_eqOn hst hQ
  rw [propagator_congr (hQQ'.mono (uIcc_of_le hst).subset)]
  exact propagator_mem_rowStochastic_of_continuous hQ' hst fun r hr ↦ hQQ' hr ▸ hq r hr

end TauCeti.Probability
