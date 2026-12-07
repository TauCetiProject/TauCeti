/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The propagator of time-dependent rates

For a continuous rate function `Q : ℝ → Matrix S S ℝ` on a finite set `S`, the propagator
`propagator Q s t` is the solution of the forward equation `∂ₜ P(s, t) = P(s, t) Q(t)` with
`P(s, s) = 1`. It is the Dyson series (time-ordered exponential) of the shifted path
`r ↦ Q (s + r)` at time `t - s`, computed in the matrix algebra with the `L∞` operator norm.
Apart from the unfolding lemma `propagator_def`, the statements below involve no norm on
matrices.

For a time-inhomogeneous continuous-time Markov chain with jump rates `Q`, rows index the
starting state and `propagator Q s t` is the transition function from time `s` to time `t`: a
row vector of masses `p` solving `p' = p ᵥ* Q` on an interval `[a, b]` is
`p t = p a ᵥ* propagator Q a t` there.

## Main definitions

* `TauCeti.Probability.propagator Q s t`: the propagator of the rate function `Q`.

## Main results

* `TauCeti.Probability.propagator_self`: `P(s, s) = 1`.
* `TauCeti.Probability.hasDerivAt_propagator_right_apply`: the forward equation
  `∂ₜ P(s, t) = P(s, t) Q(t)`, entry by entry, at every time.
* `TauCeti.Probability.propagator_mul_propagator`: the composition law
  `P(r, s) P(s, t) = P(r, t)` for all real `r`, `s`, `t`, in any order.
* `TauCeti.Probability.hasDerivAt_propagator_left_apply`: the backward equation
  `∂ₛ P(s, t) = -Q(s) P(s, t)`, entry by entry, at every time.
* `TauCeti.Probability.eq_vecMul_propagator`: a row vector solving `p' = p ᵥ* Q` within `[a, b]`
  is `p t = p a ᵥ* P(a, t)` on `[a, b]`; `TauCeti.Probability.eq_mul_propagator` is the same
  for matrix solutions of `M' = M Q`.
* `TauCeti.Probability.propagator_mem_rowStochastic`: if `s ≤ t` and `Q r` is a Q-matrix for
  every `r ∈ [s, t]`, then `P(s, t)` is a stochastic matrix.
* `TauCeti.Probability.propagator_const`: for constant rates `A`, `P(s, t) = exp ((t - s) A)`.

## Implementation notes

The uniqueness on intervals is proved without a Lipschitz estimate: for a solution `p` of the
forward equation, `t ↦ p t ᵥ* P(t, a)` has derivative zero by the backward equation, so it is
constant on `[a, b]`.

For stochasticity, `c` is chosen with `Q r + c • 1` entrywise nonnegative on `[s, t]`. The
propagator of `Q + c • 1` is `exp (c (t - s))` times that of `Q`, and its Dyson terms, iterated
integrals over `[0, t - s]` of products of nonnegative matrices, are entrywise nonnegative. The
row sums of `P(s, ·)` have derivative zero on `[s, t]` because the rows of `Q r` sum to zero.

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

/-- The propagator over an empty time interval is the identity. -/
@[simp]
theorem propagator_self (Q : ℝ → Matrix S S ℝ) (s : ℝ) : propagator Q s s = 1 := by
  rw [propagator_def, sub_self, TauCeti.dysonSeries_zero]

variable {Q : ℝ → Matrix S S ℝ}

/-- The forward equation in the matrix algebra. -/
private theorem hasDerivAt_propagator_right (hQ : Continuous Q) (s t : ℝ) :
    HasDerivAt (fun t ↦ propagator Q s t) (propagator Q s t * Q t) t := by
  have hs : Continuous fun r ↦ Q (s + r) := hQ.comp (continuous_const.add continuous_id)
  have h := (TauCeti.hasDerivAt_dysonSeries hs (t - s)).scomp t ((hasDerivAt_id t).sub_const s)
  simp only [Function.comp_def, id, one_smul, add_sub_cancel] at h
  exact h

/-- **Composition law.** For continuous rates, `P(r, s) P(s, t) = P(r, t)` for all real `r`, `s`,
`t`, in any order. In particular `P(s, t)` is invertible with inverse `P(t, s)`. -/
theorem propagator_mul_propagator (hQ : Continuous Q) (r s t : ℝ) :
    propagator Q r s * propagator Q s t = propagator Q r t := by
  refine congrFun (TauCeti.eq_of_hasDerivAt_mul hQ
    (f := fun t ↦ propagator Q r s * propagator Q s t) (g := propagator Q r) (fun t ↦ ?_)
    (hasDerivAt_propagator_right hQ r) (t₀ := s) (by simp)) t
  simpa only [mul_assoc] using (hasDerivAt_propagator_right hQ s t).const_mul (propagator Q r s)

/-- The backward equation in the matrix algebra. -/
private theorem hasDerivAt_propagator_left (hQ : Continuous Q) (s t : ℝ) :
    HasDerivAt (fun s ↦ propagator Q s t) (-(Q s * propagator Q s t)) s := by
  let hunit (r : ℝ) : (Matrix S S ℝ)ˣ :=
    ⟨propagator Q 0 r, propagator Q r 0, by rw [propagator_mul_propagator hQ, propagator_self],
      by rw [propagator_mul_propagator hQ, propagator_self]⟩
  have hinv (r : ℝ) : Ring.inverse (propagator Q 0 r) = propagator Q r 0 :=
    Ring.inverse_unit (hunit r)
  have hfun : (fun s ↦ propagator Q s t) = fun s ↦ Ring.inverse (propagator Q 0 s) *
      propagator Q 0 t := funext fun r ↦ by rw [hinv, propagator_mul_propagator hQ]
  have h := ((hasFDerivAt_ringInverse (𝕜 := ℝ) (hunit s)).comp_hasDerivAt s
    (hasDerivAt_propagator_right hQ 0 s)).mul_const (propagator Q 0 t)
  -- `P(s, t) = P(0, s)⁻¹ P(0, t)`; differentiate the inverse of a forward solution.
  rw [hfun]
  refine h.congr_deriv ?_
  have e : propagator Q s 0 * propagator Q 0 s = 1 := by
    rw [propagator_mul_propagator hQ, propagator_self]
  simp only [hunit, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Units.inv_mk, Units.val_mk]
  rw [← mul_assoc (propagator Q s 0), e, one_mul, neg_mul, mul_assoc,
    propagator_mul_propagator hQ]

/-- **Constant rates.** For a constant rate matrix `A`, `P(s, t) = exp ((t - s) A)`. -/
@[simp]
theorem propagator_const (A : Matrix S S ℝ) (s t : ℝ) :
    propagator (fun _ ↦ A) s t = NormedSpace.exp ((t - s) • A) := by
  refine congrFun (TauCeti.eq_of_hasDerivAt_mul continuous_const
    (hasDerivAt_propagator_right continuous_const s)
    (g := fun t ↦ NormedSpace.exp ((t - s) • A))
    (fun t ↦ ?_) (t₀ := s) (by simp)) t
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (t - s)).scomp t
    ((hasDerivAt_id t).sub_const s)
  simp only [Function.comp_def, id, one_smul] at h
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

/-- The Dyson terms of a continuous path whose values are entrywise nonnegative on `[0, T]` are
entrywise nonnegative on `[0, T]`. -/
private theorem dysonTerm_apply_nonneg {p : ℝ → Matrix S S ℝ} (hp : Continuous p) {T : ℝ}
    (hpos : ∀ r ∈ Icc 0 T, ∀ i j, 0 ≤ p r i j) (n : ℕ) :
    ∀ u ∈ Icc 0 T, ∀ i j, 0 ≤ TauCeti.dysonTerm p n u i j := by
  induction n with
  | zero =>
    intro u _ i j
    rw [TauCeti.dysonTerm_zero]
    exact nonneg_of_mem_rowStochastic (rowStochastic ℝ S).one_mem
  | succ n ih =>
    intro u hu i j
    have hint := ((TauCeti.continuous_dysonTerm hp n).mul hp).intervalIntegrable
      (μ := MeasureTheory.volume) 0 u
    have h := (LinearMap.toContinuousLinearMap
      (entryLinearMap ℝ ℝ i j)).intervalIntegral_comp_comm hint
    -- The entry of the interval integral is the integral of the entry.
    have hentry : (∫ r in 0..u, TauCeti.dysonTerm p n r * p r) i j =
        ∫ r in 0..u, (TauCeti.dysonTerm p n r * p r) i j := h.symm
    rw [TauCeti.dysonTerm_succ, hentry]
    refine intervalIntegral.integral_nonneg hu.1 fun r hr ↦ ?_
    have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hu.2⟩
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih r hr' i k) (hpos r hr' k j)

/-- For continuous rates that are entrywise nonnegative on `[s, t]` with `s ≤ t`, the
propagator `P(s, t)` is entrywise nonnegative. -/
private theorem propagator_apply_nonneg {R : ℝ → Matrix S S ℝ} (hR : Continuous R) {s t : ℝ}
    (hst : s ≤ t) (hpos : ∀ r ∈ Icc s t, ∀ i j, 0 ≤ R r i j) (i j : S) :
    0 ≤ propagator R s t i j := by
  have hp : Continuous fun r ↦ R (s + r) := hR.comp (continuous_const.add continuous_id)
  have h := (TauCeti.hasSum_dysonSeries hp (t - s)).mapL
    (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j))
  -- The entries of the Dyson series are the sums of the entries of its terms.
  have hentry : HasSum (fun n ↦ TauCeti.dysonTerm (fun r ↦ R (s + r)) n (t - s) i j)
      (propagator R s t i j) := h
  exact hentry.nonneg fun n ↦ dysonTerm_apply_nonneg hp (T := t - s) (fun r hr ↦ hpos (s + r)
    ⟨by linarith [hr.1], by linarith [hr.2]⟩) n (t - s) ⟨sub_nonneg.2 hst, le_rfl⟩ i j

end Normed

variable {Q : ℝ → Matrix S S ℝ}

/-- **The forward equation.** For continuous rates, `t ↦ P(s, t)` has derivative
`P(s, t) Q(t)` at every time `t`, entry by entry. -/
theorem hasDerivAt_propagator_right_apply (hQ : Continuous Q) (s t : ℝ) (i j : S) :
    HasDerivAt (fun t ↦ propagator Q s t i j) ((propagator Q s t * Q t) i j) t :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_propagator_right hQ s t) i) j

/-- **The backward equation.** For continuous rates, `s ↦ P(s, t)` has derivative
`-Q(s) P(s, t)` at every time `s`, entry by entry. -/
theorem hasDerivAt_propagator_left_apply (hQ : Continuous Q) (s t : ℝ) (i j : S) :
    HasDerivAt (fun s ↦ propagator Q s t i j) (-(Q s * propagator Q s t) i j) s :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_propagator_left hQ s t) i) j

/-- **Marginals evolve by the propagator.** For continuous rates `Q`, a row vector `p` with
derivative `p t ᵥ* Q t` within `[a, b]` at every `t ∈ [a, b]` is `p t = p a ᵥ* P(a, t)` there.
Only the derivatives within `[a, b]` enter, so at the endpoints they are one-sided. -/
theorem eq_vecMul_propagator (hQ : Continuous Q) {a b : ℝ} {p : ℝ → S → ℝ}
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (p t ᵥ* Q t) (Icc a b) t) :
    ∀ t ∈ Icc a b, p t = p a ᵥ* propagator Q a t := by
  -- `g t = p t ᵥ* P(t, a)` has derivative `(p Q) P - p (Q P) = 0` within `[a, b]`.
  set g : ℝ → S → ℝ := fun t ↦ p t ᵥ* propagator Q t a with hg
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt g 0 (Icc a b) t := by
    rw [hasDerivWithinAt_pi]
    intro j
    have h : HasDerivWithinAt (fun t ↦ ∑ i, p t i * propagator Q t a i j)
        (∑ i, ((p t ᵥ* Q t) i * propagator Q t a i j +
          p t i * (-(Q t * propagator Q t a)) i j)) (Icc a b) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ ((hasDerivWithinAt_pi.1 (hp t ht)) i).mul
        (hasDerivAt_propagator_left_apply hQ t a i j).hasDerivWithinAt
    refine h.congr_deriv ?_
    simp only [Finset.sum_add_distrib, Pi.zero_apply, Matrix.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
    rw [add_neg_eq_zero]
    -- Both sums are the `j`-th entry of `p t ᵥ* Q t ᵥ* P(t, a) = p t ᵥ* (Q t * P(t, a))`.
    exact congrFun (vecMul_vecMul (p t) (Q t) (propagator Q t a)) j
  have hconst := constant_of_has_deriv_right_zero (f := g)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
  intro t ht
  have h := congrArg (· ᵥ* propagator Q a t) (hconst t ht)
  simp only [hg, vecMul_vecMul, propagator_mul_propagator hQ, propagator_self,
    vecMul_one] at h
  exact h

/-- **Matrix solutions on intervals.** For continuous rates `Q`, a matrix-valued `M` whose
entries have derivatives `(M t * Q t) i j` within `[a, b]` at every `t ∈ [a, b]` is
`M t = M a * P(a, t)` there. -/
theorem eq_mul_propagator (hQ : Continuous Q) {a b : ℝ} {M : ℝ → Matrix S S ℝ}
    (hM : ∀ t ∈ Icc a b, ∀ i j,
      HasDerivWithinAt (fun t ↦ M t i j) ((M t * Q t) i j) (Icc a b) t) :
    ∀ t ∈ Icc a b, M t = M a * propagator Q a t := fun t ht ↦ by
  funext i
  rw [mul_apply_eq_vecMul]
  exact eq_vecMul_propagator hQ (p := fun t ↦ M t i)
    (fun t ht ↦ hasDerivWithinAt_pi.2 fun j ↦ hM t ht i j) t ht

/-- **Stochasticity.** For continuous rates `Q` with `Q r` a Q-matrix for every `r ∈ [s, t]`,
`s ≤ t`, the propagator `P(s, t)` is a stochastic matrix. For constant rates this is
`Matrix.IsQMatrix.exp_smul_mem_rowStochastic`, by `propagator_const`. -/
theorem propagator_mem_rowStochastic (hQ : Continuous Q) {s t : ℝ} (hst : s ≤ t)
    (hq : ∀ r ∈ Icc s t, (Q r).IsQMatrix) : propagator Q s t ∈ rowStochastic ℝ S := by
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
  · -- The row sums have derivative `∑ⱼ (P(s, u) Q(u))ᵢⱼ = 0` on `[s, t]`.
    have hderiv (u : ℝ) : HasDerivAt (fun u ↦ ∑ j, propagator Q s u i j)
        (∑ j, (propagator Q s u * Q u) i j) u :=
      HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_propagator_right_apply hQ s u i j
    have hzero (u : ℝ) (hu : u ∈ Icc s t) : ∑ j, (propagator Q s u * Q u) i j = 0 := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hq u hu).sum_apply_eq_zero, mul_zero, Finset.sum_const_zero]
    have hconst := constant_of_has_deriv_right_zero (f := fun u ↦ ∑ j, propagator Q s u i j)
      (a := s) (b := t)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u hu ↦ by simpa only [hzero u (Ico_subset_Icc_self hu)] using
        (hderiv u).hasDerivWithinAt)
    simpa [Matrix.one_apply] using hconst t ⟨hst, le_rfl⟩

end TauCeti.Probability
