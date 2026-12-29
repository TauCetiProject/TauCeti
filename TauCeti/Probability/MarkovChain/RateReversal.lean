/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RateReversal
public import TauCeti.Probability.MarkovChain.Propagator
public import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Matrix.Exponential.DetailedBalance
import TauCeti.LinearAlgebra.Matrix.Diagonal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Time reversal of the forward equation

For time-dependent rates `Q`, marginal masses `p` and horizon `T`, `reversedRate Q p T s`
is the rate matrix at reversed time `s`. Its off-diagonal entries are
`p (T - s) j * Q (T - s) j i / p (T - s) i`, and its diagonal makes the rows sum to zero.

If `p` is a positive solution of the forward equation `p' = p ᵥ* Q` on `[0, T]`, then
`s ↦ p (T - s)` solves the forward equation for these reversed rates, including one-sided
derivatives at the endpoints. No normalization of the masses is needed. Q-matrix validity
follows from `Matrix.IsMetzler.isQMatrix_reversedRate`. If the original rates and masses are
continuous on `[0, T]` and the masses do not vanish there, the reversed rates are continuous
on `[0, T]`.

The transition function of the reversed chain from reversed time `u` to reversed time `v` is
`reversedTransition Q p T u v`, given by Bayes' formula from the propagator of `Q`: its `(i, j)`
entry is `p (T - v) j * P(T - v, T - u) j i / p (T - u) i`. It solves the forward equation of the
reversed rates entry by entry (`hasDerivWithinAt_reversedTransition_apply`); since it is the
identity at `v = u`, it is the propagator of the reversed rates on `[u, T]`
(`reversedTransition_eq_propagator`). If the mass `p (T - u) i` does not vanish, multiplying the
`(i, j)` entry by it gives `p (T - v) j * P(T - v, T - u) j i` (`mul_reversedTransition_apply`);
for the marginal law `p` of the forward chain and `u ≤ v`, both sides are the probability that
the chain is in `j` at `T - v` and in `i` at `T - u`. Summing over `i`, when `Q` is continuous
with rows summing to zero between `T - v` and `T - u` and the masses at `T - u` do not vanish,
the reversed transition function carries the masses at `T - u` to those at `T - v`
(`vecMul_reversedTransition`). When the rates are Q-matrices and the masses
solve the forward equation of `Q`, are nonnegative and do not vanish at the starting time, it is a
stochastic matrix for `u ≤ v` (`reversedTransition_mem_rowStochastic`). So the reversed chain is
a chain driven by the reversed rates (`reversedTransition_forward_and_mem_rowStochastic`).

For constant rates `Q` and constant masses `π`, the reversed transition function from `u` to `v`
has entries `π j * exp ((v - u) • Q) j i / π i`. Suppose further that no entry of `π` vanishes.
When `π` is also stationary, the reversed transition function is the propagator of
the constant rates `Q.reversedRate π = D⁻¹ Qᵀ D`
(`reversedTransition_const_eq_propagator_reversedRate`). Without assuming stationarity, it is
the forward transition function at all times `u ≤ v` exactly when `Q` satisfies detailed balance
for `π` (`reversedTransition_const_eq_propagator_iff`): the reversed chain then has the
transition function of the forward one.

## References

* A. Campbell et al., *A continuous time framework for discrete denoising models*,
  NeurIPS 2022, arXiv:2205.14987v2, Proposition 1 and Appendix B.1.
-/

public section

open Matrix Set

namespace TauCeti.Probability

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The time-dependent reversed rates at horizon `T`, with the diagonal adjusted to give
zero row sums. The marginal masses must be positive for the interpretation as jump rates. -/
noncomputable def reversedRate (Q : ℝ → Matrix S S ℝ) (p : ℝ → S → ℝ) (T s : ℝ) :
    Matrix S S ℝ :=
  (Q (T - s)).reversedRate (p (T - s))

/-- Time-dependent reversal is matrix rate reversal evaluated at the reflected time. -/
theorem reversedRate_def (Q : ℝ → Matrix S S ℝ) (p : ℝ → S → ℝ) (T s : ℝ) :
    reversedRate Q p T s = (Q (T - s)).reversedRate (p (T - s)) := (rfl)

/-- Reversing time turns a solution of the forward equation into a solution for the reversed
rates. This pointwise form requires only nonzero masses and zero row sums at `T - s`. -/
theorem hasDerivWithinAt_timeReverse {Q : ℝ → Matrix S S ℝ} {p : ℝ → S → ℝ}
    {T s : ℝ} (hQ : ∀ i, ∑ j, Q (T - s) i j = 0) (hp : ∀ i, p (T - s) i ≠ 0)
    (hd : HasDerivWithinAt p (p (T - s) ᵥ* Q (T - s)) (Icc 0 T) (T - s)) :
    HasDerivWithinAt (fun t ↦ p (T - t))
      (p (T - s) ᵥ* reversedRate Q p T s) (Icc 0 T) s := by
  have hmaps := mapsTo_const_sub_Icc_zero T
  have h := hd.scomp s ((hasDerivAt_const s T).sub (hasDerivAt_id s)).hasDerivWithinAt hmaps
  simpa only [reversedRate_def, vecMul_reversedRate _ hQ hp, sub_self, zero_sub,
    one_smul, neg_smul, Function.comp_def] using h

/-- Positive solutions of a Q-matrix forward equation reverse to solutions of a Q-matrix
forward equation on the same closed interval. The statement includes both endpoints. -/
theorem isQMatrix_reversedRate_and_hasDerivWithinAt {Q : ℝ → Matrix S S ℝ}
    {p : ℝ → S → ℝ} {T s : ℝ}
    (hQ : ∀ t ∈ Icc 0 T, (Q t).IsQMatrix)
    (hp : ∀ t ∈ Icc 0 T, ∀ i, 0 < p t i)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (p t ᵥ* Q t) (Icc 0 T) t)
    (hs : s ∈ Icc 0 T) :
    (reversedRate Q p T s).IsQMatrix ∧
      HasDerivWithinAt (fun t ↦ p (T - t))
        (p (T - s) ᵥ* reversedRate Q p T s) (Icc 0 T) s := by
  have ht : T - s ∈ Icc 0 T := sub_mem_Icc_zero_iff_right.mpr hs
  refine ⟨?_, hasDerivWithinAt_timeReverse (hQ _ ht).sum_apply_eq_zero
    (fun i ↦ (hp _ ht i).ne') (hd _ ht)⟩
  rw [reversedRate_def]
  exact (hQ _ ht).isMetzler.isQMatrix_reversedRate fun i ↦ (hp _ ht i).le

/-- Continuous rates and continuous, nonvanishing marginal masses give continuous reversed
rates on the closed time interval. Positivity is not needed for continuity. -/
theorem continuousOn_reversedRate {Q : ℝ → Matrix S S ℝ} {p : ℝ → S → ℝ} {T : ℝ}
    (hQ : ∀ i j, ContinuousOn (fun t ↦ Q t i j) (Icc 0 T))
    (hp : ∀ i, ContinuousOn (fun t ↦ p t i) (Icc 0 T))
    (hpnz : ∀ t ∈ Icc 0 T, ∀ i, p t i ≠ 0) :
    ContinuousOn (reversedRate Q p T) (Icc 0 T) := by
  have hmaps := mapsTo_const_sub_Icc_zero T
  have hc (i j : S) : ContinuousOn
      (fun t ↦ p (T - t) j * Q (T - t) j i / p (T - t) i) (Icc 0 T) :=
    (((hp j).comp (continuous_const.sub continuous_id).continuousOn hmaps).mul
      ((hQ j i).comp (continuous_const.sub continuous_id).continuousOn hmaps)).div
        ((hp i).comp (continuous_const.sub continuous_id).continuousOn hmaps)
        (fun t ht ↦ hpnz _ (hmaps ht) i)
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  rcases eq_or_ne i j with rfl | hij
  · simpa only [reversedRate_def, Matrix.reversedRate_apply_self] using
      (continuousOn_finsetSum (Finset.univ.erase i) fun j _ ↦ hc i j).fun_neg
  · simpa only [reversedRate_def, Matrix.reversedRate_apply_of_ne _ _ hij] using hc i j

/-- The transition function of the reversed chain from reversed time `u` to reversed time `v`,
given by Bayes' formula: its `(i, j)` entry is `p (T - v) j * P(T - v, T - u) j i / p (T - u) i`,
where `P` is the propagator of `Q`. When `p` is the positive marginal law of a chain whose
transition function is `propagator Q`, for `u ≤ v` this is the probability that the reversed chain
is in `j` at reversed time `v` given that it is in `i` at reversed time `u`. -/
noncomputable def reversedTransition (Q : ℝ → Matrix S S ℝ) (p : ℝ → S → ℝ) (T u v : ℝ) :
    Matrix S S ℝ :=
  fun i j ↦ p (T - v) j * propagator Q (T - v) (T - u) j i / p (T - u) i

/-- The entries of the reversed transition function are given by Bayes' formula. -/
theorem reversedTransition_apply (Q : ℝ → Matrix S S ℝ) (p : ℝ → S → ℝ) (T u v : ℝ) (i j : S) :
    reversedTransition Q p T u v i j =
      p (T - v) j * propagator Q (T - v) (T - u) j i / p (T - u) i := (rfl)

/-- The reversed transition function from a time to itself is the identity, provided the masses
at that time do not vanish. -/
@[simp]
theorem reversedTransition_self (Q : ℝ → Matrix S S ℝ) {p : ℝ → S → ℝ} {T u : ℝ}
    (hp : ∀ i, p (T - u) i ≠ 0) : reversedTransition Q p T u u = 1 := by
  ext i j
  rw [reversedTransition_apply, propagator_self]
  rcases eq_or_ne i j with rfl | hij
  · rw [one_apply_eq, mul_one, div_self (hp i)]
  · rw [one_apply_ne hij.symm, one_apply_ne hij, mul_zero, zero_div]

/-- **Bayes' formula with the denominator cleared.** If the mass `p (T - u) i` does not vanish,
then `p (T - u) i * reversedTransition Q p T u v i j = p (T - v) j * P(T - v, T - u) j i`, where
`P` is the propagator of `Q`. For the marginal law `p` of a chain with transition function
`propagator Q` and `u ≤ v`, both sides are the probability that the forward chain is in `j` at
time `T - v` and in `i` at time `T - u`. -/
theorem mul_reversedTransition_apply (Q : ℝ → Matrix S S ℝ) {p : ℝ → S → ℝ} {T u : ℝ} (v : ℝ)
    {i : S} (hp : p (T - u) i ≠ 0) (j : S) :
    p (T - u) i * reversedTransition Q p T u v i j =
      p (T - v) j * propagator Q (T - v) (T - u) j i := by
  rw [reversedTransition_apply, mul_div_cancel₀ _ hp]

/-- **The reversed transition function carries the reversed marginals.** If `Q` is continuous on
the interval between `T - v` and `T - u` with rows summing to zero there, and the masses at
`T - u` do not vanish, then `p (T - u) ᵥ* reversedTransition Q p T u v = p (T - v)`: started from
the masses at forward time `T - u`, the reversed chain has at reversed time `v` the masses at
forward time `T - v`. No forward equation for `p` and no order of `u` and `v` is needed. -/
theorem vecMul_reversedTransition {Q : ℝ → Matrix S S ℝ} {p : ℝ → S → ℝ} {T u v : ℝ}
    (hQ : ContinuousOn Q (uIcc (T - v) (T - u))) (hq : ∀ r ∈ uIcc (T - v) (T - u), Q r *ᵥ 1 = 0)
    (hp : ∀ i, p (T - u) i ≠ 0) :
    p (T - u) ᵥ* reversedTransition Q p T u v = p (T - v) := by
  funext j
  have h := congrFun (propagator_mulVec_one hQ hq) j
  simp only [mulVec_apply_eq_sum, Pi.one_apply, mul_one] at h
  simp only [vecMul_apply_eq_sum, mul_reversedTransition_apply Q v (hp _)]
  rw [← Finset.mul_sum, h, mul_one]

/-- **The forward equation of the reversed transition function.** If `Q` is continuous on
`[0, T]`, `u, v ∈ [0, T]`, and `p` has derivative `p ᵥ* Q` within `[0, T]` at `T - v` with
nonzero masses there, then `w ↦ reversedTransition Q p T u w` has derivative
`reversedTransition Q p T u v * reversedRate Q p T v` within `[0, T]` at `v`, entry by entry. -/
theorem hasDerivWithinAt_reversedTransition_apply {Q : ℝ → Matrix S S ℝ} {p : ℝ → S → ℝ}
    {T u v : ℝ} (hQ : ContinuousOn Q (Icc 0 T)) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T)
    (hp : HasDerivWithinAt p (p (T - v) ᵥ* Q (T - v)) (Icc 0 T) (T - v))
    (hpnz : ∀ k, p (T - v) k ≠ 0) (i j : S) :
    HasDerivWithinAt (fun w ↦ reversedTransition Q p T u w i j)
      ((reversedTransition Q p T u v * reversedRate Q p T v) i j) (Icc 0 T) v := by
  have hmaps := mapsTo_const_sub_Icc_zero T
  have hrefl : HasDerivWithinAt (fun w : ℝ ↦ T - w) (0 - 1) (Icc 0 T) v :=
    ((hasDerivAt_const v T).sub (hasDerivAt_id v)).hasDerivWithinAt
  have hmass := (hasDerivWithinAt_pi.1 hp j).scomp v hrefl hmaps
  have hprop := (hasDerivWithinAt_propagator_left_apply hQ (hmaps hv) (hmaps hu) j i).scomp v
    hrefl hmaps
  refine ((hmass.mul hprop).div_const (p (T - u) i)).congr_deriv ?_
  -- Bayes' formula turns the reversed rates into the transposed forward rates, up to the
  -- velocity correction of `Matrix.diagonal_mul_reversedRate`.
  have hR : (reversedTransition Q p T u v * reversedRate Q p T v) i j =
      ((propagator Q (T - v) (T - u))ᵀ * (diagonal (p (T - v)) * reversedRate Q p T v)) i j /
        p (T - u) i := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [reversedTransition_apply, transpose_apply, diagonal_mul]
    ring
  rw [hR, reversedRate_def, diagonal_mul_reversedRate _ hpnz]
  simp only [Matrix.mul_sub, ← Matrix.mul_assoc, ← transpose_mul, Matrix.sub_apply, mul_diagonal,
    transpose_apply, Function.comp_apply, smul_eq_mul]
  ring

/-- **The reversed transition function is stochastic.** For `u ≤ v`, if `Q` is continuous and a
Q-matrix on `[T - v, T - u]`, `p` solves `p' = p ᵥ* Q` within that interval, the masses at
`T - v` are nonnegative and those at `T - u` are nonzero, then `reversedTransition Q p T u v` is
a stochastic matrix. The row sums are `1` because the denominators of Bayes' formula are the
forward evolution `p (T - u) = p (T - v) ᵥ* P(T - v, T - u)` of the numerators. -/
theorem reversedTransition_mem_rowStochastic {Q : ℝ → Matrix S S ℝ} {p : ℝ → S → ℝ}
    {T u v : ℝ} (huv : u ≤ v) (hQ : ContinuousOn Q (Icc (T - v) (T - u)))
    (hq : ∀ r ∈ Icc (T - v) (T - u), (Q r).IsQMatrix)
    (hp : ∀ t ∈ Icc (T - v) (T - u), HasDerivWithinAt p (p t ᵥ* Q t) (Icc (T - v) (T - u)) t)
    (hp0 : ∀ j, 0 ≤ p (T - v) j) (hpnz : ∀ i, p (T - u) i ≠ 0) :
    reversedTransition Q p T u v ∈ rowStochastic ℝ S := by
  have hP := mem_rowStochastic_iff_sum.1
    (propagator_mem_rowStochastic (sub_le_sub_left huv T) hQ hq)
  have hpu : p (T - u) = p (T - v) ᵥ* propagator Q (T - v) (T - u) :=
    eq_vecMul_propagator hQ hp (T - u) ⟨sub_le_sub_left huv T, le_rfl⟩
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [reversedTransition_apply, hpu, vecMul_apply_eq_sum]
    exact div_nonneg (mul_nonneg (hp0 j) (hP.1 j i))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp0 k) (hP.1 k i))
  · simp only [reversedTransition_apply]
    rw [← Finset.sum_div, ← vecMul_apply_eq_sum, ← hpu, div_self (hpnz i)]

/-- **The reversed transition function is the propagator of the reversed rates.** If `Q` is
continuous on `[0, T]` and `p` is a solution of `p' = p ᵥ* Q` within `[0, T]` with nonzero masses
there, then for `0 ≤ u ≤ v ≤ T` the Bayes transition matrix `reversedTransition Q p T u v` is
`propagator (reversedRate Q p T) u v`. -/
theorem reversedTransition_eq_propagator {Q : ℝ → Matrix S S ℝ} {p : ℝ → S → ℝ}
    {T u v : ℝ} (hQ : ContinuousOn Q (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (p t ᵥ* Q t) (Icc 0 T) t)
    (hpnz : ∀ t ∈ Icc 0 T, ∀ i, p t i ≠ 0) (hu : 0 ≤ u) (hv : v ∈ Icc u T) :
    reversedTransition Q p T u v = propagator (reversedRate Q p T) u v := by
  have hmaps := mapsTo_const_sub_Icc_zero T
  have huT : u ∈ Icc 0 T := ⟨hu, hv.1.trans hv.2⟩
  have hsub : Icc u T ⊆ Icc 0 T := Icc_subset_Icc_left hu
  have hcont : ContinuousOn (reversedRate Q p T) (Icc 0 T) :=
    continuousOn_reversedRate
      (fun i j ↦ (continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hQ))
      (fun i ↦ (continuous_apply i).comp_continuousOn (HasDerivWithinAt.continuousOn hp)) hpnz
  have h := eq_mul_propagator (hcont.mono hsub) (M := reversedTransition Q p T u)
    (fun w hw i j ↦ (hasDerivWithinAt_reversedTransition_apply hQ huT (hsub hw)
      (hp _ (hmaps (hsub hw))) (hpnz _ (hmaps (hsub hw))) i j).mono hsub) v hv
  rwa [reversedTransition_self Q (hpnz _ (hmaps huT)), Matrix.one_mul] at h

/-- **The reversed chain is driven by the reversed rates.** Let `Q` be continuous and a Q-matrix
on `[0, T]`, and `p` a positive solution of `p' = p ᵥ* Q` within `[0, T]`. Then for
`u ∈ [0, T]` the reversed transition function from reversed time `u` is `1` at `u`, solves the
forward equation of the reversed rates `reversedRate Q p T` within `[u, T]`, and is a stochastic
matrix at every `v ∈ [u, T]`. -/
theorem reversedTransition_forward_and_mem_rowStochastic {Q : ℝ → Matrix S S ℝ}
    {p : ℝ → S → ℝ} {T : ℝ} (hQ : ContinuousOn Q (Icc 0 T))
    (hq : ∀ t ∈ Icc 0 T, (Q t).IsQMatrix)
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (p t ᵥ* Q t) (Icc 0 T) t)
    (hpos : ∀ t ∈ Icc 0 T, ∀ i, 0 < p t i) {u : ℝ} (hu : u ∈ Icc 0 T) :
    reversedTransition Q p T u u = 1 ∧
      (∀ v ∈ Icc u T, ∀ i j,
        HasDerivWithinAt (fun w ↦ reversedTransition Q p T u w i j)
          ((reversedTransition Q p T u v * reversedRate Q p T v) i j) (Icc u T) v) ∧
      ∀ v ∈ Icc u T, reversedTransition Q p T u v ∈ rowStochastic ℝ S := by
  have hmaps := mapsTo_const_sub_Icc_zero T
  have hpnz (t : ℝ) (ht : t ∈ Icc 0 T) (i : S) : p t i ≠ 0 := (hpos t ht i).ne'
  refine ⟨reversedTransition_self Q (hpnz _ (hmaps hu)), fun v hv i j ↦ ?_, fun v hv ↦ ?_⟩
  · have hv' : v ∈ Icc 0 T := ⟨hu.1.trans hv.1, hv.2⟩
    exact (hasDerivWithinAt_reversedTransition_apply hQ hu hv' (hp _ (hmaps hv'))
      (hpnz _ (hmaps hv')) i j).mono (Icc_subset_Icc_left hu.1)
  · have hsub : Icc (T - v) (T - u) ⊆ Icc 0 T :=
      Icc_subset_Icc (by linarith [hv.2]) (by linarith [hu.1])
    exact reversedTransition_mem_rowStochastic hv.1 (hQ.mono hsub) (fun r hr ↦ hq r (hsub hr))
      (fun t ht ↦ (hp t (hsub ht)).mono hsub)
      (fun j ↦ (hpos _ (hmaps ⟨hu.1.trans hv.1, hv.2⟩) j).le) (hpnz _ (hmaps hu))

/-- **Stationary reversal of constant rates.** If the masses `π` do not vanish and are stationary
for the constant rates `Q`, then at every horizon the reversed transition function from `u` to
`v` is the propagator of the constant reversed rates `Q.reversedRate π`, that is,
`exp ((v - u) • Q.reversedRate π)` (`propagator_const`). -/
theorem reversedTransition_const_eq_propagator_reversedRate {Q : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ i, π i ≠ 0) (hstat : π ᵥ* Q = 0) (T u v : ℝ) :
    reversedTransition (fun _ ↦ Q) (fun _ ↦ π) T u v =
      propagator (fun _ ↦ Q.reversedRate π) u v := by
  have hD : IsUnit (diagonal π) :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hπ i).isUnit)
  rw [propagator_const, Q.reversedRate_eq_inv_diagonal_mul_transpose_mul hπ hstat,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← transpose_smul, Matrix.exp_conj' _ _ hD,
    Matrix.exp_transpose, inv_diagonal_of_ne_zero hπ]
  ext i j
  rw [reversedTransition_apply, propagator_const, mul_diagonal, diagonal_mul, transpose_apply,
    sub_sub_sub_cancel_left, Pi.inv_apply, div_eq_inv_mul]
  ring

/-- **Reversibility of constant rates.** For constant rates `Q` and constant masses `π` that do not
vanish, the reversed transition function at a horizon `T` agrees with the forward transition
function `propagator (fun _ ↦ Q) u v` at all times `u ≤ v` exactly when `Q` satisfies detailed
balance for `π`. -/
theorem reversedTransition_const_eq_propagator_iff {Q : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ i, π i ≠ 0) (T : ℝ) :
    (∀ u v, u ≤ v →
        reversedTransition (fun _ ↦ Q) (fun _ ↦ π) T u v = propagator (fun _ ↦ Q) u v) ↔
      Q.HasDetailedBalance π := by
  -- Entrywise, Bayes' formula agrees with the forward transition exactly under detailed balance
  -- of `exp ((v - u) • Q)`.
  have key (u v : ℝ) :
      reversedTransition (fun _ ↦ Q) (fun _ ↦ π) T u v = propagator (fun _ ↦ Q) u v ↔
        (NormedSpace.exp ((v - u) • Q)).HasDetailedBalance π := by
    simp only [← Matrix.ext_iff, reversedTransition_apply, propagator_const,
      sub_sub_sub_cancel_left, div_eq_iff (hπ _), hasDetailedBalance_iff]
    exact forall₂_congr fun i j ↦ by rw [eq_comm, mul_comm]
  rw [detailedBalance_iff_forall_exp_smul]
  refine ⟨fun h t ht ↦ ?_, fun h u v huv ↦ (key u v).mpr (h _ (sub_nonneg.mpr huv))⟩
  simpa using (key 0 t).mp (h 0 t ht)

end TauCeti.Probability
