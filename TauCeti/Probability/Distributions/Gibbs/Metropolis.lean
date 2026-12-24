/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gibbs.Basic
public import TauCeti.Probability.Kernel.Matrix.AcceptReject
public import TauCeti.Probability.Kernel.Reversibility
public import TauCeti.Statistics.Bayes.MetropolisHastings
import TauCeti.Basic.ENNReal.Real

/-!
# The Metropolis kernel of an energy

Let `S` be a finite set, `q : S → S → ℝ` a proposal matrix, `U : S → ℝ` an energy and `β : ℝ` an
inverse temperature. The Metropolis kernel `TauCeti.metropolis q U β` moves from `x` to `y ≠ x`
with probability `q x y * exp (-(β * (U y - U x)⁺))`, and stays at `x` with the remaining
probability: a proposed move to `y` is accepted with probability `exp (-(β * (U y - U x)⁺))`, so
always when it does not raise the energy, and is otherwise rejected. It is the accept–reject
kernel `TauCeti.acceptRejectKernel` of `q` and this acceptance, and its transition matrix is
`TauCeti.metropolisMatrix q U β`, which has rows summing to `1` for every `q`, `U` and `β`.

For a nonnegative proposal whose rows sum to at most `1` and `β ≥ 0` every entry is nonnegative,
and the kernel is Markov (`TauCeti.isMarkovKernel_metropolis`); the probability of staying at `x`
is then at least `q x x`, and for rows summing to `1` it is `q x x` plus the rejected part
`∑ w ≠ x, q x w * (1 - exp (-(β * (U w - U x)⁺)))` of the proposal. At `β = 0` every proposal is
accepted, and the transition matrix of a proposal with rows summing to `1` is the proposal itself.

For a symmetric proposal and `β ≥ 0`, the acceptance `exp (-(β * (U y - U x)⁺))` is the
Metropolis acceptance `min 1 (exp (-β U y) / exp (-β U x))` of the weights `exp (-β U)`, so the
kernel is the Metropolis–Hastings kernel `TauCeti.metropolisHastingsKernel` of these weights
(`TauCeti.metropolis_eq_metropolisHastingsKernel`). For a symmetric proposal the flux
`exp (-β U x) * q x y * exp (-(β * (U y - U x)⁺))` equals `q x y * exp (-(β * max (U x) (U y)))`,
which is symmetric in `x` and `y`. So the kernel satisfies detailed balance with respect to the
Gibbs law `TauCeti.gibbs U β` for every `β` (`TauCeti.isReversible_metropolis`), and the Gibbs law
is invariant whenever the kernel is Markov (`TauCeti.invariant_metropolis`), for instance for a
nonnegative proposal whose rows sum to at most `1` and `β ≥ 0`. A Markov Metropolis kernel is
then its own posterior under the Gibbs law, which charges every state
(`TauCeti.posterior_metropolis`): the stationary Metropolis chain run backwards in time is the
same chain. Invariance of the Gibbs law at each fixed `β` is the ingredient on which the
convergence of simulated annealing, the chain of Metropolis kernels at increasing inverse
temperatures, to the minimizers of `U` is built.

## Main definitions

* `TauCeti.metropolisMatrix q U β`: the transition matrix of the Metropolis chain.
* `TauCeti.metropolis q U β`: the Metropolis kernel, with that transition matrix (negative
  entries, which do not occur for a nonnegative proposal with rows summing to at most `1` and
  `β ≥ 0`, are replaced by `0`).

## Main statements

* `TauCeti.metropolisMatrix_apply_self_of_sum_eq_one`: the probability of staying at a state is
  the self-proposal plus the rejected part of the proposal.
* `TauCeti.mul_one_sub_exp_neg_le_metropolisMatrix_apply_self`,
  `TauCeti.mul_exp_neg_le_metropolisMatrix`: lower bounds for the probability of staying at a
  state, by the rejected part of one proposal, and for that of a proposed step, by a bound on the
  increase of the energy.
* `TauCeti.metropolisMatrix_zero_right`: at `β = 0` the transition matrix is the proposal.
* `TauCeti.isMarkovKernel_metropolis`: for a nonnegative proposal with rows summing to at most
  `1` and `β ≥ 0`, the Metropolis kernel is Markov.
* `TauCeti.metropolis_eq_metropolisHastingsKernel`: for a symmetric proposal and `β ≥ 0`, it is
  the Metropolis–Hastings kernel of the weights `exp (-β U)`.
* `TauCeti.isReversible_metropolis`, `TauCeti.invariant_metropolis`: for a symmetric proposal,
  the kernel is reversible with respect to `TauCeti.gibbs U β`, and the Gibbs law is invariant
  when the kernel is Markov.
* `TauCeti.posterior_metropolis`: for a symmetric proposal, a Markov Metropolis kernel is its own
  posterior under the Gibbs law.

## References

* N. Metropolis, A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller and E. Teller, *Equation of
  state calculations by fast computing machines*, J. Chem. Phys. 21 (1953), 1087–1092.
* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Advances in Applied Probability 18 (1986), 747–771, Section 3,
  Proposition 3.1, for weighted proposals.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

open scoped ENNReal

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The **Metropolis matrix** of a proposal `q`, an energy `U` and an inverse temperature `β`: the
accept–reject matrix of `q` and the acceptance `exp (-(β * (U y - U x)⁺))`. Off the diagonal it is
`q x y * exp (-(β * (U y - U x)⁺))`; the diagonal also carries the probability
`1 - ∑ z, q x z * exp (-(β * (U z - U x)⁺))` of a rejected proposal. -/
abbrev metropolisMatrix (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) : Matrix S S ℝ :=
  acceptRejectMatrix (.of q) fun x y ↦ exp (-(β * max (U y - U x) 0))

/-- The diagonal entry of the Metropolis matrix: one minus the accepted moves to other states. -/
theorem metropolisMatrix_apply_self (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) (x : S) :
    metropolisMatrix q U β x x =
      1 - ∑ z ∈ univ.erase x, q x z * exp (-(β * max (U z - U x) 0)) := by
  simp only [acceptRejectMatrix_apply_self, Matrix.of_apply]
  rw [← add_sum_erase _ _ (mem_univ x)]
  simp only [sub_self, max_self, mul_zero, neg_zero, exp_zero, mul_one]
  ring

/-- For a row of the proposal summing to `1`, the probability of staying at `x` is the
self-proposal `q x x` plus the rejected part `∑ w ≠ x, q x w * (1 - exp (-(β * (U w - U x)⁺)))`
of the proposals of other states. -/
theorem metropolisMatrix_apply_self_of_sum_eq_one {q : S → S → ℝ} (U : S → ℝ) (β : ℝ) {x : S}
    (hq₁ : ∑ y, q x y = 1) :
    metropolisMatrix q U β x x =
      q x x + ∑ z ∈ univ.erase x, q x z * (1 - exp (-(β * max (U z - U x) 0))) := by
  have h := add_sum_erase univ (q x) (mem_univ x)
  rw [metropolisMatrix_apply_self]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  linarith

/-- For `β ≥ 0` the acceptance is at most `1`. -/
private theorem exp_neg_mul_max_le_one {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    exp (-(β * max t 0)) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (le_max_right _ _)))

/-- For `β ≥ 0` the acceptance `exp (-(β * (b - a)⁺))` is the Metropolis acceptance
`min 1 (exp (-β b) / exp (-β a))` of the weights `exp (-β a)` and `exp (-β b)`. -/
private theorem exp_neg_mul_max_sub_eq_min {β : ℝ} (hβ : 0 ≤ β) (a b : ℝ) :
    exp (-(β * max (b - a) 0)) = min 1 (exp (-(β * b)) / exp (-(β * a))) := by
  rw [← exp_sub, ← exp_zero, ← exp_monotone.map_min]
  congr 1
  rcases le_total a b with h | h <;> grind [mul_le_mul_of_nonneg_left h hβ]

/-- For a nonnegative row of the proposal summing to at most `1` and `β ≥ 0`, the probability of
staying at `x` is at least the self-proposal `q x x`. -/
theorem le_metropolisMatrix_apply_self {q : S → S → ℝ} (U : S → ℝ) {β : ℝ} {x : S}
    (hq₀ : ∀ y, 0 ≤ q x y) (hq₁ : ∑ y, q x y ≤ 1) (hβ : 0 ≤ β) :
    q x x ≤ metropolisMatrix q U β x x := by
  have h : ∑ z ∈ univ.erase x, q x z * exp (-(β * max (U z - U x) 0)) ≤
      ∑ z ∈ univ.erase x, q x z :=
    sum_le_sum fun z _ ↦ mul_le_of_le_one_right (hq₀ z) (exp_neg_mul_max_le_one hβ _)
  rw [← add_sum_erase _ _ (mem_univ x)] at hq₁
  rw [metropolisMatrix_apply_self]
  linarith

/-- For a nonnegative proposal whose rows sum to at most `1` and `β ≥ 0`, the entries of the
Metropolis matrix are nonnegative. -/
theorem metropolisMatrix_nonneg {q : S → S → ℝ} (U : S → ℝ) {β : ℝ} {x : S}
    (hq₀ : ∀ y, 0 ≤ q x y) (hq₁ : ∑ y, q x y ≤ 1) (hβ : 0 ≤ β) (y : S) :
    0 ≤ metropolisMatrix q U β x y :=
  acceptRejectMatrix_nonneg hq₀ hq₁ (fun _ ↦ (exp_pos _).le)
    (fun _ ↦ exp_neg_mul_max_le_one hβ _) y

/-- For a nonnegative row of the proposal summing to at most `1` and `β ≥ 0`, the probability of
staying at `x` is at least the rejected part `q x y * (1 - exp (-(β * (U y - U x))))` of the
proposal of any state `y`. -/
theorem mul_one_sub_exp_neg_le_metropolisMatrix_apply_self {q : S → S → ℝ} (U : S → ℝ) {β : ℝ}
    {x : S} (hq₀ : ∀ y, 0 ≤ q x y) (hq₁ : ∑ y, q x y ≤ 1) (hβ : 0 ≤ β) (y : S) :
    q x y * (1 - exp (-(β * (U y - U x)))) ≤ metropolisMatrix q U β x x := by
  rcases eq_or_ne y x with rfl | hy
  · simpa using metropolisMatrix_nonneg U hq₀ hq₁ hβ y
  have hterm := single_le_sum (f := fun w ↦ q x w * (1 - exp (-(β * max (U w - U x) 0))))
    (fun w _ ↦ mul_nonneg (hq₀ w) (sub_nonneg.mpr (exp_neg_mul_max_le_one hβ _)))
    (mem_erase.mpr ⟨hy, mem_univ y⟩)
  have hmax : q x y * (1 - exp (-(β * (U y - U x)))) ≤
      q x y * (1 - exp (-(β * max (U y - U x) 0))) := by
    gcongr
    exacts [hq₀ y, le_max_left _ _]
  have hrow := add_sum_erase univ (q x) (mem_univ x)
  rw [metropolisMatrix_apply_self]
  simp only [mul_sub, mul_one, sum_sub_distrib] at hterm hmax ⊢
  linarith [hq₀ x]

/-- For a step `x ≠ y` with `q x y ≥ 0`, `0 ≤ β` and an energy increase `U y - U x ≤ L` with
`0 ≤ L`, the Metropolis transition probability from `x` to `y` is at least
`q x y * exp (-(β * L))`. -/
theorem mul_exp_neg_le_metropolisMatrix {q : S → S → ℝ} {U : S → ℝ} {β L : ℝ} {x y : S}
    (hxy : x ≠ y) (hq : 0 ≤ q x y) (hβ : 0 ≤ β) (hL₀ : 0 ≤ L) (hL : U y - U x ≤ L) :
    q x y * exp (-(β * L)) ≤ metropolisMatrix q U β x y := by
  simp only [acceptRejectMatrix_apply_of_ne _ _ hxy, Matrix.of_apply]
  gcongr
  exact max_le hL hL₀

/-- At `β = 0` every proposal is accepted: for a proposal with rows summing to `1`, the
Metropolis matrix is the proposal. -/
theorem metropolisMatrix_zero_right {q : S → S → ℝ} (U : S → ℝ) (hq₁ : ∀ x, ∑ y, q x y = 1) :
    metropolisMatrix q U 0 = .of q := by
  ext x y
  simp [acceptRejectMatrix_apply, hq₁]

/-- For a symmetric proposal and `β ≥ 0`, the Metropolis matrix is the Metropolis–Hastings matrix
of the weights `exp (-β U)`: the acceptance `exp (-(β * (U y - U x)⁺))` is
`min 1 (exp (-β U y) / exp (-β U x))`. -/
theorem metropolisMatrix_eq_metropolisHastingsMatrix {q : S → S → ℝ} (U : S → ℝ) {β : ℝ}
    (hqs : ∀ x y, q x y = q y x) (hβ : 0 ≤ β) :
    metropolisMatrix q U β = metropolisHastingsMatrix (fun x ↦ exp (-(β * U x))) (.of q) := by
  have h (x y : S) : q x y * exp (-(β * max (U y - U x) 0)) =
      Matrix.of q x y * metropolisAcceptance (fun x ↦ exp (-(β * U x))) (.of q) x y := by
    rcases eq_or_ne (q x y) 0 with h | h
    · simp [h]
    rw [metropolisAcceptance_of_eq («π» := fun x ↦ exp (-(β * U x))) (q := .of q) (x := x) (y := y)
      (by simpa using hqs y x) (by simpa using h) (exp_pos _).ne', exp_neg_mul_max_sub_eq_min hβ,
      Matrix.of_apply]
  ext x y
  simp only [acceptRejectMatrix_apply, Matrix.of_apply] at h ⊢
  simp only [h]

/-- The flux `exp (-β U x) * q x y * exp (-(β * (U y - U x)⁺))` of the Metropolis matrix from `x`
to `y` is `q x y * exp (-(β * max (U x) (U y)))`, for every `β`. -/
private theorem exp_neg_mul_mul_metropolisMatrix {q : S → S → ℝ} (U : S → ℝ) (β : ℝ) {x y : S}
    (h : x ≠ y) : exp (-(β * U x)) * metropolisMatrix q U β x y =
      q x y * exp (-(β * max (U x) (U y))) := by
  have hmax : max (U x) (U y) = U x + max (U y - U x) 0 := by
    grind
  simp only [acceptRejectMatrix_apply_of_ne _ _ h, Matrix.of_apply]
  rw [mul_left_comm, ← exp_add, hmax, mul_add, neg_add]

/-- For a symmetric proposal, the flux of the Metropolis matrix from `x` to `y` against the weights
`exp (-β U)` equals the flux from `y` to `x`, for every `β`. -/
private theorem exp_neg_mul_mul_metropolisMatrix_comm {q : S → S → ℝ} (U : S → ℝ) (β : ℝ)
    (hqs : ∀ x y, q x y = q y x) (x y : S) : exp (-(β * U x)) * metropolisMatrix q U β x y =
      exp (-(β * U y)) * metropolisMatrix q U β y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  rw [exp_neg_mul_mul_metropolisMatrix U β h, exp_neg_mul_mul_metropolisMatrix U β h.symm,
    hqs y x, max_comm (U y) (U x)]

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The **Metropolis kernel** of a proposal `q`, an energy `U` and an inverse temperature `β`: the
accept–reject kernel with transition matrix `TauCeti.metropolisMatrix q U β` (negative entries,
which do not occur for a nonnegative proposal with rows summing to at most `1` and `β ≥ 0`, are
replaced by `0`). -/
abbrev metropolis (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) : Kernel S S :=
  acceptRejectKernel (.of q) fun x y ↦ exp (-(β * max (U y - U x) 0))

/-- For a nonnegative row of the proposal summing to at most `1` and `β ≥ 0`, the transition
probability from `x` to `y` is the entry of the Metropolis matrix. -/
theorem metropolis_real_singleton {q : S → S → ℝ} (U : S → ℝ) {β : ℝ} {x : S}
    (hq₀ : ∀ y, 0 ≤ q x y) (hq₁ : ∑ y, q x y ≤ 1) (hβ : 0 ≤ β) (y : S) :
    (metropolis q U β x).real {y} = metropolisMatrix q U β x y :=
  acceptRejectKernel_real_singleton hq₀ hq₁ (fun _ ↦ (exp_pos _).le)
    (fun _ ↦ exp_neg_mul_max_le_one hβ _) y

/-- For a nonnegative proposal whose rows sum to at most `1` and `β ≥ 0`, the Metropolis kernel is
Markov. -/
theorem isMarkovKernel_metropolis {q : S → S → ℝ} (U : S → ℝ) {β : ℝ} (hq₀ : ∀ x y, 0 ≤ q x y)
    (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (hβ : 0 ≤ β) : IsMarkovKernel (metropolis q U β) :=
  isMarkovKernel_acceptRejectKernel hq₀ hq₁ (fun _ _ ↦ (exp_pos _).le)
    (fun _ _ ↦ exp_neg_mul_max_le_one hβ _)

/-- For a symmetric proposal and `β ≥ 0`, the Metropolis kernel is the Metropolis–Hastings kernel
of the weights `exp (-β U)`. -/
theorem metropolis_eq_metropolisHastingsKernel {q : S → S → ℝ} (U : S → ℝ) {β : ℝ}
    (hqs : ∀ x y, q x y = q y x) (hβ : 0 ≤ β) :
    metropolis q U β = metropolisHastingsKernel (fun x ↦ exp (-(β * U x))) (.of q) :=
  acceptRejectKernel_congr_matrix (metropolisMatrix_eq_metropolisHastingsMatrix U hqs hβ)

/-- **Detailed balance** for the Metropolis kernel: for a symmetric proposal, the Metropolis kernel
is reversible with respect to the Gibbs law `π_β`, for every inverse temperature `β`. -/
theorem isReversible_metropolis {q : S → S → ℝ} (U : S → ℝ) (β : ℝ)
    (hqs : ∀ x y, q x y = q y x) : (metropolis q U β).IsReversible (gibbs U β) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · intro A B _ _
    simp [Measure.eq_zero_of_isEmpty (gibbs U β)]
  rw [Kernel.isReversible_iff_isSymm_diagonal_mul]
  refine Matrix.IsSymm.ext fun a b ↦ ?_
  have hZ (x : S) : 0 ≤ exp (-(β * U x)) / ∑ y, exp (-(β * U y)) :=
    div_nonneg (exp_pos _).le (sum_nonneg fun _ _ ↦ (exp_pos _).le)
  simp only [Matrix.diagonal_mul, toMatrix_acceptRejectKernel_apply, gibbs_singleton,
    ENNReal.toNNReal_ofReal]
  rw [← Real.toNNReal_mul (hZ b), ← Real.toNNReal_mul (hZ a), div_mul_eq_mul_div,
    exp_neg_mul_mul_metropolisMatrix_comm U β hqs b a, div_mul_eq_mul_div]

/-- For a symmetric proposal, the Gibbs law `π_β` is invariant under the Metropolis kernel
whenever that kernel is Markov, for instance by `TauCeti.isMarkovKernel_metropolis`. -/
theorem invariant_metropolis {q : S → S → ℝ} (U : S → ℝ) (β : ℝ) (hqs : ∀ x y, q x y = q y x)
    [IsMarkovKernel (metropolis q U β)] : (metropolis q U β).Invariant (gibbs U β) :=
  (isReversible_metropolis U β hqs).invariant

/-- **The Metropolis chain is its own time reversal.** For a symmetric proposal, a Markov
Metropolis kernel on a nonempty set is its own posterior under the Gibbs law `π_β`: the stationary
chain run backwards in time moves by the same kernel. -/
theorem posterior_metropolis [Nonempty S] {q : S → S → ℝ} (U : S → ℝ) (β : ℝ)
    (hqs : ∀ x y, q x y = q y x) [IsMarkovKernel (metropolis q U β)] :
    (metropolis q U β)†(gibbs U β) = metropolis q U β :=
  (isReversible_metropolis U β hqs).posterior_eq fun x ↦ (gibbs_singleton_pos U β x).ne'

end TauCeti
