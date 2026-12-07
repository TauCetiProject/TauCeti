/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gibbs.Basic
public import TauCeti.Statistics.Bayes.MetropolisHastings
import TauCeti.Basic.ENNReal.Real

/-!
# The Metropolis kernel of an energy

Let `S` be a finite set, `q : S → S → ℝ` a proposal matrix, `U : S → ℝ` an energy and `β : ℝ` an
inverse temperature. The Metropolis kernel `TauCeti.metropolis q U β` moves from `x` to `y ≠ x`
with probability `q x y * exp (-(β * (U y - U x)⁺))`, and stays at `x` with the remaining
probability: a proposed move to `y` is accepted with probability `exp (-(β * (U y - U x)⁺))`, so
always when it does not raise the energy, and is otherwise rejected. Its transition matrix is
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
is invariant whenever the kernel is Markov (`TauCeti.invariant_metropolis`). This is what makes
the time-inhomogeneous chain of Metropolis kernels at increasing inverse temperatures, simulated
annealing, follow the Gibbs laws that concentrate on the minimizers of `U`.

## Main definitions

* `TauCeti.metropolisMatrix q U β`: the transition matrix of the Metropolis chain.
* `TauCeti.metropolis q U β`: the Metropolis kernel, with that transition matrix (negative
  entries, which do not occur for a proposal and `β ≥ 0`, are replaced by `0`).

## Main statements

* `TauCeti.metropolisMatrix_apply_self_of_sum_eq_one`: the probability of staying at a state is
  the self-proposal plus the rejected part of the proposal.
* `TauCeti.metropolisMatrix_zero_right`: at `β = 0` the transition matrix is the proposal.
* `TauCeti.isMarkovKernel_metropolis`: the Metropolis kernel is Markov.
* `TauCeti.metropolis_eq_metropolisHastingsKernel`: for a symmetric proposal and `β ≥ 0`, it is
  the Metropolis–Hastings kernel of the weights `exp (-β U)`.
* `TauCeti.isReversible_metropolis`, `TauCeti.invariant_metropolis`: for a symmetric proposal,
  the Gibbs law is reversible, and invariant when the kernel is Markov.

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

/-- The **Metropolis matrix** of a proposal `q`, an energy `U` and an inverse temperature `β`:
off the diagonal, the proposal `q x y` times the acceptance `exp (-(β * (U y - U x)⁺))`; the
diagonal also carries the probability `1 - ∑ z, q x z * exp (-(β * (U z - U x)⁺))` of a rejected
proposal. -/
def metropolisMatrix (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ q x y * exp (-(β * max (U y - U x) 0)) +
    if x = y then 1 - ∑ z, q x z * exp (-(β * max (U z - U x) 0)) else 0

theorem metropolisMatrix_apply (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) (x y : S) :
    metropolisMatrix q U β x y = q x y * exp (-(β * max (U y - U x) 0)) +
      if x = y then 1 - ∑ z, q x z * exp (-(β * max (U z - U x) 0)) else 0 := (rfl)

/-- Off the diagonal, the Metropolis matrix is the proposal times the acceptance. -/
@[simp]
theorem metropolisMatrix_apply_of_ne (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) {x y : S}
    (h : x ≠ y) : metropolisMatrix q U β x y = q x y * exp (-(β * max (U y - U x) 0)) := by
  simp [metropolisMatrix_apply, h]

/-- The diagonal entry of the Metropolis matrix: one minus the accepted moves to other states. -/
theorem metropolisMatrix_apply_self (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) (x : S) :
    metropolisMatrix q U β x x =
      1 - ∑ z ∈ univ.erase x, q x z * exp (-(β * max (U z - U x) 0)) := by
  rw [metropolisMatrix_apply, ← add_sum_erase _ _ (mem_univ x)]
  simp only [↓reduceIte, sub_self, max_self, mul_zero, neg_zero, exp_zero, mul_one]
  ring

/-- Every row of the Metropolis matrix sums to `1`. -/
@[simp]
theorem sum_metropolisMatrix (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) (x : S) :
    ∑ y, metropolisMatrix q U β x y = 1 := by
  simp [metropolisMatrix_apply, sum_add_distrib]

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
    0 ≤ metropolisMatrix q U β x y := by
  rcases eq_or_ne x y with rfl | h
  · exact (hq₀ x).trans (le_metropolisMatrix_apply_self U hq₀ hq₁ hβ)
  · rw [metropolisMatrix_apply_of_ne _ _ _ h]
    exact mul_nonneg (hq₀ y) (exp_pos _).le

/-- At `β = 0` every proposal is accepted: for a proposal with rows summing to `1`, the
Metropolis matrix is the proposal. -/
theorem metropolisMatrix_zero_right {q : S → S → ℝ} (U : S → ℝ) (hq₁ : ∀ x, ∑ y, q x y = 1) :
    metropolisMatrix q U 0 = q := by
  ext x y
  simp [metropolisMatrix_apply, hq₁]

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
    have hacc := metropolisAcceptance_of_eq («π» := fun x ↦ exp (-(β * U x))) (q := .of q)
      (x := x) (y := y) (by simpa using hqs y x) (by simpa using h) (exp_pos _).ne'
    simp only [hacc, Matrix.of_apply]
    rw [← exp_sub, ← exp_zero,
      ← exp_monotone.map_min, mul_max_of_nonneg _ _ hβ, mul_zero, ← min_neg_neg, neg_zero,
      min_comm]
    ring_nf
  ext x y
  rw [metropolisMatrix_apply, metropolisHastingsMatrix_apply]
  simp only [h]

/-- The flux `exp (-β U x) * q x y * exp (-(β * (U y - U x)⁺))` of the Metropolis matrix from `x`
to `y` is `q x y * exp (-(β * max (U x) (U y)))`, for every `β`. -/
private theorem exp_neg_mul_mul_metropolisMatrix {q : S → S → ℝ} (U : S → ℝ) (β : ℝ) {x y : S}
    (h : x ≠ y) : exp (-(β * U x)) * metropolisMatrix q U β x y =
      q x y * exp (-(β * max (U x) (U y))) := by
  have hmax : max (U x) (U y) = U x + max (U y - U x) 0 := by
    rw [← max_add_add_left, add_sub_cancel, add_zero, max_comm]
  rw [metropolisMatrix_apply_of_ne _ _ _ h, mul_left_comm, ← exp_add, hmax]
  ring_nf

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The **Metropolis kernel** of a proposal `q`, an energy `U` and an inverse temperature `β`, with
transition matrix `TauCeti.metropolisMatrix q U β` (negative entries, which do not occur for a
nonnegative proposal with rows summing to at most `1` and `β ≥ 0`, are replaced by `0`). -/
def metropolis (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) : Kernel S S :=
  Kernel.ofFunOfCountable fun x ↦
    ∑ y, ENNReal.ofReal (metropolisMatrix q U β x y) • Measure.dirac y

theorem metropolis_apply (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) (x : S) :
    metropolis q U β x = ∑ y, ENNReal.ofReal (metropolisMatrix q U β x y) • Measure.dirac y :=
  (rfl)

@[simp]
theorem metropolis_apply_singleton (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) (x y : S) :
    metropolis q U β x {y} = ENNReal.ofReal (metropolisMatrix q U β x y) := by
  rw [metropolis_apply, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

/-- For a nonnegative row of the proposal summing to at most `1` and `β ≥ 0`, the transition
probability from `x` to `y` is the entry of the Metropolis matrix. -/
theorem metropolis_real_singleton {q : S → S → ℝ} (U : S → ℝ) {β : ℝ} {x : S}
    (hq₀ : ∀ y, 0 ≤ q x y) (hq₁ : ∑ y, q x y ≤ 1) (hβ : 0 ≤ β) (y : S) :
    (metropolis q U β x).real {y} = metropolisMatrix q U β x y := by
  rw [measureReal_def, metropolis_apply_singleton,
    ENNReal.toReal_ofReal (metropolisMatrix_nonneg U hq₀ hq₁ hβ y)]

instance (q : S → S → ℝ) (U : S → ℝ) (β : ℝ) : IsFiniteKernel (metropolis q U β) := by
  have (x : S) : IsFiniteMeasure (metropolis q U β x) := by
    have (y : S) := (Measure.dirac y).smul_finite
      (ENNReal.ofReal_ne_top (r := metropolisMatrix q U β x y))
    rw [metropolis_apply]
    infer_instance
  exact ⟨⟨∑ x, metropolis q U β x Set.univ, ENNReal.sum_lt_top.2 fun _ _ ↦ measure_lt_top _ _,
    fun x ↦ single_le_sum (f := fun x ↦ metropolis q U β x Set.univ) (fun _ _ ↦ bot_le)
      (mem_univ x)⟩⟩

/-- For a nonnegative proposal whose rows sum to at most `1` and `β ≥ 0`, the Metropolis kernel is
Markov. -/
theorem isMarkovKernel_metropolis {q : S → S → ℝ} (U : S → ℝ) {β : ℝ} (hq₀ : ∀ x y, 0 ≤ q x y)
    (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (hβ : 0 ≤ β) : IsMarkovKernel (metropolis q U β) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have h := ENNReal.ofReal_sum_of_nonneg (s := univ) (f := fun y ↦ metropolisMatrix q U β x y)
    fun y _ ↦ metropolisMatrix_nonneg U (hq₀ x) (hq₁ x) hβ y
  simp only [sum_metropolisMatrix, ENNReal.ofReal_one] at h
  simp [metropolis_apply, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, ← h]

/-- For a symmetric proposal and `β ≥ 0`, the Metropolis kernel is the Metropolis–Hastings kernel
of the weights `exp (-β U)`. -/
theorem metropolis_eq_metropolisHastingsKernel {q : S → S → ℝ} (U : S → ℝ) {β : ℝ}
    (hqs : ∀ x y, q x y = q y x) (hβ : 0 ≤ β) :
    metropolis q U β = metropolisHastingsKernel (fun x ↦ exp (-(β * U x))) (.of q) := by
  ext1 x
  rw [metropolis_apply, metropolisHastingsKernel_apply,
    metropolisMatrix_eq_metropolisHastingsMatrix U hqs hβ]

/-- **Detailed balance** for the Metropolis kernel: for a symmetric proposal, the Metropolis kernel
is reversible with respect to the Gibbs law `π_β`, for every inverse temperature `β`. -/
theorem isReversible_metropolis {q : S → S → ℝ} (U : S → ℝ) (β : ℝ)
    (hqs : ∀ x y, q x y = q y x) : (metropolis q U β).IsReversible (gibbs U β) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · intro A B _ _
    simp [Measure.eq_zero_of_isEmpty (gibbs U β)]
  rw [Kernel.isReversible_iff_isSymm_diagonal_mul]
  refine Matrix.IsSymm.ext fun a b ↦ ?_
  rcases eq_or_ne a b with rfl | hab
  · rfl
  set Z := ∑ y, exp (-(β * U y))
  have hZ (x : S) : 0 ≤ exp (-(β * U x)) / Z :=
    div_nonneg (exp_pos _).le (sum_nonneg fun _ _ ↦ (exp_pos _).le)
  have hflux (x y : S) (h : x ≠ y) : exp (-(β * U x)) / Z * metropolisMatrix q U β x y =
      Z⁻¹ * (q x y * exp (-(β * max (U x) (U y)))) := by
    rw [div_eq_inv_mul, mul_assoc, exp_neg_mul_mul_metropolisMatrix U β h]
  simp only [Matrix.diagonal_mul, Kernel.toMatrix_apply, metropolis_apply_singleton,
    gibbs_singleton, ENNReal.toNNReal_ofReal]
  rw [← Real.toNNReal_mul (hZ b), ← Real.toNNReal_mul (hZ a), hflux b a hab.symm, hflux a b hab,
    hqs, max_comm]

/-- For a nonnegative symmetric proposal whose rows sum to at most `1` and `β ≥ 0`, the Gibbs law
`π_β` is invariant under the Metropolis kernel. -/
theorem invariant_metropolis {q : S → S → ℝ} (U : S → ℝ) {β : ℝ} (hq₀ : ∀ x y, 0 ≤ q x y)
    (hq₁ : ∀ x, ∑ y, q x y ≤ 1) (hqs : ∀ x y, q x y = q y x) (hβ : 0 ≤ β) :
    (metropolis q U β).Invariant (gibbs U β) :=
  have := isMarkovKernel_metropolis U hq₀ hq₁ hβ
  (isReversible_metropolis U β hqs).invariant

end TauCeti
