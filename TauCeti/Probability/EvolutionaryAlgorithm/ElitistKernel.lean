/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

/-!
# Bit strings, mutation masks and the elitist mutation chain

The simplest evolutionary algorithms search the bit strings `Fin n → Bool` (with `true` for a
one) for a maximum of an objective `f`. One step of the elitist algorithm draws a *mask*
`m : Fin n → Bool` from a fixed law `M`, forms the *offspring* `x ∆ m` by flipping the bits of
the current string `x` where the mask is `true` (the symmetric difference, which on `Bool` is
exclusive or), and replaces `x` by its offspring when `f x ≤ f (x ∆ m)`. Offspring of equal
value are accepted. Either choice preserves every bit where the mask is `false`.
The successive strings form a Markov chain, whose kernel is
`TauCeti.elitistKernel`; the runtime of the algorithm is a hitting time of this chain.

The two standard mutation laws are *standard bit mutation* with rate `p`, which flips each bit
independently with probability `p`, and *random local search*, which flips one uniformly chosen
bit. The two standard objectives are `oneMax`, the number of ones, and `leadingOnes`, the length
of the longest all-ones prefix.
If the first zero is at position `i`, the LeadingOnes value
is `i` and only the mask bits before `i` determine whether mutation lowers that value.

## Main definitions

* `TauCeti.oneMax x`: the number of ones of `x`.
* `TauCeti.leadingOnes x`: the number of positions `i` with `x j = true` for all `j ≤ i`.
* `TauCeti.elitistStep f x m`: the offspring `x ∆ m` when `f x ≤ f (x ∆ m)`, otherwise `x`.
* `TauCeti.elitistKernel f M`: the Markov kernel `x ↦ M.map (elitistStep f x)` of the elitist
  algorithm with mask law `M`.
* `TauCeti.bitFlipMask n p`: the law of a mask whose bits are independent and `true` with
  probability `p`.
* `TauCeti.rlsMask n`: the law of a mask with exactly one `true` bit, at a uniform position.

## Main statements

* `TauCeti.lt_leadingOnes_iff`: `i < leadingOnes x` exactly when `x j = true` for all `j ≤ i`.
* `TauCeti.le_leadingOnes_iff` tests `i ≤ leadingOnes x` using only the bits before `i`.
* `TauCeti.leadingOnes_eq_iff` identifies level `i < n` by the first zero at position `i`.
* `LE.le.le_leadingOnes_symmDiff_iff` says that a prefix of ones survives mutation exactly
  when the mask leaves every bit of that prefix unchanged.
* `TauCeti.oneMax_eq_iff_forall_eq_true` and `TauCeti.leadingOnes_eq_iff_forall_eq_true`: both
  objectives take their largest value `n` exactly at the all-ones string.
* `TauCeti.elitistStep_apply_of_eq_false`: a bit outside the mask stays unchanged whether the
  offspring is accepted or rejected.
* `TauCeti.elitistKernel_apply_of_notMem`: started outside a set `s`, the elitist chain enters
  `s` with the probability of the masks whose offspring is accepted and lies in `s`.
* `TauCeti.elitistKernel_apply_setOf_lt`: the elitist chain never lowers the objective;
  `TauCeti.elitistKernel_apply_setOf_gt`: it raises the objective with the probability that the
  offspring is strictly better.
* `TauCeti.bitFlipMask_apply_pi`: under standard bit mutation a box of masks has the product of
  the per-bit probabilities.
* `TauCeti.bitFlipMask_apply_singleton`: a mask with `a` ones and `b` zeros has probability
  `p ^ a * (1 - p) ^ b` under standard bit mutation.
* `TauCeti.rlsMask_apply`: under random local search, a set of masks has probability the number
  of positions whose one-bit mask it contains, divided by `n`.

## References

* B. Doerr, *Better runtime guarantees via stochastic domination*, arXiv:1801.04487v5 (2018),
  Algorithm 1.
* J. Lengler, *Drift analysis*, arXiv:1712.00964v2 (2018), Algorithm 1 and the definitions of
  OneMax and LeadingOnes, p. 9.
-/

public section

open MeasureTheory ProbabilityTheory Finset unitInterval
open scoped symmDiff ENNReal

namespace TauCeti

variable {n : ℕ}

/-! ### The objectives OneMax and LeadingOnes -/

/-- `oneMax x` is the number of ones of the bit string `x`. -/
def oneMax (x : Fin n → Bool) : ℕ := #{i | x i = true}

theorem oneMax_def (x : Fin n → Bool) : oneMax x = #{i | x i = true} := (rfl)

theorem oneMax_le (x : Fin n → Bool) : oneMax x ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The number of ones and the number of zeros of a bit string add up to its length. -/
theorem oneMax_add_card_eq_false (x : Fin n → Bool) : oneMax x + #{i | x i = false} = n := by
  simpa [oneMax_def] using card_filter_add_card_filter_not (s := univ) fun i => x i = true

/-- OneMax is the Hamming distance to the all-zeros string. -/
theorem oneMax_eq_hammingDist (x : Fin n → Bool) : oneMax x = hammingDist x fun _ => false := by
  simp [oneMax_def, hammingDist]

/-- OneMax takes its largest value `n` exactly at the all-ones string. -/
@[simp]
theorem oneMax_eq_iff_forall_eq_true {x : Fin n → Bool} : oneMax x = n ↔ ∀ i, x i = true := by
  -- The ones and the zeros add up to `n`, so all bits are ones exactly when there is no zero.
  have hzero : oneMax x = n ↔ #{i | x i = false} = 0 := by
    have := oneMax_add_card_eq_false x
    omega
  rw [hzero, card_eq_zero, filter_eq_empty_iff]
  simp

/-- `leadingOnes x` is the number of positions `i` such that `x j = true` for every `j ≤ i`: the
length of the longest all-ones prefix of `x`. -/
def leadingOnes (x : Fin n → Bool) : ℕ := #{i | ∀ j ≤ i, x j = true}

theorem leadingOnes_def (x : Fin n → Bool) : leadingOnes x = #{i | ∀ j ≤ i, x j = true} :=
  (rfl)

theorem leadingOnes_le (x : Fin n → Bool) : leadingOnes x ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- A position lies in the leading block of ones exactly when it and all positions before it
carry a one. -/
theorem lt_leadingOnes_iff {x : Fin n → Bool} {i : Fin n} :
    (i : ℕ) < leadingOnes x ↔ ∀ j ≤ i, x j = true := by
  rw [leadingOnes_def]
  constructor
  · intro h
    by_contra hi
    refine h.not_ge ((card_le_card fun k hk => ?_).trans_eq (Fin.card_Iio i))
    rw [mem_filter] at hk
    exact mem_Iio.2 (lt_of_not_ge fun hik => hi fun j hj => hk.2 j (hj.trans hik))
  · intro h
    refine Nat.lt_of_lt_of_le (Nat.lt_succ_self i) ((Fin.card_Iic i).symm.trans_le ?_)
    exact card_le_card fun k hk => mem_filter.2
      ⟨mem_univ k, fun j hj => h j (hj.trans (mem_Iic.1 hk))⟩

theorem apply_eq_true_of_lt_leadingOnes {x : Fin n → Bool} {i : Fin n}
    (h : (i : ℕ) < leadingOnes x) : x i = true :=
  lt_leadingOnes_iff.1 h i le_rfl

/-- A string has at least `i` leading ones exactly when every bit before `i` is a one. -/
theorem le_leadingOnes_iff {i : Fin n} {x : Fin n → Bool} :
    i.val ≤ leadingOnes x ↔ ∀ j < i, x j = true := by
  refine ⟨fun h j hj => apply_eq_true_of_lt_leadingOnes ((Fin.lt_def.mp hj).trans_le h), ?_⟩
  intro h
  refine le_of_forall_lt fun k hk => ?_
  lift k to Fin n using hk.trans i.isLt
  exact lt_leadingOnes_iff.mpr fun j hj => h j (hj.trans_lt (Fin.lt_def.mpr hk))

/-- Level `i` consists of the strings with their first zero at position `i`. -/
theorem leadingOnes_eq_iff {i : Fin n} {x : Fin n → Bool} :
    leadingOnes x = i.val ↔ (∀ j < i, x j = true) ∧ x i = false := by
  rw [eq_comm, le_antisymm_iff, le_leadingOnes_iff, ← not_lt, lt_leadingOnes_iff]
  grind

/-- A prefix of `i` ones survives mutation exactly when the mask leaves all `i` bits alone. -/
theorem _root_.LE.le.le_leadingOnes_symmDiff_iff {i : Fin n} {x m : Fin n → Bool}
    (hx : i.val ≤ leadingOnes x) :
    i.val ≤ leadingOnes (x ∆ m) ↔ ∀ j < i, m j = false := by
  rw [le_leadingOnes_iff]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  simp [Bool.symmDiff_eq_xor, le_leadingOnes_iff.mp hx j hj]

/-- The bit right after the leading block of ones is a zero. -/
theorem apply_leadingOnes_eq_false {x : Fin n → Bool} (h : leadingOnes x < n) :
    x ⟨leadingOnes x, h⟩ = false :=
  ((leadingOnes_eq_iff (x := x) (i := ⟨leadingOnes x, h⟩)).mp rfl).2

/-- LeadingOnes takes its largest value `n` exactly at the all-ones string. -/
@[simp]
theorem leadingOnes_eq_iff_forall_eq_true {x : Fin n → Bool} :
    leadingOnes x = n ↔ ∀ i, x i = true := by
  refine ⟨fun h i => apply_eq_true_of_lt_leadingOnes (h.symm ▸ i.isLt), fun h => ?_⟩
  simp [leadingOnes_def, h]

/-! ### The elitist step and the elitist kernel -/

section Elitist

variable {α : Type*} [LE α] [DecidableLE α]

/-- One step of the elitist algorithm with objective `f` from the string `x` with the mask `m`:
the offspring `x ∆ m` if it is at least as good as `x`, and `x` otherwise. -/
def elitistStep (f : (Fin n → Bool) → α) (x m : Fin n → Bool) : Fin n → Bool :=
  if f x ≤ f (x ∆ m) then x ∆ m else x

@[simp]
theorem elitistStep_of_le {f : (Fin n → Bool) → α} {x m : Fin n → Bool}
    (h : f x ≤ f (x ∆ m)) : elitistStep f x m = x ∆ m := by
  simp [elitistStep, h]

@[simp]
theorem elitistStep_of_not_le {f : (Fin n → Bool) → α} {x m : Fin n → Bool}
    (h : ¬f x ≤ f (x ∆ m)) : elitistStep f x m = x := by
  simp [elitistStep, h]

/-- An elitist step preserves every bit that the mask leaves unflipped.
Doerr uses this observation in the proof of Theorem 1.9.4 (arXiv:1801.06733v6). -/
@[simp]
theorem elitistStep_apply_of_eq_false (f : (Fin n → Bool) → α) (x : Fin n → Bool)
    {m : Fin n → Bool} {i : Fin n} (hm : m i = false) : elitistStep f x m i = x i := by
  by_cases h : f x ≤ f (x ∆ m) <;> simp [h, hm]

/-- The kernel of the elitist algorithm with objective `f` and mask law `M`: from `x` it moves to
`elitistStep f x m` for a mask `m` drawn from `M`. -/
noncomputable def elitistKernel (f : (Fin n → Bool) → α) (M : Measure (Fin n → Bool)) :
    Kernel (Fin n → Bool) (Fin n → Bool) :=
  Kernel.ofFunOfCountable fun x => M.map (elitistStep f x)

theorem elitistKernel_apply (f : (Fin n → Bool) → α) (M : Measure (Fin n → Bool))
    (x : Fin n → Bool) : elitistKernel f M x = M.map (elitistStep f x) := (rfl)

instance (f : (Fin n → Bool) → α) (M : Measure (Fin n → Bool)) [IsProbabilityMeasure M] :
    IsMarkovKernel (elitistKernel f M) :=
  ⟨fun x => by
    rw [elitistKernel_apply]
    infer_instance⟩

/-- The probability that the elitist chain moves from `x` into the set `s` is the probability of
the masks whose elitist step from `x` lands in `s`. -/
theorem elitistKernel_apply_apply (f : (Fin n → Bool) → α) (M : Measure (Fin n → Bool))
    (x : Fin n → Bool) (s : Set (Fin n → Bool)) :
    elitistKernel f M x s = M (elitistStep f x ⁻¹' s) := by
  rw [elitistKernel_apply, Measure.map_apply (measurable_of_countable _) (.of_discrete)]

/-- Started outside the set `s`, the elitist chain enters `s` exactly when the offspring is
accepted and lies in `s`. -/
theorem elitistKernel_apply_of_notMem (f : (Fin n → Bool) → α) (M : Measure (Fin n → Bool))
    {x : Fin n → Bool} {s : Set (Fin n → Bool)} (hx : x ∉ s) :
    elitistKernel f M x s = M {m | f x ≤ f (x ∆ m) ∧ x ∆ m ∈ s} := by
  rw [elitistKernel_apply_apply]
  congr 1
  ext m
  by_cases h : f x ≤ f (x ∆ m)
  · simp [h]
  · simp [h, hx]

/-- With a deterministic mask `m` the elitist chain moves deterministically to
`elitistStep f x m`. -/
@[simp]
theorem elitistKernel_dirac_apply (f : (Fin n → Bool) → α) (m x : Fin n → Bool) :
    elitistKernel f (Measure.dirac m) x = Measure.dirac (elitistStep f x m) := by
  rw [elitistKernel_apply, Measure.map_dirac]

end Elitist

section Monotone

variable {α : Type*} [Preorder α] [DecidableLE α]

/-- An elitist step never lowers the objective. -/
theorem le_elitistStep (f : (Fin n → Bool) → α) (x m : Fin n → Bool) :
    f x ≤ f (elitistStep f x m) := by
  by_cases h : f x ≤ f (x ∆ m)
  · rwa [elitistStep_of_le h]
  · rw [elitistStep_of_not_le h]

/-- The elitist chain never moves to a string of lower objective value. -/
@[simp]
theorem elitistKernel_apply_setOf_lt (f : (Fin n → Bool) → α) (M : Measure (Fin n → Bool))
    (x : Fin n → Bool) : elitistKernel f M x {y | f y < f x} = 0 := by
  simp [elitistKernel_apply_apply, fun m => (le_elitistStep f x m).not_gt]

/-- The elitist chain moves from `x` to a string of strictly larger objective value exactly when
the offspring is strictly better than `x`. -/
theorem elitistKernel_apply_setOf_gt (f : (Fin n → Bool) → α) (M : Measure (Fin n → Bool))
    (x : Fin n → Bool) : elitistKernel f M x {y | f x < f y} = M {m | f x < f (x ∆ m)} := by
  rw [elitistKernel_apply_of_notMem f M (lt_irrefl (f x))]
  congr 1
  ext m
  simpa using fun h => h.le

end Monotone

/-! ### Standard bit mutation and random local search -/

/-- Standard bit mutation with rate `p`: the law of a mask whose bits are independent and `true`
(flip the bit) with probability `p`. -/
noncomputable def bitFlipMask (n : ℕ) (p : I) : Measure (Fin n → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false p

instance (n : ℕ) (p : I) : IsProbabilityMeasure (bitFlipMask n p) := by
  unfold bitFlipMask
  infer_instance

theorem bitFlipMask_def (n : ℕ) (p : I) :
    bitFlipMask n p = Measure.pi fun _ => bernoulliMeasure true false p := (rfl)

/-- Under standard bit mutation the bits of the mask are independent: a box of masks has the
product of the per-bit probabilities. -/
theorem bitFlipMask_apply_pi (p : I) (s : Fin n → Set Bool) :
    bitFlipMask n p (Set.univ.pi s) = ∏ i, bernoulliMeasure true false p (s i) := by
  rw [bitFlipMask_def, Measure.pi_pi]

/-- Under standard bit mutation with rate `p`, a mask with `a` ones and `b` zeros has probability
`p ^ a * (1 - p) ^ b`. -/
theorem bitFlipMask_apply_singleton (p : I) (m : Fin n → Bool) :
    bitFlipMask n p {m} = (toNNReal p : ℝ≥0∞) ^ #{i | m i = true} *
      (toNNReal (σ p) : ℝ≥0∞) ^ #{i | m i = false} := by
  have h (b : Bool) : bernoulliMeasure true false p {b} =
      if b = true then (toNNReal p : ℝ≥0∞) else toNNReal (σ p) := by
    cases b <;> simp
  simp_rw [bitFlipMask, Measure.pi_singleton, h, prod_ite, prod_const, Bool.not_eq_true]

/-- The real form of `TauCeti.bitFlipMask_apply_singleton`. -/
theorem bitFlipMask_real_apply_singleton (p : I) (m : Fin n → Bool) :
    (bitFlipMask n p).real {m} =
      (p : ℝ) ^ #{i | m i = true} * (1 - p : ℝ) ^ #{i | m i = false} := by
  simp [measureReal_def, bitFlipMask_apply_singleton, ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- With rate `1` every bit is flipped. -/
@[simp]
theorem bitFlipMask_one (n : ℕ) : bitFlipMask n 1 = Measure.dirac fun _ => true := by
  rw [bitFlipMask, bernoulliMeasure_one, ← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]

/-- With rate `0` no bit is flipped. -/
@[simp]
theorem bitFlipMask_zero (n : ℕ) : bitFlipMask n 0 = Measure.dirac fun _ => false := by
  rw [bitFlipMask, bernoulliMeasure_zero, ← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]

/-- Random local search: the law of the mask that flips exactly one bit, chosen uniformly. It is a
probability measure for `n ≥ 1`. -/
noncomputable def rlsMask (n : ℕ) : Measure (Fin n → Bool) :=
  (uniformOn (Set.univ : Set (Fin n))).map fun i j => decide (j = i)

instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (rlsMask n) := by
  unfold rlsMask
  infer_instance

/-- Under random local search, a set of masks has probability the number of positions `i` whose
one-bit mask `j ↦ decide (j = i)` it contains, divided by `n`. -/
theorem rlsMask_apply (s : Set (Fin n → Bool)) [DecidablePred (· ∈ s)] :
    rlsMask n s = #{i | (fun j => decide (j = i)) ∈ s} / n := by
  rw [rlsMask, Measure.map_apply (measurable_of_countable _) .of_discrete, uniformOn_univ,
    Fintype.card_fin, ← Measure.count_apply_finset]
  congr
  ext
  simp

/-- Under random local search, each one-bit mask has probability `1 / n`. -/
@[simp]
theorem rlsMask_apply_singleton (i : Fin n) :
    rlsMask n {fun j => decide (j = i)} = (n : ℝ≥0∞)⁻¹ := by
  simp [rlsMask_apply, funext_iff, filter_eq']

/-! ### Examples -/

/-- OneMax counts all ones, LeadingOnes only the leading ones: `oneMax 1101 = 3` and
`leadingOnes 1101 = 2`. -/
example : oneMax ![true, true, false, true] = 3 ∧ leadingOnes ![true, true, false, true] = 2 := by
  decide

/-- A string starting with a zero has no leading ones, however many ones follow. -/
example : leadingOnes ![false, true, true, true] = 0 := by decide

/-- The rate is the probability of flipping: with rate `1` the elitist chain on OneMax moves from
`00` to `11` in one step. -/
example :
    elitistKernel oneMax (bitFlipMask 2 1) (fun _ => false) = Measure.dirac fun _ => true := by
  -- Flipping every bit of `00` gives `11`.
  have hflip : ((fun _ => false) ∆ fun _ => true : Fin 2 → Bool) = fun _ => true := by decide
  rw [bitFlipMask_one, elitistKernel_dirac_apply, elitistStep_of_le (by decide), hflip]

end TauCeti
