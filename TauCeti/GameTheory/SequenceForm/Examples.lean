/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
public import TauCeti.GameTheory.SequenceForm
import Mathlib.Tactic.Linarith

/-!
# Decision processes without and with an observation

Two families of tree-form decision processes, with their sequence-form polytopes, their sequence
forms and their best-response values computed.

In the first family every decision point comes at the start of the process: the parent map is
constantly `none`. A strategy is then one mixed strategy for each decision point, chosen
independently, so the sequence-form polytope is a product of probability simplices. With a single
decision point it is the simplex of a one-shot decision.

In the second family the player makes one decision, and one of its actions, `a₀`, leads to an
observation `o : O`, after which the player decides again. The decision points are `Option O`: the
first decision is `none`, and `some o` is the decision after observing `o`. All the decision points
`some o` have the same parent, the sequence `⟨none, a₀⟩`. For a behavioral strategy, whose weights
at each decision point form a probability vector, the values of the sequence form at *each* of them
add up to its value at `⟨none, a₀⟩`, the probability of `a₀`: the observation is made by the
process, so its outcomes do not share that probability. Because the player may answer each
observation differently, the best-response value contains a sum over `o` of maxima, and not a
maximum of sums.

## Main definitions

* `TauCeti.observationParent a₀`: the parent map of the process with an observation after the
  action `a₀`.

## Main results

* `TauCeti.mem_sequenceFormPolytope_const_none_iff`,
  `TauCeti.isGreatest_linear_sequenceFormPolytope_const_none`: when every decision point is at the
  start, the polytope is the product of the simplices, and the best value is `ℓ none` plus the sum
  of the best utilities at the decision points.
* `TauCeti.mem_sequenceFormPolytope_observationParent_iff`,
  `TauCeti.isGreatest_linear_sequenceFormPolytope_observationParent`: the polytope and the best
  value of the process with an observation.

The examples test the definitions on small processes: sequence forms with explicit values, distinct
behavioral strategies with the same sequence form, weights outside the simplex, a process without
decision points, and a guessing problem with best value `1`, in which strategies that ignore the
observation have value at most `1/2`.
-/

public section

open Finset

namespace TauCeti

/-! ### Decision points at the start of the process -/

section ConstNone

variable {J : Type*} {A : J → Type*} {x : Option (Σ j, A j) → ℝ}

/-- When every decision point is at the start of the process, the sequence form lists the weights
of the actions, next to the value `1` at the empty sequence. -/
@[simp]
theorem isSequenceForm_const_none_iff {b : ∀ j, A j → ℝ} :
    IsSequenceForm (fun _ ↦ none) b x ↔ x none = 1 ∧ ∀ j a, x (some ⟨j, a⟩) = b j a := by
  refine ⟨fun h ↦ ⟨h.apply_none, fun j a ↦ ?_⟩, fun h ↦ ⟨h.1, fun j a ↦ ?_⟩⟩
  · rw [h.apply_some, h.apply_none, one_mul]
  · rw [h.1, h.2, one_mul]

variable [∀ j, Fintype (A j)]

/-- When every decision point is at the start of the process, the sequence-form polytope is the
product of the probability simplices of the decision points, next to the value `1` at the empty
sequence. -/
theorem mem_sequenceFormPolytope_const_none_iff :
    x ∈ sequenceFormPolytope (fun _ ↦ none) ↔
      x none = 1 ∧ ∀ j, (fun a ↦ x (some ⟨j, a⟩)) ∈ simplex (A j) := by
  simp only [mem_sequenceFormPolytope, mem_simplex_iff, Option.forall, Sigma.forall, forall_and]
  constructor
  · rintro ⟨h1, ⟨-, h0⟩, hsum⟩
    exact ⟨h1, h0, fun j ↦ (hsum j).trans h1⟩
  · rintro ⟨h1, h0, hsum⟩
    exact ⟨h1, ⟨h1 ▸ zero_le_one, h0⟩, fun j ↦ (hsum j).trans h1.symm⟩

/-- When every decision point is at the start of the process, the best value of a linear utility
is its value at the empty sequence plus the sum of the best utilities at the decision points. -/
theorem isGreatest_linear_sequenceFormPolytope_const_none [Fintype J] [∀ j, Nonempty (A j)]
    (ℓ : Option (Σ j, A j) → ℝ) :
    IsGreatest ((fun x ↦ ∑ s, ℓ s * x s) '' sequenceFormPolytope fun _ ↦ none)
      (ℓ none + ∑ j, ⨆ a, ℓ (some ⟨j, a⟩)) := by
  classical
  have hW : IsBestResponseValue (fun _ ↦ none) ℓ fun s ↦ ℓ (some s) :=
    isBestResponseValue_iff.2 (by simp)
  simpa using isGreatest_linear_bestResponse (ρ := fun _ ↦ 0) (by simp) hW

/-- A process with a single decision point is a one-shot decision: its best value is the utility of
the empty sequence plus the largest utility of an action. -/
example {α : Type*} [Fintype α] [Nonempty α] (ℓ : Option (Σ _ : Unit, α) → ℝ) :
    IsGreatest ((fun x ↦ ∑ s, ℓ s * x s) '' sequenceFormPolytope fun _ ↦ none)
      (ℓ none + ⨆ a, ℓ (some ⟨(), a⟩)) := by
  simpa using isGreatest_linear_sequenceFormPolytope_const_none ℓ

/-- With utility `-1` at every sequence and one decision point, the best value is `-2`: the empty
sequence counts too. -/
example {α : Type*} [Fintype α] [Nonempty α] :
    IsGreatest ((fun x ↦ ∑ s : Option (Σ _ : Unit, α), -1 * x s) ''
      sequenceFormPolytope fun _ ↦ none) (-2) := by
  convert isGreatest_linear_sequenceFormPolytope_const_none
    (fun _ : Option (Σ _ : Unit, α) ↦ (-1 : ℝ)) using 1
  norm_num

/-- The weights `(2, -1)` at a single decision point have the sequence form `(1; 2, -1)`, which is
not in the polytope: the realization theorem needs weights in the simplex. -/
example : ∃ x, IsSequenceForm (A := fun _ : Unit ↦ Fin 2) (fun _ ↦ none) (fun _ ↦ ![2, -1]) x ∧
    x ∉ sequenceFormPolytope (A := fun _ : Unit ↦ Fin 2) fun _ ↦ none := by
  refine ⟨fun s ↦ s.elim 1 fun s ↦ ![2, -1] s.2, isSequenceForm_const_none_iff.2 (by simp),
    fun h ↦ ?_⟩
  have := (mem_sequenceFormPolytope.1 h).2.1 (some ⟨(), 1⟩)
  norm_num at this

/-- The sequence-form polytope of a process without decision points has a single point, with value
`1` at the empty sequence. -/
example [IsEmpty J] (parent : J → Option (Σ j, A j)) :
    sequenceFormPolytope parent = {fun _ ↦ 1} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨by simp, fun x hx ↦ funext ?_⟩
  simpa [Option.forall] using (mem_sequenceFormPolytope.1 hx).1

end ConstNone

/-! ### An observation after an action -/

section Observation

variable {O : Type*} {A : Option O → Type*} {a₀ : A none} {x : Option (Σ j, A j) → ℝ}

/-- The parent map of the decision process with a first decision `none` whose action `a₀` leads to
an observation `o : O`, followed by the decision `some o`. -/
def observationParent (a₀ : A none) : Option O → Option (Σ j, A j)
  | none => none
  | some _ => some ⟨none, a₀⟩

@[simp]
theorem observationParent_none (a₀ : A none) : observationParent a₀ none = none := (rfl)

@[simp]
theorem observationParent_some (a₀ : A none) (o : O) :
    observationParent a₀ (some o) = some ⟨none, a₀⟩ := (rfl)

/-- The process with an observation is a forest, ranked by `0` at the first decision and `1` at the
decisions after the observation. -/
theorem _root_.Option.elim_lt_elim_of_observationParent_eq (j j' : Option O) (a : A j')
    (h : observationParent a₀ j = some ⟨j', a⟩) :
    j'.elim 0 (fun _ ↦ 1) < j.elim 0 fun _ ↦ 1 := by
  cases j with
  | none => simp at h
  | some o =>
    obtain rfl : none = j' := congrArg Sigma.fst (Option.some.inj h)
    simp

/-- The sequence form in the process with an observation: after the observation `o`, the action `a`
has the weight of the action `a₀` leading to the observation times its own weight. -/
@[simp]
theorem isSequenceForm_observationParent_iff {b : ∀ j, A j → ℝ} :
    IsSequenceForm (observationParent a₀) b x ↔
      x none = 1 ∧ (∀ a, x (some ⟨none, a⟩) = b none a) ∧
        ∀ o a, x (some ⟨some o, a⟩) = b none a₀ * b (some o) a := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_⟩⟩
  · have h2 (a) : x (some ⟨none, a⟩) = b none a := by simp [h.apply_some, h.apply_none]
    exact ⟨h.apply_none, h2, fun o a ↦ by simp [h.apply_some (some o), h2]⟩
  · rintro (_ | o) a <;> simp [h1, h2, h3]

variable [∀ j, Fintype (A j)]

/-- The sequence-form polytope of the process with an observation: a mixed strategy for the first
decision and, for *each* observation, nonnegative values at the later actions adding up to the
probability of the action `a₀` leading to the observation. -/
theorem mem_sequenceFormPolytope_observationParent_iff :
    x ∈ sequenceFormPolytope (observationParent a₀) ↔
      x none = 1 ∧ (fun a ↦ x (some ⟨none, a⟩)) ∈ simplex (A none) ∧
        ∀ o, (∀ a, 0 ≤ x (some ⟨some o, a⟩)) ∧
          ∑ a, x (some ⟨some o, a⟩) = x (some ⟨none, a₀⟩) := by
  simp only [mem_sequenceFormPolytope, mem_simplex_iff, Option.forall, Sigma.forall, forall_and,
    observationParent_none, observationParent_some]
  constructor
  · rintro ⟨h1, ⟨-, h0, h0'⟩, hsum, hsum'⟩
    exact ⟨h1, ⟨h0, hsum.trans h1⟩, h0', hsum'⟩
  · rintro ⟨h1, ⟨h0, hsum⟩, h0', hsum'⟩
    exact ⟨h1, ⟨h1 ▸ zero_le_one, h0, h0'⟩, hsum.trans h1.symm, hsum'⟩

/-- The best value of a linear utility in the process with an observation. The action `a₀` leading
to the observation is worth its own utility plus the sum, over the observations, of the best
utilities after each of them. -/
theorem isGreatest_linear_sequenceFormPolytope_observationParent [Fintype O]
    [DecidableEq (A none)] [∀ o, Nonempty (A (some o))] (ℓ : Option (Σ j, A j) → ℝ) :
    IsGreatest ((fun x ↦ ∑ s, ℓ s * x s) '' sequenceFormPolytope (observationParent a₀))
      (ℓ none + ⨆ a, (ℓ (some ⟨none, a⟩) +
        if a = a₀ then ∑ o, ⨆ a', ℓ (some ⟨some o, a'⟩) else 0)) := by
  classical
  have : ∀ j, Nonempty (A j) := Option.forall.2 ⟨⟨a₀⟩, inferInstance⟩
  let W : (Σ j, A j) → ℝ
    | ⟨none, a⟩ => ℓ (some ⟨none, a⟩) + if a = a₀ then ∑ o, ⨆ a', ℓ (some ⟨some o, a'⟩) else 0
    | ⟨some o, a⟩ => ℓ (some ⟨some o, a⟩)
  have hW : IsBestResponseValue (observationParent a₀) ℓ W := by
    refine isBestResponseValue_iff.2 ?_
    rintro ⟨_ | o, a⟩
    · by_cases ha : a = a₀
      · simp [W, sum_filter, ha]
      · simp [W, sum_filter, ha, Ne.symm ha]
    · simp [W, sum_filter]
  simpa [W, sum_filter] using
    isGreatest_linear_bestResponse Option.elim_lt_elim_of_observationParent_eq hW

/-- Playing `a₀` with probability `1/2` and then `(1/4, 3/4)` has the sequence form
`(1; 1/2, 1/2; 1/8, 3/8)`. The values after the observation add up to `1/2`, the probability of
`a₀`, and not to `1`. -/
example : IsSequenceForm (A := fun _ : Option Unit ↦ Fin 2) (observationParent 0)
    (fun j ↦ j.elim ![1 / 2, 1 / 2] fun _ ↦ ![1 / 4, 3 / 4])
    (fun s ↦ s.elim 1 fun s ↦ s.1.elim (![1 / 2, 1 / 2] s.2) fun _ ↦ ![1 / 8, 3 / 8] s.2) := by
  simp only [isSequenceForm_observationParent_iff, Fin.forall_fin_two]
  norm_num

/-- If the action `a₀` has weight `0`, the weights at the decisions after the observation can be
replaced by any others without changing the sequence form. -/
example {b : ∀ j, A j → ℝ} (hb : b none a₀ = 0) (hx : IsSequenceForm (observationParent a₀) b x)
    (b' : ∀ o, A (some o) → ℝ) :
    IsSequenceForm (observationParent a₀) (fun | none => b none | some o => b' o) x := by
  rw [isSequenceForm_observationParent_iff] at hx ⊢
  simpa [hb] using hx

/-- Two distinct behavioral strategies with the same sequence form: both never play `0`, the action
leading to the observation, and they answer the observation differently. -/
example : ∃ b b' : Option Unit → Fin 2 → ℝ, b ≠ b' ∧ (∀ j, b j ∈ simplex (Fin 2)) ∧
    (∀ j, b' j ∈ simplex (Fin 2)) ∧ ∃ x,
      IsSequenceForm (A := fun _ : Option Unit ↦ Fin 2) (observationParent 0) b x ∧
        IsSequenceForm (A := fun _ : Option Unit ↦ Fin 2) (observationParent 0) b' x := by
  refine ⟨fun j ↦ j.elim ![0, 1] fun _ ↦ ![1, 0], fun _ ↦ ![0, 1], fun h ↦ ?_, ?_, ?_,
    fun s ↦ s.elim 1 fun s ↦ s.1.elim (![0, 1] s.2) fun _ ↦ 0, ?_, ?_⟩
  · simpa using congrFun (congrFun h (some ())) 0
  all_goals simp [mem_simplex_iff, Option.forall, Fin.forall_fin_two]

/-- The utility of a guessing problem: the player may play `true` to observe a fair coin, and then
wins `1` for naming its outcome; each outcome has probability `1/2`. -/
private noncomputable def guessUtility : Option (Σ _ : Option Bool, Bool) → ℝ
  | some ⟨some o, a⟩ => if a = o then 1 / 2 else 0
  | _ => 0

/-- In the guessing problem the best value is `1`: the player observes the coin and names its
outcome. -/
example : IsGreatest ((fun x ↦ ∑ s, guessUtility s * x s) ''
    sequenceFormPolytope (A := fun _ : Option Bool ↦ Bool) (observationParent true)) 1 := by
  have hmax (o : Bool) : ⨆ a, guessUtility (some ⟨some o, a⟩) = 1 / 2 := by
    refine le_antisymm (ciSup_le fun a ↦ ?_) ?_
    · cases o <;> cases a <;> norm_num [guessUtility]
    · simpa [guessUtility] using
        Finite.le_ciSup (fun a ↦ guessUtility (some ⟨some o, a⟩)) o
  have h := isGreatest_linear_sequenceFormPolytope_observationParent
    (A := fun _ : Option Bool ↦ Bool) (a₀ := true) guessUtility
  have hval : ⨆ a, (guessUtility (some ⟨none, a⟩) +
      if a = true then ∑ o, ⨆ a', guessUtility (some ⟨some o, a'⟩) else 0) = 1 := by
    simp_rw [hmax]
    refine le_antisymm (ciSup_le fun a ↦ ?_) ?_
    · cases a <;> norm_num [guessUtility]
    · refine le_trans ?_ (Finite.le_ciSup _ true)
      norm_num [guessUtility]
  rw [hval] at h
  simpa [guessUtility] using h

/-- In the guessing problem, a behavioral strategy that ignores the observation, naming the same
outcome with the same probability after both observations, wins with probability at most `1/2`. -/
example {b : Option Bool → Bool → ℝ} (hb : ∀ j, b j ∈ simplex Bool)
    (hobs : b (some true) = b (some false)) {x : Option (Σ _ : Option Bool, Bool) → ℝ}
    (hx : IsSequenceForm (observationParent true) b x) :
    ∑ s, guessUtility s * x s ≤ 1 / 2 := by
  obtain ⟨-, -, hx⟩ := isSequenceForm_observationParent_iff.1 hx
  obtain ⟨h0, h1⟩ := mem_simplex_iff.1 (hb none)
  obtain ⟨-, h1'⟩ := mem_simplex_iff.1 (hb (some false))
  rw [Fintype.sum_bool] at h1 h1'
  have hle : b none true ≤ 1 := by linarith [h0 false]
  calc ∑ s, guessUtility s * x s
      = 1 / 2 * (b none true * (b (some false) true + b (some false) false)) := by
        simp [Fintype.sum_option, Fintype.sum_sigma, guessUtility, hx, hobs]
        ring
    _ ≤ 1 / 2 := by rw [h1']; linarith

end Observation

end TauCeti
