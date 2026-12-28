/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Process.Cylinder
import Mathlib.Probability.ConditionalExpectation

/-!
# The filtration of past draws

For a process `X : ℕ → Ω → ι` with measurable values, `drawFiltration X hX n` is the σ-algebra
`σ(X 0, …, X (n - 1))` of the values strictly before time `n`. It is the natural filtration of
`X` delayed by one step: the value `X i` becomes measurable at time `i + 1`
(`measurable_drawFiltration`), and `drawFiltration X hX` is the least filtration with this
property (`drawFiltration_le_iff`). A process computed recursively from its own past and a fresh
input at each time is adapted, with the same delay, to the filtration of the inputs
(`measurable_drawFiltration_of_forall_eq`). At time `n` the filtration is the preimage of the
product σ-algebra under the prefix map `ω ↦ (X 0 ω, …, X (n - 1) ω)` (`drawFiltration_eq_comap`),
and the prefix events `{ω | ∀ i : Fin n, X i ω = w i}` are measurable at time `n`
(`measurableSet_drawFiltration_prefix`).

For independent draws, every draw at a time `m ≥ n` is independent of `drawFiltration X hX n`
(`ProbabilityTheory.iIndepFun.indep_comap_drawFiltration`), so its conditional expectation given
the draws before `n` is its mean (`ProbabilityTheory.iIndepFun.condExp_drawFiltration_ae_eq`).
Centred independent draws are therefore martingale differences for the filtration of past draws,
as in stochastic approximation with independent noise. These two results adapt Mathlib's
`ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt` and
`ProbabilityTheory.iIndepFun.condExp_natural_ae_eq_of_lt` from `MeasureTheory.Filtration.natural`
to the filtration of past draws, with the same proofs.

## Main definitions

* `TauCeti.Probability.drawFiltration X hX`: the filtration of the values strictly before `n`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace ι] [mΩ : MeasurableSpace Ω]

/-- The filtration of the draws strictly before time `n`: `σ(X 0, …, X (n - 1))`, trivial at
`n = 0`. -/
def drawFiltration (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) : Filtration ℕ mΩ where
  seq n := ⨆ i < n, MeasurableSpace.comap (X i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => (hX i).comap_le

/-- The σ-algebra of `drawFiltration X hX` at time `n` is `⨆ i < n, σ(X i)`. -/
theorem drawFiltration_apply (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    drawFiltration X hX n = ⨆ i < n, MeasurableSpace.comap (X i) inferInstance :=
  (rfl)

/-- At time `0` no draw has been seen: the filtration is trivial. -/
@[simp]
theorem drawFiltration_zero (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) :
    drawFiltration X hX 0 = ⊥ := by
  simp [drawFiltration_apply]

/-- The σ-algebra of the first `n` draws is the preimage of the product σ-algebra under the
prefix map `ω ↦ (X 0 ω, …, X (n - 1) ω)`. -/
theorem drawFiltration_eq_comap (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    drawFiltration X hX n =
      MeasurableSpace.comap (fun ω (i : Fin n) => X i ω) MeasurableSpace.pi := by
  rw [drawFiltration_apply, MeasurableSpace.comap_process_pi fun i : Fin n => X i]
  exact le_antisymm (iSup₂_le fun i hi => le_iSup_of_le ⟨i, hi⟩ le_rfl)
    (iSup_le fun i => le_iSup₂_of_le i.val i.isLt le_rfl)

/-- The draw `X i` is measurable for the σ-algebra of the draws before any time `n > i`. -/
theorem measurable_drawFiltration {X : ℕ → Ω → ι} (hX : ∀ i, Measurable (X i)) {i n : ℕ}
    (hin : i < n) : Measurable[drawFiltration X hX n] (X i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hin le_rfl)

/-- A process `X` driven by inputs `U`, where `X n` is a measurable function of the earlier values
`X 0, …, X (n - 1)` and of the input `U n`, is adapted to the filtration of the inputs with one
step of delay: `X n` is measurable for `σ(U 0, …, U n)`. -/
theorem measurable_drawFiltration_of_forall_eq {α : Type*} [MeasurableSpace α] {U : ℕ → Ω → ι}
    (hU : ∀ i, Measurable (U i)) {X : ℕ → Ω → α} {g : (n : ℕ) → (Fin n → α) → ι → α}
    (hg : ∀ n, Measurable fun q : (Fin n → α) × ι => g n q.1 q.2)
    (hX : ∀ n ω, X n ω = g n (fun i : Fin n => X i ω) (U n ω)) (n : ℕ) :
    Measurable[drawFiltration U hU (n + 1)] (X n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hP : Measurable[drawFiltration U hU (n + 1)] fun ω (j : Fin n) => X j ω :=
      @Measurable.of_eval _ _ _ (drawFiltration U hU (n + 1)) _ _ fun j =>
        (ih j j.isLt).mono ((drawFiltration U hU).mono (by omega)) le_rfl
    rw [show X n = fun ω => g n (fun j : Fin n => X j ω) (U n ω) from funext (hX n)]
    exact (hg n).comp (hP.prodMk (measurable_drawFiltration hU n.lt_succ_self))

/-- The filtration of past draws is the least filtration in which each draw at time `i`
is measurable at time `i + 1`. -/
theorem drawFiltration_le_iff {X : ℕ → Ω → ι} (hX : ∀ i, Measurable (X i))
    {𝓖 : Filtration ℕ mΩ} :
    drawFiltration X hX ≤ 𝓖 ↔ ∀ i, Measurable[𝓖 (i + 1)] (X i) := by
  constructor
  · exact fun h i => (measurable_drawFiltration hX (Nat.lt_succ_self i)).mono (h _) le_rfl
  · intro h n
    rw [drawFiltration_apply]
    exact iSup₂_le fun i hi => (h i).comap_le.trans (𝓖.mono (Nat.succ_le_of_lt hi))

/-- The event that the first `n` draws form the word `w` is measurable at time `n`
in the filtration of past draws. -/
theorem measurableSet_drawFiltration_prefix [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX : ∀ i, Measurable (X i)) {n : ℕ} (w : Fin n → ι) :
    MeasurableSet[drawFiltration X hX n] {ω | ∀ i : Fin n, X i ω = w i} :=
  measurableSet_setOf_forall_fin_eq (fun i => measurable_drawFiltration hX i.isLt) w

/-- For independent draws, every draw `X m` at a time `m ≥ n` is independent of the σ-algebra
`σ(X 0, …, X (n - 1))` of the draws before `n`. This adapts Mathlib's
`ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt` to the filtration of past draws. -/
theorem _root_.ProbabilityTheory.iIndepFun.indep_comap_drawFiltration {μ : Measure Ω}
    {X : ℕ → Ω → ι} (hX : ∀ i, Measurable (X i)) (h : iIndepFun X μ) {n m : ℕ} (hnm : n ≤ m) :
    Indep (MeasurableSpace.comap (X m) inferInstance) (drawFiltration X hX n) μ := by
  have hind := indep_iSup_of_disjoint (fun k => (hX k).comap_le) h
    (S := {m}) (T := {k | k < n}) (by simpa using hnm)
  rw [drawFiltration_apply]
  simpa only [iSup_singleton, Set.mem_ofPred_eq] using hind

/-- For independent draws in a Banach space, the conditional expectation of a draw `X m` at a time
`m ≥ n` given the draws before `n` is its mean. Both sides vanish when the draw is not integrable.
This adapts Mathlib's `ProbabilityTheory.iIndepFun.condExp_natural_ae_eq_of_lt` to the filtration
of past draws. -/
theorem _root_.ProbabilityTheory.iIndepFun.condExp_drawFiltration_ae_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i))
    (h : iIndepFun X μ) {n m : ℕ} (hnm : n ≤ m) :
    μ[X m | drawFiltration X hX n] =ᵐ[μ] fun _ => μ[X m] := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  exact condExp_indep_eq (hX m).comap_le ((drawFiltration X hX).le n)
    (comap_measurable (X m)).stronglyMeasurable (h.indep_comap_drawFiltration hX hnm)

end TauCeti.Probability
