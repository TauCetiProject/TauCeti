/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Process.Stopping
public import TauCeti.Topology.Order.HasNoJumps
import TauCeti.Order.WithBot
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# The process stopped at a random time and killed where the time is `⊥`

For a random time `τ : Ω → WithTop ι` and a process `X`, `MeasureTheory.stopIndicator τ X` is the
process `1_{τ > ⊥} X^τ`: the process `X` stopped at `τ`, and set to `0` on the paths where `τ = ⊥`.
It is the process through which Mathlib defines local properties:
`ProbabilityTheory.Locally p 𝓕 X P` asks for a localizing sequence `τ n` with
`p (stopIndicator (τ n) X)` for every `n` (`ProbabilityTheory.locally_iff_stopIndicator`), and a
property is stable when it is preserved by every `stopIndicator τ` with `τ` a stopping time
(`ProbabilityTheory.isStable_iff_stopIndicator`).
Killing the process where `τ = ⊥` lets an unbounded value at the initial time be localized away.

A stable property of `stopIndicator σ X` passes to `stopIndicator τ X` for every stopping time
`τ ≤ σ` (`ProbabilityTheory.IsStable.stopIndicator_of_le`).

A property of paths which holds for the zero path and is preserved when a path is stopped at a
deterministic positive time passes from each path of `X` to the same path of `stopIndicator τ X`
(`MeasureTheory.prop_stopIndicator_of_prop`). So the processes whose every path has the property
form a stable class (`ProbabilityTheory.isStable_forall_path`), and so do the processes whose almost
every path has it (`ProbabilityTheory.isStable_ae_path`). Monotonicity and right continuity are
preserved in this way on each path (`Monotone.stopIndicator`, `IsRightContinuous.stopIndicator`), as
is the absence of jumps (`TauCeti.HasNoJumps.stopIndicator`, and `TauCeti.HasNoJumps.stoppedProcess`
for the stopped process itself).

If a pointwise map vanishing at `0` sends the processes with a property `p` to processes with a
property `q`, it sends the processes which have `p` locally to processes which have `q` locally
(`ProbabilityTheory.Locally.map`).
Likewise, if a pointwise operation vanishing at `(0, 0)`, such as the sum or the difference, sends
the pairs of processes with properties `p` and `q` to processes with a property `r`, and `p` and `q`
are stable, it sends the pairs of processes which have `p` and `q` locally to processes which have
`r` locally (`ProbabilityTheory.Locally.map₂`).

This file gives the explicit value of `stopIndicator τ X`, its dependence only on `τ ω` and on the
path up to the current time, its values up to `τ`, where `τ = ⊥` and at the initial time, the
constancy of its paths from `τ` on, its agreement with `X^τ` when `τ` is everywhere positive
(`MeasureTheory.stopIndicator_eq_stoppedProcess`), the three possible forms of its paths
(`MeasureTheory.stopIndicator_path_cases`), the suprema along its paths
(`MeasureTheory.iSup_stopIndicator_eq`), their variation on initial segments
(`MeasureTheory.eVariationOn_stopIndicator`) and its bound by that of the paths of `X`
(`MeasureTheory.eVariationOn_stopIndicator_le`), the bound of their total variation by the
variations of the paths of `X` up to the times `t ≤ τ`
(`MeasureTheory.eVariationOn_stopIndicator_univ_le_biSup`), stopping twice
(`MeasureTheory.stopIndicator_stopIndicator`,
`MeasureTheory.stoppedProcess_stopIndicator_apply`), its commutation with stopping at another random
time (`MeasureTheory.stopIndicator_stoppedProcess`), with indicators of
events, with pointwise maps and operations vanishing at `0` (sums, differences, negation and
scalar multiples among them), its almost-sure nonnegativity when `X` is nonnegative
(`MeasureTheory.ae_nonneg_stopIndicator`), its compatibility with indistinguishability
(`ProbabilityTheory.Indistinguishable.stopIndicator`), the bound of its extended norm by the
supremum of the extended norm of the path before `τ`, and the bound of its norm when the norm of `X`
is bounded strictly before `τ`
(`MeasureTheory.norm_stopIndicator_le_add_norm_stoppedValue_min`).

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, Chapter VI.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter 7.

## Provenance

The definition of `stopIndicator` and the statement of `stopIndicator_stopIndicator` follow
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: files
`BrownianMotion/Auxiliary/StoppedProcess.lean` by Rémy Degenne and Etienne Marion, and
`BrownianMotion/Auxiliary/StoppedValue.lean` by Etienne Marion. No code was copied for these; the
proofs are written from the mathematics.

The statement of `stopIndicator_path_cases` follows `BrownianMotion/FiniteVariation/Process.lean` by
Rémy Degenne, the statement of `IsStable.stopIndicator_of_le` follows
`BrownianMotion/StochasticIntegral/LocalizingSequence.lean` by Rémy Degenne and Kexing Ying, and
the statements of `Locally.map` and `Locally.map₂` follow
`BrownianMotion/SquareIntegrable/DoobMeyerLocalUnique.lean` by Rémy Degenne, at the same commit of
brownian-motion.

`eVariationOn_stopIndicator_le` is adapted from `BrownianMotion/FiniteVariation/Process.lean` by
Rémy Degenne, at the same commit, Apache 2.0, Copyright (c) 2026 Rémy Degenne.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι]

section Zero

variable [Zero E] {τ σ : Ω → WithTop ι} {X : ι → Ω → E} {t : ι} {ω : Ω}

/-- The process `1_{τ > ⊥} X^τ`: the process `X` stopped at the random time `τ`, and set to `0` on
the paths where `τ = ⊥`. This is the stopped process used in the definition of local properties
(`ProbabilityTheory.Locally`). -/
noncomputable def stopIndicator (τ : Ω → WithTop ι) (X : ι → Ω → E) : ι → Ω → E :=
  stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ

/-- The definition of `stopIndicator` as a stopped process. -/
theorem stopIndicator_def (τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator τ X = stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ := (rfl)

/-- `stopIndicator τ X` is the stopped process `X^τ` restricted to the event `{⊥ < τ}`. -/
theorem stopIndicator_eq_indicator (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) :
    stopIndicator τ X t = {ω | ⊥ < τ ω}.indicator (stoppedProcess X τ t) :=
  stoppedProcess_indicator_comm t

/-- `stopIndicator τ X`, as a process, is the stopped process `X^τ` restricted at every time to the
event `{⊥ < τ}`. -/
theorem stopIndicator_eq_indicator' (τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator τ X = fun t ↦ {ω | ⊥ < τ ω}.indicator (stoppedProcess X τ t) :=
  stoppedProcess_indicator_comm'

/-- The value of `stopIndicator τ X` at `(t, ω)`: the value of `X` at `min t (τ ω)` if
`⊥ < τ ω`, and `0` otherwise. -/
theorem stopIndicator_apply (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    stopIndicator τ X t ω = if ⊥ < τ ω then X (min (t : WithTop ι) (τ ω)).untopA ω else 0 := by
  rw [stopIndicator_eq_indicator]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, stoppedProcess]

/-- The value at `(t, ω)` of the process `stopIndicator τ X` stopped at `σ`: the value of `X` at the
smallest of `t`, `σ ω` and `τ ω` if `⊥ < τ ω`, and `0` otherwise. -/
theorem stoppedProcess_stopIndicator_apply (σ τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    stoppedProcess (stopIndicator τ X) σ t ω =
      if ⊥ < τ ω then X (min (min (t : WithTop ι) (σ ω)) (τ ω)).untopA ω else 0 := by
  have h : min (t : WithTop ι) (σ ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  rw [stoppedProcess, stopIndicator_apply, WithTop.untopA_eq_untop h, WithTop.coe_untop]

/-- `stopIndicator τ` commutes with stopping at another random time `σ`. -/
theorem stopIndicator_stoppedProcess (τ σ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator τ (stoppedProcess X σ) = stoppedProcess (stopIndicator τ X) σ := by
  rw [stopIndicator_eq_indicator', stopIndicator_eq_indicator', stoppedProcess_indicator_comm',
    stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess, inf_comm]

/-- The value of `stopIndicator τ X` at `(t, ω)` depends only on `τ ω` and on the path `X · ω`
up to time `t`. -/
theorem stopIndicator_apply_congr {Y : ι → Ω → E} {ω' : Ω} (hτ : τ ω = σ ω')
    (hX : ∀ s ≤ t, X s ω = Y s ω') :
    stopIndicator τ X t ω = stopIndicator σ Y t ω' := by
  rw [stopIndicator_apply, stopIndicator_apply, hτ]
  split_ifs with h
  · cases hσ : σ ω' with
    | top => simp [hX t le_rfl]
    | coe u =>
      rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      exact hX _ (min_le_left t u)
  · rfl

/-- Up to and including a time `τ` which is not `⊥`, the process `stopIndicator τ X` is `X`. -/
theorem stopIndicator_apply_of_le (hτ : ⊥ < τ ω) (h : t ≤ τ ω) :
    stopIndicator τ X t ω = X t ω := by
  simp [stopIndicator_apply, hτ, min_eq_left h]

/-- Strictly before `τ`, the process `stopIndicator τ X` is `X`. -/
theorem stopIndicator_apply_of_lt (h : (t : WithTop ι) < τ ω) :
    stopIndicator τ X t ω = X t ω :=
  stopIndicator_apply_of_le (bot_le.trans_lt h) h.le

/-- From the time `τ` on, the paths of `stopIndicator τ X` are constant. -/
theorem stopIndicator_apply_eq_of_le {s : ι} (hs : τ ω ≤ s) (hst : s ≤ t) :
    stopIndicator τ X t ω = stopIndicator τ X s ω := by
  simp only [stopIndicator_apply, min_eq_right hs,
    min_eq_right (hs.trans (WithTop.coe_le_coe.2 hst))]

/-- On the paths where `τ = ⊥`, the process `stopIndicator τ X` vanishes. -/
theorem stopIndicator_apply_of_eq_bot (h : τ ω = ⊥) : stopIndicator τ X t ω = 0 := by
  simp [stopIndicator_apply, h]

/-- The value at time `t` of `stopIndicator τ X` stopped at `σ` is `0` or a value of the path of `X`
at a time which is at most `t`, at most `σ` and at most `τ`. -/
theorem stoppedProcess_stopIndicator_apply_eq_zero_or_exists (τ σ : Ω → WithTop ι)
    (X : ι → Ω → E) (t : ι) (ω : Ω) :
    stoppedProcess (stopIndicator τ X) σ t ω = 0 ∨
      ∃ s ≤ t, (s : WithTop ι) ≤ σ ω ∧ (s : WithTop ι) ≤ τ ω ∧
        stoppedProcess (stopIndicator τ X) σ t ω = X s ω := by
  rw [stopIndicator_eq_indicator', stoppedProcess_indicator_comm, stoppedProcess_stoppedProcess,
    indicator_apply]
  split_ifs with h
  · have hle := (WithTop.coe_untopA_min t ((σ ⊓ τ) ω)).trans_le (min_le_right _ _)
    exact .inr ⟨_, WithTop.untopA_le (min_le_left _ _), hle.trans inf_le_left,
      hle.trans inf_le_right, rfl⟩
  · exact .inl rfl

/-- The value of `stopIndicator τ X` at time `t` is `0` or a value of the path of `X` at a time
which is at most `t` and at most `τ`. -/
theorem stopIndicator_apply_eq_zero_or_exists (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    stopIndicator τ X t ω = 0 ∨
      ∃ s ≤ t, (s : WithTop ι) ≤ τ ω ∧ stopIndicator τ X t ω = X s ω := by
  simpa using stoppedProcess_stopIndicator_apply_eq_zero_or_exists τ (fun _ ↦ ⊤) X t ω

/-- A path of `stopIndicator τ X` is the zero path (where `τ = ⊥`), the path of `X` (where
`τ = ⊤`), or the path of `X` stopped at the time `τ ω`. -/
theorem stopIndicator_path_cases (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω) :
    (τ ω = ⊥ ∧ (stopIndicator τ X · ω) = 0) ∨ (τ ω = ⊤ ∧ (stopIndicator τ X · ω) = (X · ω)) ∨
      ∃ s : ι, τ ω = s ∧ (stopIndicator τ X · ω) = fun t ↦ X (min t s) ω := by
  by_cases h : ⊥ < τ ω
  · right
    cases hτ : τ ω with
    | top =>
      exact .inl ⟨rfl, funext fun t ↦ stopIndicator_apply_of_lt (hτ ▸ WithTop.coe_lt_top t)⟩
    | coe s =>
      refine .inr ⟨s, rfl, funext fun t ↦ ?_⟩
      rw [stopIndicator_apply, ite_eq_left h, hτ, ← WithTop.coe_min,
        WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  · have h := not_bot_lt_iff.1 h
    exact .inl ⟨h, funext fun t ↦ stopIndicator_apply_of_eq_bot h⟩

/-- For a path starting at zero, the supremum of a function `g` along the path of
`stopIndicator τ X` is its supremum along the path of `X` up to the time `τ`. -/
theorem iSup_stopIndicator_eq {α : Type*} [CompleteLattice α] (g : E → α)
    (τ : Ω → WithTop ι) (h0 : X ⊥ ω = 0) :
    ⨆ t, g (stopIndicator τ X t ω) = ⨆ t : ι, ⨆ _ : (t : WithTop ι) ≤ τ ω, g (X t ω) := by
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup₂_le fun t ht ↦ le_iSup_of_le t ?_)
  · rcases stopIndicator_path_cases τ X ω with ⟨-, h⟩ | ⟨hτ, h⟩ | ⟨s, hτ, h⟩ <;>
      rw [show stopIndicator τ X t ω = _ from congrFun h t]
    · exact (congrArg g h0.symm).trans_le (le_iSup₂_of_le ⊥ bot_le le_rfl)
    · exact le_iSup₂_of_le t (hτ ▸ le_top) le_rfl
    · exact le_iSup₂_of_le (min t s) (hτ ▸ WithTop.coe_le_coe.2 (min_le_right _ _)) le_rfl
  · rcases eq_bot_or_bot_lt (τ ω) with h | h
    · have : t = ⊥ := le_bot_iff.1 (WithTop.coe_le_coe.1 (ht.trans h.le))
      rw [this, stopIndicator_apply_of_eq_bot h, h0]
    · rw [stopIndicator_apply_of_le h ht]

/-- If a property of paths holds for the zero path and is preserved by stopping a path at a
deterministic positive time, then it passes from the path `X · ω` to the path
`stopIndicator τ X · ω`. Stopping at `⊥` need not preserve the property, since `stopIndicator`
replaces the paths stopped at `⊥` by the zero path. -/
theorem prop_stopIndicator_of_prop {p : (ι → E) → Prop} (h0 : p 0)
    (hstop : ∀ (f : ι → E) (u : ι), ⊥ < u → p f → p fun t ↦ f (min t u))
    (hX : p (X · ω)) : p (stopIndicator τ X · ω) := by
  rcases stopIndicator_path_cases τ X ω with ⟨-, h⟩ | ⟨-, h⟩ | ⟨s, hs, h⟩
  · rwa [h]
  · rwa [h]
  · rcases eq_bot_or_bot_lt s with rfl | hs₀
    · convert h0 using 1
      exact funext fun _ ↦ stopIndicator_apply_of_eq_bot hs
    · rw [h]
      exact hstop _ s hs₀ hX

/-- If the path of `X` has equal values at the ends of a gap `a ⋖ b`, then so does the path of
`stopIndicator τ X`. -/
theorem stopIndicator_eq_of_covBy {a b : ι} (hab : a ⋖ b) (h : X a ω = X b ω)
    (τ : Ω → WithTop ι) : stopIndicator τ X a ω = stopIndicator τ X b ω := by
  refine prop_stopIndicator_of_prop (p := fun f ↦ f a = f b) rfl (fun f s _ hf ↦ ?_) h
  rcases lt_or_ge a s with has | hsa
  · simp only [min_eq_left has.le, min_eq_left (hab.ge_of_gt has), hf]
  · simp only [min_eq_right hsa, min_eq_right (hsa.trans hab.le)]

/-- When `τ` is everywhere strictly positive, `stopIndicator τ X` is the stopped process `X^τ`. -/
theorem stopIndicator_eq_stoppedProcess (hτ : ∀ ω, ⊥ < τ ω) :
    stopIndicator τ X = stoppedProcess X τ := by
  ext t ω
  rw [stopIndicator_eq_indicator]
  exact Set.indicator_of_mem (hτ ω) _

/-- At the initial time, `stopIndicator τ X` is `X ⊥` restricted to the event `{⊥ < τ}`. -/
@[simp]
theorem stopIndicator_bot (τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator τ X ⊥ = {ω | ⊥ < τ ω}.indicator (X ⊥) := by
  rw [stopIndicator_eq_indicator, stoppedProcess_bot]

/-- Stopping at the infinite time changes nothing. -/
@[simp]
theorem stopIndicator_const_top (X : ι → Ω → E) : stopIndicator (fun _ ↦ ⊤) X = X := by
  ext t ω
  exact stopIndicator_apply_of_lt (WithTop.coe_lt_top t)

/-- Stopping at the initial time `⊥` kills the process. -/
@[simp]
theorem stopIndicator_const_bot (X : ι → Ω → E) : stopIndicator (fun _ ↦ ⊥) X = 0 := by
  ext t ω
  exact stopIndicator_apply_of_eq_bot rfl

/-- Let `T > ⊥` be a deterministic time, possibly infinite, such that cutting the times off at `T`
is cutting them off at `w`. Then stopping at `T` is freezing the process at the time `w`. -/
theorem stopIndicator_const_of_min_eq {T : WithTop ι} {w : ι} (hT : ⊥ < T)
    (hw : ∀ t : ι, min (t : WithTop ι) T = (min w t : ι)) (X : ι → Ω → E) :
    stopIndicator (fun _ ↦ T) X = fun t ↦ X (min w t) := by
  ext t ω
  rw [stopIndicator_apply, ite_eq_left hT, hw t, WithTop.untopA, WithTop.untopD_coe]

/-- Stopping at `τ` after stopping at `σ` is stopping at `σ ⊓ τ`. -/
@[simp]
theorem stopIndicator_stopIndicator (σ τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator σ (stopIndicator τ X) = stopIndicator (σ ⊓ τ) X := by
  have h : {ω | ⊥ < σ ω} ∩ {ω | ⊥ < τ ω} = {ω | ⊥ < (σ ⊓ τ) ω} := by
    ext ω
    simp
  simp_rw [stopIndicator_eq_indicator', stoppedProcess_indicator_comm', Set.indicator_indicator, h,
    stoppedProcess_stoppedProcess]

/-- The operations `stopIndicator σ` and `stopIndicator τ` commute. -/
theorem stopIndicator_comm (σ τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator σ (stopIndicator τ X) = stopIndicator τ (stopIndicator σ X) := by
  rw [stopIndicator_stopIndicator, stopIndicator_stopIndicator, inf_comm]

/-- At a sample point where `σ` is at most `τ`, a process stopped at `τ` and then at `σ` is stopped
at `σ`. -/
theorem stopIndicator_stopIndicator_apply_of_le (h : σ ω ≤ τ ω) (X : ι → Ω → E) (t : ι) :
    stopIndicator σ (stopIndicator τ X) t ω = stopIndicator σ X t ω := by
  rw [stopIndicator_stopIndicator]
  exact stopIndicator_apply_congr (inf_eq_left.2 h) fun _ _ ↦ rfl

/-- At a sample point where `τ` is at most `σ`, stopping at `σ` does not change a process which is
already stopped at `τ`. -/
theorem stopIndicator_stopIndicator_apply_of_ge (h : τ ω ≤ σ ω) (X : ι → Ω → E) (t : ι) :
    stopIndicator σ (stopIndicator τ X) t ω = stopIndicator τ X t ω := by
  rw [stopIndicator_stopIndicator]
  exact stopIndicator_apply_congr (inf_eq_right.2 h) fun _ _ ↦ rfl

/-- `stopIndicator τ` commutes with the restriction to an event. -/
theorem stopIndicator_indicator (τ : Ω → WithTop ι) (X : ι → Ω → E) (s : Set Ω) :
    stopIndicator τ (fun t ↦ s.indicator (X t)) = fun t ↦ s.indicator (stopIndicator τ X t) := by
  ext t ω
  by_cases hω : ω ∈ s <;> simp [stopIndicator_apply, hω]

/-- A process constant in time, equal to `Y`, is stopped into `Y` restricted to `{⊥ < τ}`. -/
@[simp]
theorem stopIndicator_const (τ : Ω → WithTop ι) (Y : Ω → E) :
    stopIndicator τ (fun _ ↦ Y) = fun _ ↦ {ω | ⊥ < τ ω}.indicator Y :=
  stoppedProcess_const

/-- `stopIndicator τ` commutes with a pointwise map sending `0` to `0`. -/
theorem stopIndicator_comp [Zero F] (τ : Ω → WithTop ι) (X : ι → Ω → E) (g : E → F)
    (hg : g 0 = 0) :
    stopIndicator τ (fun t ω ↦ g (X t ω)) = fun t ω ↦ g (stopIndicator τ X t ω) := by
  ext t ω
  simp only [stopIndicator_apply]
  split_ifs <;> simp [hg]

/-- Applying a pointwise map before stopping at `τ` is the same as applying it to
`stopIndicator τ X` and stopping again at `τ`. The map need not send `0` to `0`. -/
theorem stopIndicator_comp_stopIndicator [Zero F] (τ : Ω → WithTop ι) (X : ι → Ω → E)
    (g : E → F) :
    stopIndicator τ (fun t ω ↦ g (stopIndicator τ X t ω)) =
      stopIndicator τ (fun t ω ↦ g (X t ω)) := by
  ext t ω
  by_cases h : ⊥ < τ ω
  · simp only [stopIndicator_apply, h, ↓reduceIte, WithTop.coe_untopA_min, min_assoc, min_self]
  · simp [stopIndicator_apply, h]

/-- `stopIndicator τ` commutes with a pointwise operation sending `(0, 0)` to `0`. -/
theorem stopIndicator_comp₂ [Zero F] [Zero G] (τ : Ω → WithTop ι) (X : ι → Ω → E)
    (Y : ι → Ω → F) (f : E → F → G) (hf : f 0 0 = 0) :
    stopIndicator τ (fun t ω ↦ f (X t ω) (Y t ω)) =
      fun t ω ↦ f (stopIndicator τ X t ω) (stopIndicator τ Y t ω) := by
  ext t ω
  simp only [stopIndicator_apply]
  split_ifs <;> simp [hf]

end Zero

/-- `stopIndicator τ` is additive. -/
@[simp]
theorem stopIndicator_add [AddZeroClass E] (τ : Ω → WithTop ι) (X Y : ι → Ω → E) :
    stopIndicator τ (X + Y) = stopIndicator τ X + stopIndicator τ Y :=
  stopIndicator_comp₂ τ X Y (· + ·) (add_zero 0)

/-- `stopIndicator τ` commutes with negation. -/
@[simp]
theorem stopIndicator_neg [NegZeroClass E] (τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator τ (-X) = -stopIndicator τ X :=
  stopIndicator_comp τ X (-·) neg_zero

/-- `stopIndicator τ` commutes with subtraction. -/
@[simp]
theorem stopIndicator_sub [SubNegZeroMonoid E] (τ : Ω → WithTop ι) (X Y : ι → Ω → E) :
    stopIndicator τ (X - Y) = stopIndicator τ X - stopIndicator τ Y :=
  stopIndicator_comp₂ τ X Y (· - ·) (sub_zero 0)

/-- Stopping `X - X ⊥` is the same as stopping `X` and then subtracting the initial value of the
result. -/
theorem stopIndicator_sub_bot [SubNegZeroMonoid E] (τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator τ (X - fun _ ↦ X ⊥) = stopIndicator τ X - fun _ ↦ stopIndicator τ X ⊥ := by
  rw [stopIndicator_sub, stopIndicator_const, stopIndicator_bot]

/-- `stopIndicator τ` commutes with multiplication by a constant scalar. -/
@[simp]
theorem stopIndicator_const_smul {R : Type*} [Zero E] [SMulZeroClass R E] (τ : Ω → WithTop ι)
    (c : R) (X : ι → Ω → E) :
    stopIndicator τ (c • X) = c • stopIndicator τ X :=
  stopIndicator_comp τ X (c • ·) (smul_zero c)

/-- If almost every path of `X` is nonnegative at all times, then `stopIndicator τ X` is almost
surely nonnegative at each fixed time. The random time `τ` need not be a stopping time. -/
theorem ae_nonneg_stopIndicator [Zero E] [Preorder E] {_ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ι → Ω → E} (hpos : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω) (τ : Ω → WithTop ι) (t : ι) :
    0 ≤ᵐ[P] stopIndicator τ X t :=
  ae_nonneg_stoppedProcess_indicator hpos τ t

section Variation

variable [Zero E] [TopologicalSpace E] [WeakPseudoEMetricSpace E] {X : ι → Ω → E} {ω : Ω}
  {s : Set ι}

/-- The variation on an initial segment `s` of a path of `stopIndicator τ X` is the variation of the
path of `X` on the times of `s` which are at most `τ`. -/
theorem eVariationOn_stopIndicator (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω)
    (hs : IsLowerSet s) :
    eVariationOn (stopIndicator τ X · ω) s =
      eVariationOn (X · ω) (s ∩ {t | (t : WithTop ι) ≤ τ ω}) := by
  rcases stopIndicator_path_cases τ X ω with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨a, h, hp⟩ <;> rw [hp, h]
  · rw [Pi.zero_def, eVariationOn.const, eVariationOn.subsingleton]
    exact subsingleton_singleton.anti fun t ht ↦ (by simpa using ht.2 : t = ⊥)
  · simp
  · have himage : (min · a) '' s = s ∩ {t | (t : WithTop ι) ≤ a} := by
      ext t
      simp only [mem_image, mem_inter_iff, mem_ofPred_eq, WithTop.coe_le_coe]
      exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ ⟨hs (min_le_left u a) hu, min_le_right u a⟩,
        fun ⟨ht, hta⟩ ↦ ⟨t, ht, min_eq_left hta⟩⟩
    rw [← himage]
    exact eVariationOn.comp_eq_of_monotoneOn (X · ω) (min · a)
      fun _ _ _ _ h ↦ min_le_min_right a h

/-- On an initial segment `s`, the variation of a path of `stopIndicator τ X` is at most the
variation of the path of `X`. -/
theorem eVariationOn_stopIndicator_le (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω)
    (hs : IsLowerSet s) :
    eVariationOn (stopIndicator τ X · ω) s ≤ eVariationOn (X · ω) s :=
  (eVariationOn_stopIndicator τ X ω hs).trans_le (eVariationOn.mono _ inter_subset_left)

/-- If the path of `X` has bounded variation on an initial segment, then so does the path of
`stopIndicator τ X`. -/
theorem _root_.BoundedVariationOn.stopIndicator (h : BoundedVariationOn (X · ω) s)
    (hs : IsLowerSet s) (τ : Ω → WithTop ι) :
    BoundedVariationOn (MeasureTheory.stopIndicator τ X · ω) s :=
  ne_top_of_le_ne_top h (eVariationOn_stopIndicator_le τ X ω hs)

/-- The total variation of a path of `stopIndicator τ X` is at most the supremum over the times
`t ≤ τ` of the variation of the path of `X` up to `t`. -/
theorem eVariationOn_stopIndicator_univ_le_biSup (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω) :
    eVariationOn (stopIndicator τ X · ω) univ ≤
      ⨆ (t : ι) (_ : (t : WithTop ι) ≤ τ ω), eVariationOn (X · ω) (Iic t) := by
  rcases stopIndicator_path_cases τ X ω with ⟨-, h⟩ | ⟨hτ, h⟩ | ⟨a, hτ, h⟩ <;> rw [h]
  · exact (eVariationOn.constant_on (subsingleton_singleton.anti
      (image_subset_iff.2 fun _ _ ↦ rfl))).trans_le zero_le
  · rw [eVariationOn.eq_biSup_inter_Icc]
    exact iSup₂_le fun p _ ↦ le_iSup₂_of_le p.2 (hτ ▸ le_top)
      (eVariationOn.mono _ fun _ ht ↦ ht.2.2)
  · exact le_iSup₂_of_le a hτ.ge (eVariationOn.comp_le_of_monotoneOn (X · ω) (min · a)
      (fun _ _ _ _ hab ↦ min_le_min_right a hab) fun _ _ ↦ min_le_right _ _)

end Variation

section ENorm

variable [TopologicalSpace E] [ESeminormedAddMonoid E]

/-- The extended norm of `stopIndicator τ X` at time `t` is at most the supremum of the extended
norm of the path over the times before both `t` and `τ`. -/
theorem eNorm_stopIndicator_le_biSup (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    ‖stopIndicator τ X t ω‖ₑ ≤ ⨆ (s : ι) (_ : s ≤ t) (_ : (s : WithTop ι) ≤ τ ω), ‖X s ω‖ₑ := by
  rcases stopIndicator_apply_eq_zero_or_exists τ X t ω with h | ⟨s, hst, hsτ, h⟩
  · simp [h]
  · rw [h]
    exact le_iSup₂_of_le s hst (le_iSup_of_le hsτ le_rfl)

/-- The extended norm of `stopIndicator τ X` is at most the supremum of the extended norm of
the path. -/
theorem eNorm_stopIndicator_le_iSup (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    ‖stopIndicator τ X t ω‖ₑ ≤ ⨆ s, ‖X s ω‖ₑ :=
  (eNorm_stopIndicator_le_biSup τ X t ω).trans (iSup_mono fun _ ↦ iSup₂_le fun _ _ ↦ le_rfl)

end ENorm

/-- Suppose that `0 ≤ K` and that the norm of a path `X · ω` is at most `K` strictly before the time
`τ ω`. Up to a time `T`, the path of `1_{τ > ⊥} X^τ` is bounded in norm by `K` plus the norm of `X`
at the time `min (τ ω) T`. The value at `τ ω` itself may exceed `K`. -/
theorem norm_stopIndicator_le_add_norm_stoppedValue_min [SeminormedAddGroup E] {X : ι → Ω → E}
    {τ : Ω → WithTop ι} {ω : Ω} {K : ℝ} (hK : 0 ≤ K) (h : ∀ t : ι, t < τ ω → ‖X t ω‖ ≤ K)
    {t T : ι} (htT : t ≤ T) :
    ‖stopIndicator τ X t ω‖ ≤ K + ‖stoppedValue X (fun ω ↦ min (τ ω) T) ω‖ := by
  have hle : ‖stopIndicator τ X t ω‖ₑ ≤
      ENNReal.ofReal K + ‖stoppedValue X (fun ω ↦ min (τ ω) T) ω‖ₑ := by
    rw [stopIndicator_eq_indicator]
    refine (eNorm_indicator_le_eNorm_self _ _).trans <| (le_iSup₂ (f := fun s (_ : s ≤ T) ↦
      ‖stoppedProcess X τ s ω‖ₑ) t htT).trans (iSup_eNorm_stoppedProcess_le_add fun s hs ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h s hs)
  rwa [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add hK (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hK (norm_nonneg _))] at hle

end MeasureTheory

/-- If a path of `X` is monotone, so is the same path of `stopIndicator τ X`, for every random time
`τ`. The values need not be comparable with `0`. -/
protected theorem Monotone.stopIndicator {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [Preorder E] [Zero E] {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} (hX : Monotone (X · ω)) :
    Monotone (MeasureTheory.stopIndicator τ X · ω) := by
  rw [MeasureTheory.stopIndicator_def]
  exact hX.stoppedProcess_indicator _

/-- If a path of `X` is right-continuous, so is the same path of `stopIndicator τ X`, for every
random time `τ`. -/
protected theorem IsRightContinuous.stopIndicator {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} (hX : IsRightContinuous (X · ω)) :
    IsRightContinuous (MeasureTheory.stopIndicator τ X · ω) :=
  MeasureTheory.prop_stopIndicator_of_prop continuous_const.isRightContinuous
    (fun _ u _ hf ↦ hf.comp_min_const u) hX

/-- Stopping a path without jumps at a random time gives a path without jumps. -/
theorem TauCeti.HasNoJumps.stoppedProcess {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [TopologicalSpace E] {X : ι → Ω → E} {ω : Ω}
    (hX : TauCeti.HasNoJumps (X · ω)) (τ : Ω → WithTop ι) :
    TauCeti.HasNoJumps (MeasureTheory.stoppedProcess X τ · ω) := by
  cases hτ : τ ω with
  | top =>
    have heq : (MeasureTheory.stoppedProcess X τ · ω) = (X · ω) :=
      funext fun t ↦ MeasureTheory.stoppedProcess_eq_of_le (hτ ▸ le_top)
    rwa [heq]
  | coe u =>
    have heq : (MeasureTheory.stoppedProcess X τ · ω) = fun t ↦ X (min t u) ω :=
      funext fun t ↦ by
        rw [MeasureTheory.stoppedProcess_apply, hτ, ← WithTop.coe_min]
        rfl
    rw [heq]
    exact hX.comp_min_const u

/-- If a path of `X` has no jumps, then neither has the same path of `stopIndicator τ X`, for every
random time `τ`. -/
protected theorem TauCeti.HasNoJumps.stopIndicator {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [TopologicalSpace E] [Zero E] {X : ι → Ω → E}
    {ω : Ω} (hX : TauCeti.HasNoJumps (X · ω)) (τ : Ω → WithTop ι) :
    TauCeti.HasNoJumps (MeasureTheory.stopIndicator τ X · ω) :=
  MeasureTheory.prop_stopIndicator_of_prop (TauCeti.hasNoJumps_const 0)
    (fun _ u _ hf ↦ hf.comp_min_const u) hX

namespace ProbabilityTheory

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [Zero E]
  {𝓕 : Filtration ι mΩ}

/-- Indistinguishable processes have indistinguishable `stopIndicator τ`, for every random time
`τ`. -/
protected theorem Indistinguishable.stopIndicator {P : Measure Ω} {X Y : ι → Ω → E}
    (h : X ≡ᵐ[P] Y) (τ : Ω → WithTop ι) : stopIndicator τ X ≡ᵐ[P] stopIndicator τ Y := by
  filter_upwards [h] with ω hω t using stopIndicator_apply_congr rfl fun s _ ↦ hω s

/-- A process has a property locally iff, along some localizing sequence `τ n`, every process
`stopIndicator (τ n) X` has the property. -/
theorem locally_iff_stopIndicator [TopologicalSpace ι] [OrderTopology ι]
    {p : (ι → Ω → E) → Prop} {X : ι → Ω → E} {P : Measure Ω} :
    Locally p 𝓕 X P ↔
      ∃ τ : ℕ → Ω → WithTop ι, IsLocalizingSequence 𝓕 τ P ∧ ∀ n, p (stopIndicator (τ n) X) :=
  Iff.rfl

/-- Every process `stopIndicator (τ n) X` along the chosen localizing sequence `τ` of a process `X`
having a property locally has the property. -/
theorem Locally.stopIndicator_localSeq [TopologicalSpace ι] [OrderTopology ι]
    {p : (ι → Ω → E) → Prop} {X : ι → Ω → E} {P : Measure Ω} (hX : Locally p 𝓕 X P) (n : ℕ) :
    p (stopIndicator (hX.localSeq n) X) :=
  hX.stoppedProcess_localSeq n

/-- A property of processes is stable iff it is preserved by `stopIndicator τ` for every stopping
time `τ`. -/
theorem isStable_iff_stopIndicator {p : (ι → Ω → E) → Prop} :
    IsStable 𝓕 p ↔ ∀ X, p X → ∀ τ, IsStoppingTime 𝓕 τ → p (stopIndicator τ X) :=
  Iff.rfl

/-- If a stable property holds for `stopIndicator σ X`, it holds for `stopIndicator τ X` for every
stopping time `τ ≤ σ`. -/
theorem IsStable.stopIndicator_of_le {p : (ι → Ω → E) → Prop} (hp : IsStable 𝓕 p)
    {X : ι → Ω → E} {σ τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (hτσ : τ ≤ σ)
    (hX : p (stopIndicator σ X)) : p (stopIndicator τ X) := by
  have h := isStable_iff_stopIndicator.1 hp _ hX τ hτ
  rwa [stopIndicator_stopIndicator, inf_eq_left.2 hτσ] at h

/-- A property of paths which holds for the zero path and is preserved by stopping a path at a
deterministic positive time gives a stable class of processes: the processes whose every path has
the property. -/
theorem isStable_forall_path {p : (ι → E) → Prop} (h0 : p 0)
    (hstop : ∀ (f : ι → E) (u : ι), ⊥ < u → p f → p fun t ↦ f (min t u)) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∀ ω, p (X · ω) :=
  isStable_iff_stopIndicator.2 fun _ hX _ _ ω ↦ prop_stopIndicator_of_prop h0 hstop (hX ω)

/-- A property of paths which holds for the zero path and is preserved by stopping a path at a
deterministic positive time gives a stable class of processes: the processes whose almost every
path has the property. -/
theorem isStable_ae_path {P : Measure Ω} {p : (ι → E) → Prop} (h0 : p 0)
    (hstop : ∀ (f : ι → E) (u : ι), ⊥ < u → p f → p fun t ↦ f (min t u)) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∀ᵐ ω ∂P, p (X · ω) :=
  isStable_iff_stopIndicator.2 fun _ hX _ _ ↦
    hX.mono fun _ hω ↦ prop_stopIndicator_of_prop h0 hstop hω

section Map

variable [TopologicalSpace ι] [OrderTopology ι] {F G : Type*} [Zero F] [Zero G]
  {P : Measure Ω} {X : ι → Ω → E} {Y : ι → Ω → F}

/-- If `X` has a property `p` locally and a pointwise map `f` with `f 0 = 0` sends the processes
with `p` to processes with `q`, then `f ∘ X` has `q` locally. No stability is needed. -/
theorem Locally.map {p : (ι → Ω → E) → Prop} {q : (ι → Ω → F) → Prop} (hX : Locally p 𝓕 X P)
    (f : E → F) (hf : f 0 = 0) (hpq : ∀ X', p X' → q fun t ω ↦ f (X' t ω)) :
    Locally q 𝓕 (fun t ω ↦ f (X t ω)) P := by
  obtain ⟨τ, hτ, hpτ⟩ := locally_iff_stopIndicator.1 hX
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stopIndicator_comp _ _ f hf]
  exact hpq _ (hpτ n)

/-- If `X` has a stable property `p` locally, `Y` has a stable property `q` locally, and a pointwise
operation `f` with `f 0 0 = 0` sends the pairs of processes with `p` and `q` to processes with `r`,
then `(t, ω) ↦ f (X t ω) (Y t ω)` has `r` locally. -/
theorem Locally.map₂ {p : (ι → Ω → E) → Prop} {q : (ι → Ω → F) → Prop}
    {r : (ι → Ω → G) → Prop} (hp : IsStable 𝓕 p) (hq : IsStable 𝓕 q) (hX : Locally p 𝓕 X P)
    (hY : Locally q 𝓕 Y P) (f : E → F → G) (hf : f 0 0 = 0)
    (hpqr : ∀ X' Y', p X' → q Y' → r fun t ω ↦ f (X' t ω) (Y' t ω)) :
    Locally r 𝓕 (fun t ω ↦ f (X t ω) (Y t ω)) P := by
  obtain ⟨τ, hτ, hpτ⟩ := locally_iff_stopIndicator.1 hX
  obtain ⟨σ, hσ, hqσ⟩ := locally_iff_stopIndicator.1 hY
  refine locally_iff_stopIndicator.2 ⟨min τ σ, hτ.min hσ, fun n ↦ ?_⟩
  have hX' := hp.stopIndicator_of_le ((hτ.min hσ).isStoppingTime n) (fun _ ↦ min_le_left _ _)
    (hpτ n)
  have hY' := hq.stopIndicator_of_le ((hτ.min hσ).isStoppingTime n) (fun _ ↦ min_le_right _ _)
    (hqσ n)
  rw [stopIndicator_comp₂ _ _ _ f hf]
  exact hpqr _ _ hX' hY'

end Map

end ProbabilityTheory
