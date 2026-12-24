/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Process.Stopping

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

This file gives the explicit value of `stopIndicator τ X`, its dependence only on `τ ω` and on the
path up to the current time, its values up to `τ`, where `τ = ⊥` and at the initial time, the
constancy of its paths from `τ` on, its agreement with `X^τ` when `τ` is everywhere positive
(`MeasureTheory.stopIndicator_eq_stoppedProcess`), the three possible forms of its paths
(`MeasureTheory.stopIndicator_path_cases`), the bound of their variation on initial segments by that
of the paths of `X` (`MeasureTheory.eVariationOn_stopIndicator_le`),
stopping twice (`MeasureTheory.stopIndicator_stopIndicator`), its commutation with indicators of
events, with pointwise maps and operations vanishing at `0` (sums, differences, negation and
scalar multiples among them), its almost-sure nonnegativity when `X` is nonnegative
(`MeasureTheory.ae_nonneg_stopIndicator`), and the bound of its extended norm by the supremum of the
extended norm of the path before `τ`.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, Chapter VI.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter 7.

## Provenance

The definition of `stopIndicator` and the statement of `stopIndicator_stopIndicator` follow
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: files
`BrownianMotion/Auxiliary/StoppedProcess.lean` by Rémy Degenne and Etienne Marion, and
`BrownianMotion/Auxiliary/StoppedValue.lean` by Etienne Marion. The statement of
`stopIndicator_path_cases` follows `BrownianMotion/FiniteVariation/Process.lean` by Rémy Degenne, at
the same commit. No code was copied; the proofs are written from the mathematics.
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

/-- If the path of `X` has equal values at the ends of a gap `a ⋖ b`, then so does the path of
`stopIndicator τ X`. -/
theorem stopIndicator_eq_of_covBy {a b : ι} (hab : a ⋖ b) (h : X a ω = X b ω)
    (τ : Ω → WithTop ι) : stopIndicator τ X a ω = stopIndicator τ X b ω := by
  rcases stopIndicator_path_cases τ X ω with ⟨-, hs⟩ | ⟨-, hs⟩ | ⟨s, -, hs⟩
  · exact (congrFun hs a).trans (congrFun hs b).symm
  · exact (congrFun hs a).trans (h.trans (congrFun hs b).symm)
  · refine (congrFun hs a).trans (Eq.trans ?_ (congrFun hs b).symm)
    rcases lt_or_ge a s with has | hsa
    · simp only [min_eq_left has.le, min_eq_left (hab.ge_of_gt has), h]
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

/-- Stopping at `τ` after stopping at `σ` is stopping at `σ ⊓ τ`. -/
@[simp]
theorem stopIndicator_stopIndicator (σ τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator σ (stopIndicator τ X) = stopIndicator (σ ⊓ τ) X := by
  have h : {ω | ⊥ < σ ω} ∩ {ω | ⊥ < τ ω} = {ω | ⊥ < (σ ⊓ τ) ω} := by
    ext ω
    simp
  simp_rw [stopIndicator_eq_indicator', stoppedProcess_indicator_comm', Set.indicator_indicator, h,
    stoppedProcess_stoppedProcess]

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

/-- On an initial segment `s`, the variation of a path of `stopIndicator τ X` is at most the
variation of the path of `X`. -/
theorem eVariationOn_stopIndicator_le (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω)
    (hs : IsLowerSet s) :
    eVariationOn (stopIndicator τ X · ω) s ≤ eVariationOn (X · ω) s := by
  rcases stopIndicator_path_cases τ X ω with ⟨-, h⟩ | ⟨-, h⟩ | ⟨a, -, h⟩ <;> rw [h]
  · exact (eVariationOn.constant_on (subsingleton_singleton.anti
      (image_subset_iff.2 fun _ _ ↦ rfl))).trans_le zero_le
  · exact eVariationOn.comp_le_of_monotoneOn (X · ω) (min · a)
      (fun _ _ _ _ hab ↦ min_le_min_right a hab) fun _ ht ↦ hs (min_le_left _ _) ht

/-- If the path of `X` has bounded variation on an initial segment, then so does the path of
`stopIndicator τ X`. -/
theorem _root_.BoundedVariationOn.stopIndicator (h : BoundedVariationOn (X · ω) s)
    (hs : IsLowerSet s) (τ : Ω → WithTop ι) :
    BoundedVariationOn (MeasureTheory.stopIndicator τ X · ω) s :=
  ne_top_of_le_ne_top h (eVariationOn_stopIndicator_le τ X ω hs)

end Variation

section ENorm

variable [TopologicalSpace E] [ESeminormedAddMonoid E]

/-- The extended norm of `stopIndicator τ X` at time `t` is at most the supremum of the extended
norm of the path over the times before both `t` and `τ`. -/
theorem eNorm_stopIndicator_le_biSup (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    ‖stopIndicator τ X t ω‖ₑ ≤ ⨆ (s : ι) (_ : s ≤ t) (_ : (s : WithTop ι) ≤ τ ω), ‖X s ω‖ₑ := by
  by_cases h : ⊥ < τ ω
  · have hne : min (t : WithTop ι) (τ ω) ≠ ⊤ :=
      ((min_le_left _ _).trans_lt (WithTop.coe_lt_top t)).ne
    rw [stopIndicator_apply]
    simp only [h, ↓reduceIte]
    refine le_iSup₂_of_le (f := fun (s : ι) _ ↦ ⨆ (_ : (s : WithTop ι) ≤ τ ω), ‖X s ω‖ₑ) _
      (WithTop.untopA_le (min_le_left _ _)) (le_iSup_of_le ?_ le_rfl)
    rw [WithTop.untopA_eq_untop hne, WithTop.coe_untop]
    exact min_le_right _ _
  · simp [stopIndicator_apply_of_eq_bot (not_bot_lt_iff.mp h)]

/-- The extended norm of `stopIndicator τ X` is at most the supremum of the extended norm of
the path. -/
theorem eNorm_stopIndicator_le_iSup (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    ‖stopIndicator τ X t ω‖ₑ ≤ ⨆ s, ‖X s ω‖ₑ :=
  (eNorm_stopIndicator_le_biSup τ X t ω).trans (iSup_mono fun _ ↦ iSup₂_le fun _ _ ↦ le_rfl)

end ENorm

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [Zero E]
  {𝓕 : Filtration ι mΩ}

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

end ProbabilityTheory
