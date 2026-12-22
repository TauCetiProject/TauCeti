/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Order.Filter.IndicatorFunction

/-!
# A monotone class theorem for bounded strongly measurable functions

Let `𝒞` be a π-system generating the σ-algebra of `α`, and let `E` be a normed group. A
property of functions `α → E` which holds for the constants and for the functions `1_s c` with
`s ∈ 𝒞`, is stable under sums of bounded strongly measurable functions, and is stable under
pointwise limits of uniformly bounded sequences of strongly measurable functions, holds for every
bounded strongly measurable function
(`MeasureTheory.StronglyMeasurable.induction_of_norm_le_of_isPiSystem`).

Compared with `MeasureTheory.StronglyMeasurable.induction`, the property only has to be checked on
the indicators of the sets of a generating π-system, and the limits are bounded. The second point
is what makes the principle apply to properties which pass to the limit by a dominated convergence
theorem, for instance the equality of two integrals.

## Provenance

The proof follows the one of `ProbabilityTheory.IsControlIntegrable.induction_of_norm_le` in
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Induction.lean` by Rémy Degenne. The statement there is for predictable
processes; here it is for an arbitrary generating π-system.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory.StronglyMeasurable

variable {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E]

/-- The monotone class theorem for the indicators of measurable sets. -/
private theorem induction_indicator_of_isPiSystem {𝒞 : Set (Set α)}
    (hgen : m = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞) {motive : (α → E) → Prop}
    (const : ∀ c : E, motive fun _ ↦ c)
    (indicator : ∀ s ∈ 𝒞, ∀ c : E, motive (s.indicator fun _ ↦ c))
    (add : ∀ ⦃f g : α → E⦄, StronglyMeasurable f → StronglyMeasurable g →
      (∃ C, ∀ x, ‖f x‖ ≤ C) → (∃ C, ∀ x, ‖g x‖ ≤ C) → motive f → motive g → motive (f + g))
    (lim : ∀ ⦃f : ℕ → α → E⦄ ⦃g : α → E⦄ ⦃C : ℝ⦄, (∀ n, StronglyMeasurable (f n)) →
      (∀ n x, ‖f n x‖ ≤ C) → (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) →
      (∀ n, motive (f n)) → motive g)
    {s : Set α} (hs : MeasurableSet s) (c : E) : motive (s.indicator fun _ ↦ c) := by
  have hmeas {s : Set α} (hs : MeasurableSet s) (c : E) :
      StronglyMeasurable (s.indicator fun _ ↦ c) := stronglyMeasurable_const.indicator hs
  have hbdd (s : Set α) (c : E) : ∃ C, ∀ x, ‖s.indicator (fun _ ↦ c) x‖ ≤ C :=
    ⟨‖c‖, fun _ ↦ norm_indicator_le_norm_self _ _⟩
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi generalizing c with
  | empty => simpa only [indicator_empty] using const 0
  | basic s hs => exact indicator s hs c
  | compl s hs ih =>
    have h_eq : sᶜ.indicator (fun _ ↦ c) = (fun _ ↦ c) + s.indicator fun _ ↦ -c := by
      ext x
      by_cases h : x ∈ s <;> simp [h]
    rw [h_eq]
    exact add stronglyMeasurable_const (hmeas hs _) ⟨‖c‖, fun _ ↦ le_rfl⟩ (hbdd s _) (const c)
      (ih _)
  | iUnion f hf_disj hf ih =>
    -- the indicator of the union is the limit of the indicators of the finite unions
    have h_meas (n : ℕ) : MeasurableSet (accumulate f n) :=
      .biUnion (to_countable _) fun i _ ↦ hf i
    have h_fin (n : ℕ) : motive ((accumulate f n).indicator fun _ ↦ c) := by
      induction n with
      | zero => simpa only [accumulate_zero_nat] using ih 0 c
      | succ n ihn =>
        rw [accumulate_succ,
          indicator_union_of_disjoint (disjoint_accumulate hf_disj n.lt_succ_self)]
        exact add (hmeas (h_meas n) c) (hmeas (hf _) c) (hbdd _ c) (hbdd _ c) ihn (ih _ c)
    refine lim (C := ‖c‖) (fun n ↦ hmeas (h_meas n) c)
      (fun n x ↦ norm_indicator_le_norm_self _ _) (fun x ↦ ?_) h_fin
    simpa only [iUnion_accumulate] using
      (monotone_accumulate.tendsto_indicator _ (fun _ ↦ c) x).mono_right (pure_le_nhds _)

/-- **Monotone class theorem for bounded strongly measurable functions**: let `𝒞` be a π-system
generating the σ-algebra. If a property of functions holds for the constants and for the functions
`1_s c` with `s ∈ 𝒞`, is stable under sums of bounded strongly measurable functions, and is stable
under pointwise limits of uniformly bounded sequences of strongly measurable functions, then it
holds for every bounded strongly measurable function. -/
theorem induction_of_norm_le_of_isPiSystem {𝒞 : Set (Set α)}
    (hgen : m = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞) {motive : (α → E) → Prop}
    (const : ∀ c : E, motive fun _ ↦ c)
    (indicator : ∀ s ∈ 𝒞, ∀ c : E, motive (s.indicator fun _ ↦ c))
    (add : ∀ ⦃f g : α → E⦄, StronglyMeasurable f → StronglyMeasurable g →
      (∃ C, ∀ x, ‖f x‖ ≤ C) → (∃ C, ∀ x, ‖g x‖ ≤ C) → motive f → motive g → motive (f + g))
    (lim : ∀ ⦃f : ℕ → α → E⦄ ⦃g : α → E⦄ ⦃C : ℝ⦄, (∀ n, StronglyMeasurable (f n)) →
      (∀ n x, ‖f n x‖ ≤ C) → (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) →
      (∀ n, motive (f n)) → motive g)
    {f : α → E} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : motive f := by
  -- truncate a sequence of simple functions converging to `f`
  let s (n : ℕ) : SimpleFunc α E := (hf.approx n).map fun y ↦ if ‖y‖ < |C| + 1 then y else 0
  have hs_le (n : ℕ) (x : α) : ‖s n x‖ ≤ |C| + 1 := by
    simp only [s, SimpleFunc.map_apply]
    split_ifs with h
    · exact h.le
    · rw [norm_zero]
      positivity
  have hs_lim (x : α) : Tendsto (s · x) atTop (𝓝 (f x)) := by
    have hx : ‖f x‖ < |C| + 1 := ((hC x).trans (le_abs_self C)).trans_lt (lt_add_one _)
    refine (hf.tendsto_approx x).congr' ?_
    filter_upwards [(hf.tendsto_approx x).norm.eventually_lt_const hx] with n hn
    simp only [s, SimpleFunc.map_apply, ite_eq_left hn]
  refine lim (fun n ↦ (s n).stronglyMeasurable) hs_le hs_lim fun n ↦ ?_
  induction s n using SimpleFunc.induction with
  | const c ht =>
    simpa only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, SimpleFunc.const_zero,
      FunLike.coe_zero, piecewise_eq_indicator] using!
      induction_indicator_of_isPiSystem hgen hpi const indicator add lim ht c
  | add _ hf hg =>
    exact add (SimpleFunc.stronglyMeasurable _) (SimpleFunc.stronglyMeasurable _)
      (SimpleFunc.exists_forall_norm_le _) (SimpleFunc.exists_forall_norm_le _) hf hg

end MeasureTheory.StronglyMeasurable
