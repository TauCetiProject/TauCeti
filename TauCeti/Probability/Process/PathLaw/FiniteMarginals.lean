/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# Finite-dimensional marginal uniqueness

A finite measure on path space `ℕ → α` is determined by its finite prefix marginals: any measure
agreeing with it on every prefix projection (`prefixProj α n`, the projection to the first `n`
coordinates) is equal to it. This is the form of `TauCeti.Measure.ext_of_map_frestrictLe` for
sequences in one space with prefixes indexed by `Fin n`, not new measure theory.

The public API:
* `measure_eq_of_prefixProj_map_eq` — the map-equality form;
* `measure_eq_of_fin_marginals_eq` — the setwise form;
* `prefixProjPair`, `measurable_prefixProjPair`, `prefixProjPair_comp` — the same prefix
  projection, carrying an extra factor along;
* `measure_eq_of_prefixProjPair_map_eq` — paired finite-marginal uniqueness on `T × (ℕ → α)`.

The paired form reduces to the unpaired one rather than reproving it. Mathlib's
`IsProjectiveLimit` is stated for dependent products `∀ i, α i`, and `T × (ℕ → α)` is not of that
shape — but replicating the first factor at every coordinate, `(t, x) ↦ fun n => (t, x n)`, embeds
it in `ℕ → T × α`, which is. That map has an explicit measurable left inverse, so it is injective on
measures, and each of its prefix marginals is read off the paired prefix marginal one step longer.

Both apply directly to probability measures, since `IsProbabilityMeasure` provides
`IsFiniteMeasure`, so no separate probability-measure theorem is needed.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {α : Type*} [MeasurableSpace α]

/-- **Finite-marginal uniqueness.** Two measures on `ℕ → α`, with `μ` finite, that have the same
law under every finite prefix projection `prefixProj α n` are equal. (Finiteness of `ν` is not
needed: projective-limit uniqueness only requires the prefix-marginal family, supplied by `μ`, to
be finite.) -/
theorem measure_eq_of_prefixProj_map_eq {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (h : ∀ n, μ.map (prefixProj α n) = ν.map (prefixProj α n)) : μ = ν := by
  refine TauCeti.Measure.ext_of_map_frestrictLe fun n => ?_
  -- The prefix `{0, …, n}` is the prefix of the first `n + 1` coordinates, reindexed.
  let g : (Fin (n + 1) → α) → (Finset.Iic n → α) := fun y i =>
    y ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.1 i.property)⟩
  have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply _
  have hcomp : Preorder.frestrictLe (π := fun _ => α) n = g ∘ prefixProj α (n + 1) := by
    funext x i
    simp [g, prefixProj_apply]
  rw [hcomp, ← Measure.map_map hg (measurable_prefixProj _),
    ← Measure.map_map hg (measurable_prefixProj _), h]

/-- **Finite-marginal uniqueness, setwise form**: two measures on `ℕ → α`, with `μ` finite,
agreeing on every measurable prefix-cylinder are equal. It assumes only `μ` is finite; `ν`'s
finiteness is forced by the conclusion. -/
theorem measure_eq_of_fin_marginals_eq {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (h : ∀ (n : ℕ) (S : Set (Fin n → α)), MeasurableSet S →
      μ.map (prefixProj α n) S = ν.map (prefixProj α n) S) : μ = ν :=
  measure_eq_of_prefixProj_map_eq fun n => Measure.ext fun S hS => h n S hS

/-- The prefix map onto the first `n` path coordinates, keeping the first factor. -/
def prefixProjPair (T α : Type*) (n : ℕ) : T × (ℕ → α) → T × (Fin n → α) :=
  fun q => (q.1, fun i : Fin n => q.2 i)

/-- Applying the paired prefix map. -/
@[simp]
theorem prefixProjPair_apply {T α : Type*} (n : ℕ) (q : T × (ℕ → α)) :
    prefixProjPair T α n q = (q.1, fun i : Fin n => q.2 i) :=
  (rfl)

/-- The paired prefix projection is measurable: it keeps the first factor and reads finitely many
path coordinates. -/
theorem measurable_prefixProjPair (T α : Type*) [MeasurableSpace T] [MeasurableSpace α]
    (n : ℕ) : Measurable (prefixProjPair T α n) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply (i : ℕ)).comp measurable_snd)


/-! ## Paired prefix marginals -/


/-- Longer prefixes refine shorter ones. -/
theorem prefixProjPair_comp {T α : Type*} {m n : ℕ} (hmn : m ≤ n) : prefixProjPair T α m
      = (fun r : T × (Fin n → α) =>
          (r.1, fun i : Fin m => r.2 (Fin.castLE hmn i))) ∘ prefixProjPair T α n := by
  funext q
  simp only [prefixProjPair, Function.comp_apply, Fin.val_castLE]

/-- **Paired finite-marginal uniqueness.** Two measures on `T × (ℕ → α)` that agree under every
prefix projection — keeping the `T` coordinate — are equal.

As with `measure_eq_of_prefixProj_map_eq`, only one of the two measures need be assumed finite: the
`n = 0` projection already forces the total masses to agree, since `prefixProjPair` retains the
first factor even at the empty prefix. -/
theorem measure_eq_of_prefixProjPair_map_eq {T : Type*} [MeasurableSpace T]
    {μ ν : Measure (T × (ℕ → α))} [IsFiniteMeasure μ]
    (h : ∀ n, μ.map (prefixProjPair T α n) = ν.map (prefixProjPair T α n)) : μ = ν := by
  -- Replicate the first factor at every coordinate, turning the pair into an honest path.
  set R : T × (ℕ → α) → (ℕ → T × α) := fun q n => (q.1, q.2 n) with hR
  have hRm : Measurable R := Measurable.of_eval fun n =>
    measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
  -- `R` has an explicit measurable left inverse, so it is injective on measures.
  have hL : Function.LeftInverse (fun y : ℕ → T × α => ((y 0).1, fun n => (y n).2)) R := by
    intro q; ext <;> rfl
  have hLm : Measurable (fun y : ℕ → T × α => ((y 0).1, fun n => (y n).2)) :=
    (measurable_fst.comp (measurable_pi_apply 0)).prodMk
      (Measurable.of_eval fun n => measurable_snd.comp (measurable_pi_apply n))
  have : IsFiniteMeasure (μ.map R) := Measure.isFiniteMeasure_map _ _
  -- Enough to identify the replicated measures: the left inverse recovers the originals.
  suffices hmap : (μ.map R) = (ν.map R) by
    have := congrArg (fun ρ => ρ.map (fun y : ℕ → T × α => ((y 0).1, fun n => (y n).2))) hmap
    simpa only [Measure.map_map hLm hRm, Function.comp_def, hL _, Measure.map_id'] using this
  -- Prefix marginals of the replicated measures come from the paired prefix marginals.
  refine measure_eq_of_prefixProj_map_eq fun n => ?_
  have hstep : ∀ ρ : Measure (T × (ℕ → α)),
      (ρ.map R).map (prefixProj (T × α) n)
        = (ρ.map (prefixProjPair T α (n + 1))).map
            (fun r : T × (Fin (n + 1) → α) => fun i : Fin n => (r.1, r.2 i.castSucc)) := by
    intro ρ
    have hcut : Measurable (fun r : T × (Fin (n + 1) → α) => fun i : Fin n =>
        (r.1, r.2 i.castSucc)) :=
      Measurable.of_eval fun i =>
        measurable_fst.prodMk ((measurable_pi_apply i.castSucc).comp measurable_snd)
    have hfun : prefixProj (T × α) n ∘ R
        = (fun r : T × (Fin (n + 1) → α) => fun i : Fin n => (r.1, r.2 i.castSucc))
            ∘ prefixProjPair T α (n + 1) := by
      funext q i
      simp only [Function.comp_apply, hR, prefixProj_apply, prefixProjPair_apply, Fin.val_castSucc]
    rw [Measure.map_map (measurable_prefixProj (α := T × α) n) hRm,
      Measure.map_map hcut (measurable_prefixProjPair T α (n + 1)), hfun]
  rw [hstep μ, hstep ν, h (n + 1)]

end Probability

end TauCeti
