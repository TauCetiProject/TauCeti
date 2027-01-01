/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.DeletionCriterion

/-!
# Deleting the largest letter: sequences of sums and uniformity over the sums

Examples for `TauCeti.Condensation.tendsto_tvDist_map_swapDrop_sumCond` and
`TauCeti.Condensation.tendsto_sumCond_real_existsUnique`.

* If, for each `ε > 0`, the residual weight for the sum `s n` of an independent word of length
  `n - 1` is at least `1 - ε` with probability tending to one, then both conclusions hold as `n → ∞`
  for words of length `n` conditioned on the sum `s n`.
* If the assumption on the residual weight holds uniformly for the sums in a set `S n`, then the
  total variation distance tends to zero uniformly for the sums in `S n`.
-/

public section

open Filter MeasureTheory TauCeti.Condensation
open scoped Topology

variable {μ : Measure ℕ} [IsProbabilityMeasure μ]

/-- The criterion for a sequence of sums: if, for each `ε > 0`, the residual weight of an
independent word of length `n - 1` is at least `1 - ε` with probability tending to one, then both
conclusions hold as `n → ∞` for words of length `n` conditioned on the sum `s n`. The empty word
does not matter in the limit. -/
example {s : ℕ → ℕ}
    (hw : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      (wordLaw μ (n - 1)).real {u | residualWeight μ (s n) u < 1 - ε}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ tvDist ((sumCond μ n (s n)).map swapDrop) (wordLaw μ (n - 1)))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (sumCond μ n (s n)).real {w | ∃! i : Fin n, ∀ j, w j ≤ w i})
      atTop (𝓝 1) :=
  ⟨tendsto_tvDist_map_swapDrop_sumCond (eventually_gt_atTop 0) hw,
    tendsto_sumCond_real_existsUnique (eventually_gt_atTop 0) hw⟩

/-- The criterion uniformly over the sums: if the probability that the residual weight is below
`1 - ε` is small for all sums in `S n` simultaneously when `n` is large, then the total variation
distance is small for all sums in `S n` simultaneously when `n` is large. -/
example {S : ℕ → Set ℕ}
    (hw : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ s ∈ S n,
      (wordLaw μ (n - 1)).real {u | residualWeight μ s u < 1 - ε} < δ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ s ∈ S n,
      tvDist ((sumCond μ n s).map swapDrop) (wordLaw μ (n - 1)) < δ := by
  let l : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓ 𝓟 {p : ℕ × ℕ | p.2 ∈ S p.1}
  have hn : ∀ᶠ p : ℕ × ℕ in l, 0 < p.1 :=
    (tendsto_comap.mono_left inf_le_left).eventually (eventually_gt_atTop 0)
  have hw' : ∀ ε : ℝ, 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      (wordLaw μ (p.1 - 1)).real {u | residualWeight μ p.2 u < 1 - ε}) l (𝓝 0) := by
    intro ε hε
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · filter_upwards with p
      exact ha.trans_le measureReal_nonneg
    · rw [Filter.eventually_inf_principal, eventually_comap]
      filter_upwards [hw ε hε a ha] with n hn p hp hmem
      obtain ⟨n', s⟩ := p
      simp only at hp
      subst hp
      exact hn s hmem
  have htv := tendsto_tvDist_map_swapDrop_sumCond (μ := μ)
    (l := l) (n := Prod.fst) (s := Prod.snd) hn hw'
  have hsmall : ∀ᶠ p : ℕ × ℕ in l,
      tvDist ((sumCond μ p.1 p.2).map swapDrop) (wordLaw μ (p.1 - 1)) < δ :=
    (tendsto_order.1 htv).2 δ hδ
  rw [Filter.eventually_inf_principal, eventually_comap] at hsmall
  filter_upwards [hsmall] with n hn s hs
  exact hn (n, s) rfl hs
