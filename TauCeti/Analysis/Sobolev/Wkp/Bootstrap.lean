/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Topology.Sets.Opens

/-!
# Bootstrapping the integrability exponent of a Sobolev function

Interior regularity theorems for elliptic equations often come in the form of a conditional gain:
a solution whose derivatives of order at most `k` are in `Lᵗ` has its derivatives of order `k + 1`
in `Lᵗ` as well, near every point. This file removes the condition. If `u` is locally in
`W^{k+1,p}` on an open set `Ω`, and near every point of `Ω` membership in `W^{k,t}` improves to
membership in `W^{k+1,t}`, for every exponent `t` in a finite set of exponents between `p` and
`q < ∞` that depends only on `p`, `q` and the dimension, then `u` is in `W^{k+1,q}(U)` for every
open `U` with compact closure in `Ω` (`TauCeti.Wkp.exists_finset_forall_exists_value_ae_eq`). The
finiteness matters for equations whose coefficients are close to regular ones, up to a tolerance
that depends on the exponent: one tolerance then serves all steps.

The statement mentions no equation. It is used at `k = 1` for strong solutions of second-order
elliptic equations in non-divergence form, whose value and gradient enter the equation solved by a
cutoff of the solution.

## The argument

By the interior Sobolev embedding, a function locally in `W^{k+1,s}` is locally in `W^{k,t}` as
soon as `s ≤ t < ∞` and `1/s - 1/t ≤ 1/n`, where `n` is the dimension, and the hypothesis then
places it locally in `W^{k+1,t}`. Since `1/p - 1/q ≤ 1`, at most `n` such steps lead from `p` to
`q`. The local functions are glued over a finite cover of the closure of `U`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  the proof of Lemma 9.16.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {k : ℕ} {u : E → ℝ}

/-- One step of the bootstrap: a function locally in `W^{k+1,s}` is locally in `W^{k+1,t}` when
`1/s - 1/t ≤ 1/n` and local membership in `W^{k,t}` improves to local membership in
`W^{k+1,t}`. -/
private theorem exists_nhds_value_ae_eq_of_inv_sub_inv_le {s t : ℝ≥0} [Fact (1 ≤ (s : ℝ≥0∞))]
    [Fact (1 ≤ (t : ℝ≥0∞))] (hst : s ≤ t) (hgap : (s : ℝ)⁻¹ - (t : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹)
    (hu : ∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp mu V (s : ℝ≥0∞) (k + 1),
      value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u)
    (hstep : ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Omega →
      (∃ v : Wkp mu V (t : ℝ≥0∞) k, value k v =ᵐ[mu.restrict (V : Set E)] u) →
      ∀ x ∈ V, ∃ W : Opens E, x ∈ W ∧ ∃ w : Wkp mu W (t : ℝ≥0∞) (k + 1),
        value (k + 1) w =ᵐ[mu.restrict (W : Set E)] u)
    {x : E} (hx : x ∈ Omega) :
    ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp mu V (t : ℝ≥0∞) (k + 1),
      value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u := by
  obtain ⟨V, hxV, v, hv⟩ := hu x hx
  obtain ⟨B, hxB, hB, hBc⟩ :=
    Opens.exists_mem_and_isCompact_closure (U := V ⊓ Omega) (Opens.mem_inf.2 ⟨hxV, hx⟩)
  have hBV : closure (B : Set E) ⊆ V := hB.trans inter_subset_left
  have hBV' : (B : Set E) ⊆ V := subset_closure.trans hBV
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_inv_sub_inv_le (μ := mu) hst hgap hBc hBV
  obtain ⟨T, hT⟩ := exists_sobolevEmbeddingL_of_ae_eq hBV' S hS k
  exact hstep B hBc (hB.trans inter_subset_right)
    ⟨T v, (hT v).trans (ae_restrict_of_ae_restrict_of_subset hBV' hv)⟩ x hxB

/-- Finitely many steps of the bootstrap: `j` of them reach every exponent `t ≥ p` with
`1/p - 1/t ≤ j/n`, through a finite set of exponents depending only on `p`, `t`, `j` and `n`. -/
private theorem exists_finset_forall_exists_nhds_value_ae_eq {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (mu : Measure E) [mu.IsAddHaarMeasure] (j : ℕ) :
    ∀ (t : ℝ≥0) [Fact (1 ≤ (t : ℝ≥0∞))], p ≤ t →
      (p : ℝ)⁻¹ - (t : ℝ)⁻¹ ≤ j * (finrank ℝ E : ℝ)⁻¹ →
      ∃ S : Finset ℝ≥0∞, (∀ s ∈ S, (p : ℝ≥0∞) ≤ s ∧ s ≤ t) ∧
        ∀ {Omega : Opens E} {k : ℕ} {u : E → ℝ},
        (∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp mu V (p : ℝ≥0∞) (k + 1),
          value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u) →
        (∀ s ∈ S, ∀ [Fact (1 ≤ s)], ∀ V : Opens E,
          IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Omega →
          (∃ v : Wkp mu V s k, value k v =ᵐ[mu.restrict (V : Set E)] u) →
          ∀ x ∈ V, ∃ W : Opens E, x ∈ W ∧ ∃ w : Wkp mu W s (k + 1),
            value (k + 1) w =ᵐ[mu.restrict (W : Set E)] u) →
        ∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp mu V (t : ℝ≥0∞) (k + 1),
          value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u := by
  have hp : (0 : ℝ) < p := by
    exact_mod_cast zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞))
  have hd : 0 ≤ (finrank ℝ E : ℝ)⁻¹ := by positivity
  induction j with
  | zero =>
    intro t _ hpt hgap
    refine ⟨{(t : ℝ≥0∞)}, fun s hs => ?_, fun {Omega k u} hu hstep x hx => ?_⟩
    · obtain rfl := Finset.mem_singleton.1 hs
      exact ⟨by exact_mod_cast hpt, le_rfl⟩
    · exact exists_nhds_value_ae_eq_of_inv_sub_inv_le hpt (hgap.trans (by simp)) hu
        (hstep t (Finset.mem_singleton_self _)) hx
  | succ j ih =>
    intro t _ hpt hgap
    -- The intermediate exponent `s = max p s₀` with `1/s₀ = 1/t + 1/n`.
    have ht : (0 : ℝ) < t := hp.trans_le (by exact_mod_cast hpt)
    have hsum : 0 < (t : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹ := by positivity
    set s₀ : ℝ≥0 := ⟨((t : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹)⁻¹, by positivity⟩
    have hs₀ : (s₀ : ℝ)⁻¹ = (t : ℝ)⁻¹ + (finrank ℝ E : ℝ)⁻¹ := inv_inv _
    have hs₀_pos : (0 : ℝ) < s₀ := inv_pos.2 hsum
    have hst : max p s₀ ≤ t := max_le hpt (by
      exact_mod_cast (inv_le_inv₀ ht hs₀_pos).1 (by rw [hs₀]; linarith))
    have : Fact (1 ≤ ((max p s₀ : ℝ≥0) : ℝ≥0∞)) :=
      ⟨(Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞)).trans (by exact_mod_cast le_max_left p s₀)⟩
    obtain ⟨S, hS, H⟩ := ih (max p s₀) (le_max_left _ _) (by
      rcases max_cases p s₀ with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h, sub_self]
        positivity
      · rw [h, hs₀]
        push_cast at hgap
        linarith)
    refine ⟨insert (t : ℝ≥0∞) S, fun s hs => ?_, fun {Omega k u} hu hstep x hx => ?_⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨by exact_mod_cast hpt, le_rfl⟩
      · exact ⟨(hS s hs).1, (hS s hs).2.trans (by exact_mod_cast hst)⟩
    · refine exists_nhds_value_ae_eq_of_inv_sub_inv_le hst ?_
        (H hu fun s hs => hstep s (Finset.mem_insert_of_mem hs))
        (hstep t (Finset.mem_insert_self _ _)) hx
      have h : ((max p s₀ : ℝ≥0) : ℝ)⁻¹ ≤ (s₀ : ℝ)⁻¹ :=
        inv_anti₀ hs₀_pos (by exact_mod_cast le_max_right p s₀)
      linarith

/-- The exponents of the bootstrap from `p` to `q`, when only membership in `W^{k+1,q}` near every
point is asked for. For `q ≤ p` none are needed. -/
private theorem exists_finset_forall_exists_nhds_value_ae_eq_of_ne_top [Nontrivial E]
    (mu : Measure E) [mu.IsAddHaarMeasure] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq_top : q ≠ ⊤) :
    ∃ S : Finset ℝ≥0∞, (∀ t ∈ S, p ≤ t ∧ t ≤ q) ∧
      ∀ {Omega : Opens E} {k : ℕ} {u : E → ℝ},
      (∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp mu V p (k + 1),
        value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u) →
      (∀ t ∈ S, ∀ [Fact (1 ≤ t)], ∀ V : Opens E,
        IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Omega →
        (∃ v : Wkp mu V t k, value k v =ᵐ[mu.restrict (V : Set E)] u) →
        ∀ x ∈ V, ∃ W : Opens E, x ∈ W ∧ ∃ w : Wkp mu W t (k + 1),
          value (k + 1) w =ᵐ[mu.restrict (W : Set E)] u) →
      ∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp mu V q (k + 1),
        value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u := by
  rcases le_total p q with hpq | hqp
  · lift q to ℝ≥0 using hq_top
    lift p to ℝ≥0 using (hpq.trans_lt ENNReal.coe_lt_top).ne
    refine exists_finset_forall_exists_nhds_value_ae_eq mu (finrank ℝ E) q
      (by exact_mod_cast hpq) ?_
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞))
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 finrank_pos.ne')]
    linarith [inv_le_one_of_one_le₀ hp, inv_nonneg.2 q.coe_nonneg]
  · refine ⟨∅, by simp, fun {Omega k u} hu _ x hx => ?_⟩
    obtain ⟨V, hxV, v, hv⟩ := hu x hx
    obtain ⟨B, hxB, hBV, hBc⟩ := Opens.exists_mem_and_isCompact_closure hxV
    have : IsFiniteMeasure (mu.restrict (B : Set E)) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hBc.measure_lt_top).ne
    obtain ⟨w, hw⟩ := exists_value_ae_eq_of_le (subset_closure.trans hBV) ⟨v, hv⟩
    exact ⟨B, hxB, ofExponentLEL hqp (k + 1) w, (value_ofExponentLEL_ae hqp (k + 1) w).trans hw⟩

/-- **Bootstrapping the integrability exponent.** Let `1 ≤ p ≤ ∞` and `1 ≤ q < ∞`. There is a
finite set `S` of exponents between `p` and `q`, depending only on `p`, `q` and the dimension, with
the following property. Let `u` be locally in `W^{k+1,p}` on the open set `Ω`: near every point of
`Ω` it agrees almost everywhere with an element of `W^{k+1,p}`. Suppose that for every `t ∈ S` and
every open `V` with compact closure in `Ω`, if `u` is in `W^{k,t}(V)` then it is in `W^{k+1,t}` near
every point of `V`. Then `u` is in `W^{k+1,q}(U)` for every open `U` with compact closure in `Ω`.

Since `S` is finite and chosen before `Ω` and `u`, the gain may be known only under a smallness
condition that depends on the exponent `t`. For `q ≤ p` the set `S` can be empty; then the
conclusion is the inclusion of `Lᵖ` in `L^q` on sets of finite measure. -/
theorem exists_finset_forall_exists_value_ae_eq (mu : Measure E) [mu.IsAddHaarMeasure]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    ∃ S : Finset ℝ≥0∞, (∀ t ∈ S, p ≤ t ∧ t ≤ q) ∧
      ∀ {Omega : Opens E} {k : ℕ} {u : E → ℝ},
      (∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp mu V p (k + 1),
        value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u) →
      (∀ t ∈ S, ∀ [Fact (1 ≤ t)], ∀ V : Opens E,
        IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Omega →
        (∃ v : Wkp mu V t k, value k v =ᵐ[mu.restrict (V : Set E)] u) →
        ∀ x ∈ V, ∃ W : Opens E, x ∈ W ∧ ∃ w : Wkp mu W t (k + 1),
          value (k + 1) w =ᵐ[mu.restrict (W : Set E)] u) →
      ∀ {U : Opens E}, IsCompact (closure (U : Set E)) → closure (U : Set E) ⊆ Omega →
      ∃ v : Wkp mu U q (k + 1), value (k + 1) v =ᵐ[mu.restrict (U : Set E)] u := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero every function is constant.
    refine ⟨∅, by simp, fun {Omega k u} _ _ {U} hUc _ => ?_⟩
    obtain ⟨v, hv⟩ := exists_value_ae_eq_of_contDiffOn_closure (mu := mu) (p := q) hUc (k + 1)
      (g := fun _ => u 0) contDiffOn_const
    exact ⟨v, hv.trans (.of_forall fun x => congrArg u (Subsingleton.elim 0 x))⟩
  -- It is enough to place `u` in `W^{k+1,q}` near every point of `Ω`.
  obtain ⟨S, hS, H⟩ :=
    exists_finset_forall_exists_nhds_value_ae_eq_of_ne_top mu (p := p) (q := q) hq_top
  refine ⟨S, hS, fun {Omega k u} hu hstep {U} hUc hUΩ =>
    exists_value_ae_eq_of_isCompact hUc subset_closure (k + 1) fun x hx => ?_⟩
  obtain ⟨V, hxV, hV⟩ := H hu hstep x (hUΩ hx)
  exact ⟨V, hxV, exists_value_ae_eq_of_le inf_le_right hV⟩

end TauCeti.Wkp
