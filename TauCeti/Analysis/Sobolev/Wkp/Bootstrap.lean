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
import TauCeti.Data.ENNReal.Induction
import TauCeti.Topology.Sets.Opens

/-!
# Bootstrapping the integrability exponent of a Sobolev function

Interior regularity theorems for elliptic equations often come in the form of a conditional gain:
a solution whose derivatives of order at most `k` are in `Lᵗ` has its derivatives of order `k + 1`
in `Lᵗ` as well, near every point. This file removes the condition. If `u` is locally in
`W^{k+1,p}` on an open set `Ω`, and near every point of `Ω` membership in `W^{k,t}` improves to
membership in `W^{k+1,t}`, for every exponent `t` between `p` and `q < ∞`, then `u` is in
`W^{k+1,q}(U)` for every open `U` with compact closure in `Ω`
(`TauCeti.Wkp.exists_value_ae_eq_of_forall_exists_succ`).

The statement mentions no equation. It is used at `k = 1` for strong solutions of second-order
elliptic equations in non-divergence form, whose value and gradient enter the equation solved by a
cutoff of the solution.

## The argument

By the interior Sobolev embedding, a function locally in `W^{k+1,s}` is locally in `W^{k,t}` as
soon as `s ≤ t < ∞` and `1/s - 1/t ≤ 1/n`, where `n` is the dimension, and the hypothesis then
places it locally in `W^{k+1,t}`. Since `1/p - 1/q ≤ 1`, at most `n` such steps lead from `p` to
`q` (`ENNReal.induction_of_inv_le_inv_add`). The local functions are glued over a finite cover of
the closure of `U`.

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

/-- **Bootstrapping the integrability exponent.** Let `1 ≤ p ≤ ∞` and `1 ≤ q < ∞`, and let `u` be
locally in `W^{k+1,p}` on the open set `Ω`: near every point of `Ω` it agrees almost everywhere
with an element of `W^{k+1,p}`. Suppose that for every exponent `t` with `p ≤ t ≤ q` and every open
`V` with compact closure in `Ω`, if `u` is in `W^{k,t}(V)` then it is in `W^{k+1,t}` near every
point of `V`. Then `u` is in `W^{k+1,q}(U)` for every open `U` with compact closure in `Ω`.

The condition on `t` is empty when `q < p`; then the conclusion is the inclusion of `Lᵖ` in `L^q`
on sets of finite measure. -/
theorem exists_value_ae_eq_of_forall_exists_succ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq_top : q ≠ ⊤)
    (hu : ∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp mu V p (k + 1),
      value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u)
    (hstep : ∀ (t : ℝ≥0∞) [Fact (1 ≤ t)], p ≤ t → t ≤ q → ∀ V : Opens E,
      IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Omega →
      (∃ v : Wkp mu V t k, value k v =ᵐ[mu.restrict (V : Set E)] u) →
      ∀ x ∈ V, ∃ W : Opens E, x ∈ W ∧ ∃ w : Wkp mu W t (k + 1),
        value (k + 1) w =ᵐ[mu.restrict (W : Set E)] u)
    {U : Opens E} (hUc : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Omega) :
    ∃ v : Wkp mu U q (k + 1), value (k + 1) v =ᵐ[mu.restrict (U : Set E)] u := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero every function is constant.
    obtain ⟨v, hv⟩ := exists_value_ae_eq_of_contDiffOn_closure (mu := mu) (p := q) hUc (k + 1)
      (g := fun _ => u 0) contDiffOn_const
    exact ⟨v, hv.trans (.of_forall fun x => congrArg u (Subsingleton.elim 0 x))⟩
  -- It is enough to place `u` in `W^{k+1,q}` near every point of `Ω`.
  suffices h : ∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp mu V q (k + 1),
      value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u by
    refine exists_value_ae_eq_of_isCompact hUc subset_closure (k + 1) fun x hx => ?_
    obtain ⟨V, hxV, hV⟩ := h x (hUΩ hx)
    exact ⟨V, hxV, exists_value_ae_eq_of_le inf_le_right hV⟩
  intro x hx
  rcases le_total p q with hpq | hqp
  · -- Induction on the exponent, in steps of `1/n` in the reciprocal.
    refine ENNReal.induction_of_inv_le_inv_add (ν := (finrank ℝ E : ℝ≥0∞)⁻¹)
      (P := fun t => ∀ [Fact (1 ≤ t)], ∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧
        ∃ v : Wkp mu V t (k + 1), value (k + 1) v =ᵐ[mu.restrict (V : Set E)] u)
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) hpq hu ?_ x hx
    intro s t hps hst htq hinv hs _
    have : Fact (1 ≤ s) := ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans hps⟩
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ((Fact.out : (1 : ℝ≥0∞) ≤ s).trans hst)).ne'
    have hn0 : (finrank ℝ E : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    have hgap := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 ht0, ENNReal.inv_ne_top.2 hn0⟩) hinv
    have hstep' := hstep t (hps.trans hst) htq
    lift t to ℝ≥0 using ne_top_of_le_ne_top hq_top htq
    lift s to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hst
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 ht0) (ENNReal.inv_ne_top.2 hn0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.coe_toReal,
      ENNReal.coe_toReal, ENNReal.toReal_natCast] at hgap
    exact fun x hx => exists_nhds_value_ae_eq_of_inv_sub_inv_le (by exact_mod_cast hst)
      (by linarith) hs hstep' hx
  · obtain ⟨V, hxV, v, hv⟩ := hu x hx
    obtain ⟨B, hxB, hBV, hBc⟩ := Opens.exists_mem_and_isCompact_closure hxV
    have : IsFiniteMeasure (mu.restrict (B : Set E)) :=
      isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hBc.measure_lt_top).ne
    obtain ⟨w, hw⟩ := exists_value_ae_eq_of_le (subset_closure.trans hBV) ⟨v, hv⟩
    exact ⟨B, hxB, ofExponentLEL hqp (k + 1) w, (value_ofExponentLEL_ae hqp (k + 1) w).trans hw⟩

end TauCeti.Wkp
