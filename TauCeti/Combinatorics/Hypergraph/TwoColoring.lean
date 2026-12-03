/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.UniformOn
import TauCeti.Probability.LovaszLocalLemma.VariableModel

/-!
# Two-colourings of hypergraphs with few overlapping edges

A finite hypergraph `H : Finset (Finset V)` has *property B* when some two-colouring
`c : V → Bool` of its vertices leaves no edge monochromatic, that is, takes both values on every
edge. This file proves the classical sufficient condition of Erdős and Lovász: if every edge has
at least `k` vertices and meets at most `d` other edges, and `e · (d + 1) · 2 ≤ 2 ^ k`, then `H`
has property B. In particular every hypergraph whose edges have exactly `k ≥ 9` vertices and whose
vertices each lie in at most `k` edges has property B.

The proof is probabilistic: colour the vertices by independent fair coins. The event that an edge
with `m` vertices is monochromatic has probability at most `2 · 2⁻ᵐ` and is determined by the
coins on that edge, so the variable-sharing digraph of the edges is a dependency digraph for these
events, and the symmetric Lovász local lemma shows that with positive probability no edge is
monochromatic. The coins are indexed by all of `V`, through the product measure
`MeasureTheory.Measure.infinitePi`, so `V` need not be finite.

## Main results

* `TauCeti.exists_two_coloring_of_card_nbhd_le`: property B for hypergraphs whose edges have at
  least `k` vertices and meet at most `d` other edges, when `e · (d + 1) · 2 ≤ 2 ^ k`.
* `TauCeti.exists_two_coloring_of_card_edges_le`: property B for hypergraphs whose edges have
  exactly `k ≥ 9` vertices and whose vertices lie in at most `k` edges.

## References

* P. Erdős and L. Lovász, *Problems and results on 3-chromatic hypergraphs and some related
  questions*, in Infinite and Finite Sets, Colloq. Math. Soc. János Bolyai 10 (1975).
* Yufei Zhao, *Probabilistic Methods in Combinatorics*, MIT 18.226 lecture notes (2022),
  Theorem 6.2.1 and Corollary 6.2.2.
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability

namespace TauCeti

variable {V : Type*}

/-- Under independent fair coins on `V`, the event that the coins are constant on a finite set
`e` of vertices has probability at most `2 · 2⁻¹ ^ #e`. -/
private lemma infinitePi_setOf_forall_eq_le (e : Finset V) :
    Measure.infinitePi (fun _ : V => uniformOn (Set.univ : Set Bool))
        {ω | ∃ b, ∀ v ∈ e, ω v = b} ≤ 2 * 2⁻¹ ^ #e := by
  have hset : {ω : V → Bool | ∃ b, ∀ v ∈ e, ω v = b} =
      ⋃ b : Bool, (e : Set V).pi fun _ => {b} := by
    ext ω
    simp [Set.mem_pi]
  have hpi (b : Bool) : Measure.infinitePi (fun _ : V => uniformOn (Set.univ : Set Bool))
      ((e : Set V).pi fun _ => {b}) = 2⁻¹ ^ #e := by
    rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton b, prod_const, uniformOn_univ,
      Measure.count_singleton]
    simp
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  rw [Fintype.sum_bool, hpi, hpi, two_mul]

variable [DecidableEq V] {H : Finset (Finset V)} {k d : ℕ}

/-- **Property B under a local condition** (Erdős–Lovász). If every edge of a finite hypergraph
`H` has at least `k` vertices, every edge meets at most `d` other edges of `H`, and
`e · (d + 1) · 2 ≤ 2 ^ k`, then some two-colouring of the vertices takes both values on every
edge. -/
theorem exists_two_coloring_of_card_nbhd_le (hk : ∀ e ∈ H, k ≤ #e)
    (hd : ∀ e ∈ H, #{f ∈ H | f ≠ e ∧ ¬Disjoint e f} ≤ d)
    (h : Real.exp 1 * (d + 1) * 2 ≤ 2 ^ k) :
    ∃ c : V → Bool, ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  -- Colour the vertices by independent fair coins; the event of an edge is that it is
  -- monochromatic, and it is determined by the coins on the edge.
  let μ := Measure.infinitePi (fun _ : V => uniformOn (Set.univ : Set Bool))
  let A : H → Set (V → Bool) := fun e => {ω | ∃ b, ∀ v ∈ (e : Finset V), ω v = b}
  have hA (e : H) :
      MeasurableSet[blockSigma (fun v (ω : V → Bool) => ω v) ((e : Finset V) : Set V)] (A e) := by
    have hA' : A e = ⋃ b : Bool, ⋂ v ∈ (e : Finset V), (fun ω : V → Bool => ω v) ⁻¹' {b} := by
      ext ω
      simp [A]
    rw [hA']
    exact .iUnion fun b => Finset.measurableSet_biInter _ fun v hv =>
      measurable_blockSigma_of_mem (Z := fun v (ω : V → Bool) => ω v) (by simpa using hv)
        (measurableSet_singleton b)
  have hΓ : IsDependencyDigraph μ A (dependencyNbhd fun e : H => (e : Finset V)) :=
    isDependencyDigraph_dependencyNbhd_infinitePi hA
  -- Each edge has at most `d` neighbours in the variable-sharing digraph.
  have hcard (e : H) : #(dependencyNbhd (fun e : H => (e : Finset V)) e) ≤ d := by
    refine le_trans (card_le_card_of_injOn Subtype.val (fun f hf => ?_)
      Subtype.val_injective.injOn) (hd e e.property)
    have hf := mem_dependencyNbhd.1 (mem_coe.1 hf)
    rw [coe_filter]
    exact ⟨f.property, fun hfe => hf.1 (Subtype.ext hfe), hf.2⟩
  -- Each edge is monochromatic with probability at most `2 · 2⁻¹ ^ k`.
  have hp (e : H) : μ.real (A e) ≤ 2 * 2⁻¹ ^ k := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp)))
      (infinitePi_setOf_forall_eq_le (e : Finset V))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at hle
    refine (measureReal_def _ _ ▸ hle).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hk e e.property)) (by norm_num)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hpos := measure_iInter_compl_pos_of_isDependencyDigraph
    (fun e => blockSigma_le _ (fun v _ => measurable_pi_apply v) _ (hA e)) hΓ hcard hp (by
      calc Real.exp 1 * (2 * 2⁻¹ ^ k) * (d + 1) = Real.exp 1 * (d + 1) * 2 / 2 ^ k := by
            rw [inv_pow]
            field_simp
        _ ≤ 1 := div_le_one_of_le₀ h h2k.le)
  obtain ⟨c, hc⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨c, fun e he => ?_⟩
  have hce : c ∉ A ⟨e, he⟩ := by simpa using Set.mem_iInter.1 hc ⟨e, he⟩
  rcases e.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact (hce ⟨true, by simp⟩).elim
  · by_contra! hmono
    exact hce ⟨c u, fun v hv => (hmono u hu v hv).symm⟩

/-- Numerical step for regular hypergraphs: `(k (k - 1) + 1) · 6 ≤ 2 ^ k` for `k ≥ 9`. -/
private lemma mul_sub_one_add_one_mul_six_le_two_pow (hk : 9 ≤ k) :
    (k * (k - 1) + 1) * 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.add_sub_cancel, pow_succ] at ih ⊢
    rw [show 9 + m - 1 = 8 + m by omega] at ih
    nlinarith

/-- **Property B for regular hypergraphs.** If every edge of a finite hypergraph `H` has exactly
`k ≥ 9` vertices and every vertex lies in at most `k` edges of `H`, then some two-colouring of the
vertices takes both values on every edge. -/
theorem exists_two_coloring_of_card_edges_le (hk9 : 9 ≤ k) (hk : ∀ e ∈ H, #e = k)
    (hdeg : ∀ v, #{e ∈ H | v ∈ e} ≤ k) :
    ∃ c : V → Bool, ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  refine exists_two_coloring_of_card_nbhd_le (k := k) (d := k * (k - 1))
    (fun e he => (hk e he).ge) (fun e he => ?_) ?_
  · -- An edge meets at most `k - 1` other edges through each of its `k` vertices.
    calc #{f ∈ H | f ≠ e ∧ ¬Disjoint e f}
        ≤ #(e.biUnion fun v => {f ∈ H | v ∈ f}.erase e) := by
          refine card_le_card fun f hf => ?_
          obtain ⟨hfH, hfe, hef⟩ := mem_filter.1 hf
          obtain ⟨v, hve, hvf⟩ := not_disjoint_iff.1 hef
          exact mem_biUnion.2 ⟨v, hve, mem_erase.2 ⟨hfe, mem_filter.2 ⟨hfH, hvf⟩⟩⟩
      _ ≤ #e * (k - 1) := card_biUnion_le_card_mul _ _ _ fun v hv => by
          rw [card_erase_of_mem (mem_filter.2 ⟨he, hv⟩)]
          exact Nat.sub_le_sub_right (hdeg v) 1
      _ = k * (k - 1) := by rw [hk e he]
  · have hn := mul_sub_one_add_one_mul_six_le_two_pow hk9
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hN : (0 : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) + 1 := by positivity
    have hn' : (((k * (k - 1) : ℕ) : ℝ) + 1) * 6 ≤ 2 ^ k := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right he.le hN]

end TauCeti
