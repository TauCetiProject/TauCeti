/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation
import Mathlib.Data.Fin.VecNotation

/-!
# Two-step bounds and degree-two contraction for 2-finite exchange diagrams

On a finite acyclic exchange diagram, source/sink mutations reach every orientation with the same
edge weights (`TauCeti.ExchangeDiagram.exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic`),
and they preserve 2-finiteness. Orienting two incident edges `a - b - c` as a directed path
`a → b → c` therefore lets one mutate at the middle vertex `b`. This file proves:

* **Two-step product bound** (`TauCeti.ExchangeDiagram.IsTwoFinite.mul_weight_le_three_of_not_adj`):
  in a 2-finite diagram, a path `a - b - c` with `a ≠ c` and `a`, `c` non-adjacent satisfies
  `w(a, b) * w(b, c) ≤ 3`, whatever its orientation and with no finiteness assumption on the
  vertex type. This rules out affine `C₂` and adjacent pairs of double or triple edges.
* **Degree-two contraction** (`TauCeti.ExchangeDiagram.IsTwoFinite.exists_contract_degree_two`):
  in an acyclic 2-finite diagram with finitely many vertices, reorienting and mutating at a
  degree-two vertex `v` with neighbours `a, b` produces an acyclic 2-finite diagram on
  `{x // x ≠ v}` in which `{a, b}` has weight `w(a, v) * w(v, b)`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §§7 and 9.
-/

public section

namespace TauCeti.ExchangeDiagram

variable {K : Type*} [DecidableEq K]

/-- In a finite acyclic 2-finite diagram, two incident edges `a - b - c` with `a ≠ c` can be
oriented as the directed path `a → b → c` without changing 2-finiteness, the graph, or the
weights. -/
private theorem IsTwoFinite.exists_edge_edge_of_isAcyclic [Finite K] {Γ : ExchangeDiagram K}
    (hΓ : Γ.IsTwoFinite) (hacyc : Γ.graph.IsAcyclic) {a b c : K} (hab : Γ.graph.Adj a b)
    (hbc : Γ.graph.Adj b c) (hac : a ≠ c) :
    ∃ Γ₁ : ExchangeDiagram K, Γ₁.IsTwoFinite ∧ Γ₁.graph = Γ.graph ∧
      (∀ i j, Γ₁.weight i j = Γ.weight i j) ∧ Γ₁.edge a b ∧ Γ₁.edge b c := by
  let Γ₁ := (Γ.reorientEdge a b).reorientEdge b c
  have hw : ∀ i j, Γ.weight i j = Γ₁.weight i j := fun i j ↦ by simp [Γ₁]
  obtain ⟨w, -, hmut⟩ := exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic hacyc hw
  refine ⟨Γ₁, hmut ▸ hΓ.mutationWord w, by simp [Γ₁], fun i j ↦ (hw i j).symm, ?_, ?_⟩
  · rw [edge_def, reorientEdge_entry_of_ne]
    · exact (edge_def _ a b).mp (Γ.reorientEdge_edge hab)
    · rintro ⟨_, h2⟩; exact Γ.graph.ne_of_adj hbc h2
    · rintro ⟨h1, _⟩; exact hac h1
  · exact reorientEdge_edge _ (by rwa [reorientEdge_graph])

/-- **Two-step product bound.** In a 2-finite exchange diagram, two edges `a - b - c` with distinct
ends `a ≠ c` that are not adjacent satisfy `w(a, b) * w(b, c) ≤ 3`, whatever their orientation. -/
theorem IsTwoFinite.mul_weight_le_three_of_not_adj {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite)
    {a b c : K} (hab : Γ.graph.Adj a b) (hbc : Γ.graph.Adj b c) (hac : a ≠ c)
    (hnac : ¬Γ.graph.Adj a c) : Γ.weight a b * Γ.weight b c ≤ 3 := by
  have hnca : ¬Γ.graph.Adj c a := fun h ↦ hnac h.symm
  let f : Fin 3 → K := ![a, b, c]
  have hf : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp_all [f, hab.ne, hbc.ne, hab.ne.symm, hbc.ne.symm, hac.symm]
  have hadj (x y : Fin 3) : (Γ.subdiagram f).graph.Adj x y ↔ Γ.graph.Adj (f x) (f y) := by
    rw [subdiagram_graph, SimpleGraph.comap_adj]
  have hacyc : (Γ.subdiagram f).graph.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq id fun v u w hvu hvw huv hwv ↦ ?_
    rw [hadj] at hvu hvw
    fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all [f]
  obtain ⟨Γ₁, hΓ₁, hgr, hw, h01, h12⟩ := (hΓ.subdiagram hf).exists_edge_edge_of_isAcyclic hacyc
    (a := 0) (b := 1) (c := 2) ((hadj 0 1).mpr hab) ((hadj 1 2).mpr hbc) (by decide)
  have hle := hΓ₁.mul_weight_le_three_of_edge_edge_not_adj h01 h12
    (by rw [hgr, hadj]; exact hnac)
  rw [hw, hw, subdiagram_weight, subdiagram_weight] at hle
  exact hle

/-- The weights of the diagram obtained by mutating a reoriented degree-two vertex `v` and
deleting it. -/
private theorem weight_contract_degree_two {Γ Γ₁ : ExchangeDiagram K} {v a b : K}
    (hnb : ∀ x, Γ.graph.Adj v x ↔ x = a ∨ x = b) (hw : ∀ i j, Γ₁.weight i j = Γ.weight i j)
    (hgr : Γ₁.graph = Γ.graph) (hav : Γ₁.edge a v) (hvb : Γ₁.edge v b)
    (hab0 : Γ₁.entry a b = 0) (x y : {x : K // x ≠ v}) :
    ((Γ₁.mutation v).subdiagram (Subtype.val : {x : K // x ≠ v} → K)).weight x y =
      if (x.val = a ∧ y.val = b) ∨ (x.val = b ∧ y.val = a) then Γ.weight a v * Γ.weight v b
      else Γ.weight x.val y.val := by
  rw [subdiagram_weight]
  split_ifs with hxy
  · have hmut_ab : (Γ₁.mutation v).weight a b = Γ.weight a v * Γ.weight v b := by
      rw [weight_def, Γ₁.mutation_entry_of_edge_edge hav hvb, hab0, zero_add, mul_pow,
        ← weight_def, ← weight_def, hw a v, hw v b]
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy, hmut_ab]
    · rw [hx, hy, weight_symm, hmut_ab]
  · rcases eq_or_ne x y with rfl | hxy_ne
    · simp
    · rw [weight_def, Γ₁.mutation_entry_of_eq_zero x.property y.property ?_,
        ← weight_def, hw x.val y.val]
      by_contra hne
      push Not at hne
      have hx_adj : Γ.graph.Adj v x.val :=
        hgr ▸ (Γ₁.graph_adj v x.val).mpr ((Γ₁.entry_eq_zero_iff _ _).not.mp hne.1)
      have hy_adj : Γ.graph.Adj v y.val := hgr ▸ (Γ₁.graph_adj v y.val).mpr hne.2
      rcases (hnb x.val).mp hx_adj with hx' | hx' <;>
        rcases (hnb y.val).mp hy_adj with hy' | hy'
      · exact hxy_ne (Subtype.ext (hx'.trans hy'.symm))
      · exact hxy (Or.inl ⟨hx', hy'⟩)
      · exact hxy (Or.inr ⟨hx', hy'⟩)
      · exact hxy_ne (Subtype.ext (hx'.trans hy'.symm))

/-- **Degree-two contraction.** Contracting a degree-two vertex `v` (with neighbours `a ≠ b`) in an
acyclic 2-finite exchange diagram with finitely many vertices yields an acyclic 2-finite diagram on
`{x : K // x ≠ v}` in which the weight between `a` and `b` is `w(a, v) * w(v, b)` and all other
weights are unchanged. -/
theorem IsTwoFinite.exists_contract_degree_two [Finite K]
    {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite) (hacyc : Γ.graph.IsAcyclic)
    {v a b : K} (hab : a ≠ b) (hnb : ∀ x, Γ.graph.Adj v x ↔ x = a ∨ x = b) :
    ∃ Γ' : ExchangeDiagram {x : K // x ≠ v}, Γ'.IsTwoFinite ∧ Γ'.graph.IsAcyclic ∧
      ∀ x y : {x : K // x ≠ v}, Γ'.weight x y =
        if (x.val = a ∧ y.val = b) ∨ (x.val = b ∧ y.val = a) then Γ.weight a v * Γ.weight v b
        else Γ.weight x.val y.val := by
  have hav_adj : Γ.graph.Adj a v := ((hnb a).mpr (Or.inl rfl)).symm
  have hvb_adj : Γ.graph.Adj v b := (hnb b).mpr (Or.inr rfl)
  obtain ⟨Γ₁, hΓ₁, hgr, hw, hav, hvb⟩ :=
    hΓ.exists_edge_edge_of_isAcyclic hacyc hav_adj hvb_adj hab
  have hab0 : Γ₁.entry a b = 0 := not_ne_iff.mp ((Γ₁.graph_adj a b).not.mp
    (hgr ▸ hacyc.not_adj_of_adj_of_adj hav_adj hvb_adj))
  have hw' := weight_contract_degree_two hnb hw hgr hav hvb hab0
  refine ⟨_, (hΓ₁.mutation v).subdiagram Subtype.val_injective, ?_, hw'⟩
  suffices hgr' : ((Γ₁.mutation v).subdiagram (Subtype.val : {x : K // x ≠ v} → K)).graph =
      Γ.graph.contract a v by
    rw [hgr']
    exact SimpleGraph.isAcyclic_contract_degree_two hacyc hab hnb
  ext x y
  rw [graph_adj_iff_weight_pos, hw' x y, SimpleGraph.contract_adj, hnb, hnb,
    ← Subtype.coe_ne_coe]
  split_ifs with hxy
  · have hwpos : 0 < Γ.weight a v * Γ.weight v b :=
      mul_pos ((Γ.graph_adj_iff_weight_pos a v).mp hav_adj)
        ((Γ.graph_adj_iff_weight_pos v b).mp hvb_adj)
    refine iff_of_true hwpos ⟨?_, by tauto⟩
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] <;> [exact hab; exact hab.symm]
  · rw [← Γ.graph_adj_iff_weight_pos]
    refine ⟨fun h ↦ ⟨h.ne, Or.inl h⟩, ?_⟩
    rintro ⟨hne, h | ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩⟩
    exacts [h, absurd (hx.trans hy.symm) hne, absurd (Or.inl ⟨hx, hy⟩) hxy,
      absurd (hx.trans hy.symm) hne, absurd (Or.inr ⟨hx, hy⟩) hxy]

end TauCeti.ExchangeDiagram
