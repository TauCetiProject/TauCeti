/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation
public import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Algebra.Order.Ring.PosPart.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine tree obstructions for 2-finite acyclic exchange diagrams

Any acyclic 2-finite exchange diagram with integer edge weights cannot contain an extended Dynkin
diagram as a subdiagram. This file proves:

* **Two-step product bound** (`IsTwoFinite.mul_weight_le_three_of_isAcyclic`):
  consecutive edges `a - b - c` in an acyclic 2-finite diagram satisfy `w(a,b) * w(b,c) ≤ 3`,
  ruling out affine `C₂` and double/triple-edge pairs.
* **Degree-two contraction** (`TauCeti.ExchangeDiagram.IsTwoFinite.exists_contract_degree_two`):
  reorienting and mutating at a degree-two vertex `v` with neighbors `a, b` in an acyclic
  2-finite diagram produces an acyclic 2-finite diagram on `{x // x ≠ v}` where `{a, b}` gets
  weight `w(a,v) * w(v,b)`.
* **Fixed affine tree obstructions**: affine `G₂`, `B₃`, `F₄`, `D₄`, `D₅`, `E₆`, `E₇`, `E₈` are
  not 2-finite, certified via a fast list-of-lists mutation evaluator.
* **Infinite affine tree families**: double-edge paths (affine `Cₙ`), forked double-edge paths
  (affine `Bₙ` / `A⁽²⁾₂ₙ₋₁`), and double-fork paths (affine `Dₙ`) are not 2-finite, proved by
  induction using degree-two contraction.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §§7 and 9.
-/

public section

open Matrix

namespace TauCeti.ExchangeDiagram

/-! ### Degree-two contraction on acyclic 2-finite diagrams -/

section DegreeTwoContraction

variable {K : Type*}

/-- If `a → b → c` is a directed 2-step path with `a` and `c` non-adjacent in a 2-finite diagram,
then `w(a, b) * w(b, c) ≤ 3`. -/
theorem IsTwoFinite.mul_weight_le_three_of_edge_edge_not_adj [DecidableEq K]
    {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite) {a b c : K}
    (hab : Γ.edge a b) (hbc : Γ.edge b c) (hnac : ¬Γ.graph.Adj a c) :
    Γ.weight a b * Γ.weight b c ≤ 3 := by
  have h0 : Γ.entry a c = 0 := not_ne_iff.mp ((Γ.graph_adj a c).not.mp hnac)
  have hmut : (Γ.mutation b).entry a c = Γ.entry a b * Γ.entry b c := by
    rw [Γ.mutation_entry_of_edge_edge hab hbc, h0, zero_add]
  have hw := (hΓ.mutation b).weight_le_three a c
  rw [weight_def, hmut, mul_pow, ← weight_def, ← weight_def] at hw
  exact hw

/-- Reorient the edge between `u` and `v` to point `u → v` without changing any edge weight. -/
private noncomputable def reorientEdge [DecidableEq K] (Γ : ExchangeDiagram K) (u v : K) :
    ExchangeDiagram K where
  entry := Matrix.of fun i j ↦
    if i = u ∧ j = v then |Γ.entry i j|
    else if i = v ∧ j = u then -|Γ.entry i j|
    else Γ.entry i j
  skew i j := by
    dsimp only [Matrix.of_apply]
    by_cases h1 : j = u ∧ i = v
    · rcases h1 with ⟨rfl, rfl⟩
      by_cases huv : j = i
      · subst huv; simp
      · simp [huv, Ne.symm huv, Γ.skew i j]
    · by_cases h2 : j = v ∧ i = u
      · rcases h2 with ⟨rfl, rfl⟩
        simp [h1, Γ.skew i j]
      · have h3 : ¬(i = u ∧ j = v) := fun ⟨hi, hj⟩ ↦ h2 ⟨hj, hi⟩
        have h4 : ¬(i = v ∧ j = u) := fun ⟨hi, hj⟩ ↦ h1 ⟨hj, hi⟩
        simp [h1, h2, h3, h4, Γ.skew i j]

private theorem reorientEdge_weight [DecidableEq K] (Γ : ExchangeDiagram K) (u v i j : K) :
    (reorientEdge Γ u v).weight i j = Γ.weight i j := by
  rw [weight_def, weight_def]
  dsimp [reorientEdge]
  split_ifs <;> simp [sq_abs]

private theorem reorientEdge_entry_of_ne [DecidableEq K] (Γ : ExchangeDiagram K) {u v i j : K}
    (h1 : ¬(i = u ∧ j = v)) (h2 : ¬(i = v ∧ j = u)) :
    (reorientEdge Γ u v).entry i j = Γ.entry i j := by
  dsimp [reorientEdge]
  simp [h1, h2]

private theorem reorientEdge_edge [DecidableEq K] (Γ : ExchangeDiagram K) {u v : K}
    (h : Γ.graph.Adj u v) : (reorientEdge Γ u v).edge u v := by
  rw [edge_def]
  dsimp [reorientEdge]
  simp only [true_and, ↓reduceIte]
  exact abs_pos.mpr ((Γ.graph_adj u v).mp h)

private theorem isAcyclic_not_adj_third {G : SimpleGraph K} (hacyc : G.IsAcyclic)
    {a b c : K} (hab : G.Adj a b) (hbc : G.Adj b c) : ¬G.Adj a c := by
  intro hac
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hac.symm .nil))
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : a ≠ c := G.ne_of_adj hac
  have hp : p.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · simp [SimpleGraph.Walk.isPath_def, h1.symm, h2, h3.symm]
    · simp [h1, h2, h3]
  exact hacyc p hp

/-- In an acyclic 2-finite exchange diagram, any two edges incident to a common vertex satisfy
`w(a, b) * w(b, c) ≤ 3`. -/
theorem IsTwoFinite.mul_weight_le_three_of_isAcyclic [Finite K] [DecidableEq K]
    {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite) (hacyc : Γ.graph.IsAcyclic)
    {a b c : K} (hab : Γ.graph.Adj a b) (hbc : Γ.graph.Adj b c) (hac : a ≠ c) :
    Γ.weight a b * Γ.weight b c ≤ 3 := by
  let Γ₁ := (Γ.reorientEdge a b).reorientEdge b c
  have hw1 : ∀ i j, Γ.weight i j = Γ₁.weight i j := fun i j ↦
    ((reorientEdge_weight _ b c i j).trans (reorientEdge_weight Γ a b i j)).symm
  obtain ⟨w, hw, hmut⟩ := exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic hacyc hw1
  have hΓ₁ : Γ₁.IsTwoFinite := hmut ▸ hΓ.mutationWord w
  have hgr₁ : Γ₁.graph = Γ.graph := by
    rw [← hmut, Γ.mutationWord_graph_of_isSourceOrSinkWord hw]
  have hab₁ : Γ₁.edge a b := by
    rw [edge_def, reorientEdge_entry_of_ne]
    · exact (edge_def _ a b).mp (reorientEdge_edge Γ hab)
    · rintro ⟨_, h2⟩; exact Γ.graph.ne_of_adj hbc h2
    · rintro ⟨h1, _⟩; exact hac h1
  have hbc₁ : Γ₁.edge b c := reorientEdge_edge _ (by
    rw [graph_adj_iff_weight_pos, reorientEdge_weight]
    exact (Γ.graph_adj_iff_weight_pos b c).mp hbc)
  have hle := hΓ₁.mul_weight_le_three_of_edge_edge_not_adj hab₁ hbc₁
    (hgr₁ ▸ isAcyclic_not_adj_third hacyc hab hbc)
  rwa [← hw1 a b, ← hw1 b c] at hle

/-- Contracting a degree-two vertex in an acyclic graph preserves acyclicity. -/
private theorem isAcyclic_contract_degree_two {G : SimpleGraph K}
    (hacyc : G.IsAcyclic) {v a b : K} (hab : a ≠ b) (hnb : ∀ x, G.Adj v x ↔ x = a ∨ x = b)
    {G' : SimpleGraph {x : K // x ≠ v}}
    (hG' : ∀ x y : {x : K // x ≠ v}, G'.Adj x y ↔
      (x.val = a ∧ y.val = b) ∨ (x.val = b ∧ y.val = a) ∨ G.Adj x.val y.val) :
    G'.IsAcyclic := by
  classical
  have ha : a ≠ v := fun h ↦ (G.ne_of_adj ((hnb a).mpr (Or.inl rfl))) h.symm
  have hb : b ≠ v := fun h ↦ (G.ne_of_adj ((hnb b).mpr (Or.inr rfl))) h.symm
  let a' : {x : K // x ≠ v} := ⟨a, ha⟩
  let b' : {x : K // x ≠ v} := ⟨b, hb⟩
  let H : SimpleGraph {x : K // x ≠ v} := G.comap Subtype.val
  have hH_acyc : H.IsAcyclic := hacyc.of_comap ⟨Subtype.val, Subtype.val_injective⟩
  have hnot_reach : ¬H.Reachable a' b' := by
    rintro ⟨p⟩
    let q : G.Walk a b := p.map ⟨Subtype.val, fun h ↦ h⟩
    have hv_not : v ∉ q.support := by
      intro hv
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
      obtain ⟨x, -, hx⟩ := hv
      exact x.property hx
    let q₀ : G.Walk a b :=
      .cons ((hnb a).mpr (Or.inl rfl)).symm (.cons ((hnb b).mpr (Or.inr rfl)) .nil)
    have hq₀ : q₀.IsPath := by
      simp [q₀, SimpleGraph.Walk.isPath_def, ha, hb.symm, hab]
    have heq : q.toPath = ⟨q₀, hq₀⟩ := (hacyc.subsingleton_path _ _).elim _ _
    have hv₀ : v ∈ q₀.support := by simp [q₀]
    rw [← congrArg (fun r : G.Path a b ↦ (r : G.Walk a b).support) heq] at hv₀
    exact hv_not (SimpleGraph.Walk.support_toPath_subset_support q hv₀)
  have hsup : G' ≤ H ⊔ SimpleGraph.edge a' b' := by
    intro x y hxy
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    rcases (hG' x y).mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | hxy'
    · have hx' : x = a' := Subtype.ext hx
      have hy' : y = b' := Subtype.ext hy
      subst hx' hy'
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ne_of_apply_ne Subtype.val hab⟩
    · have hx' : x = b' := Subtype.ext hx
      have hy' : y = a' := Subtype.ext hy
      subst hx' hy'
      exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, ne_of_apply_ne Subtype.val hab.symm⟩
    · exact Or.inl hxy'
  exact (hH_acyc.sup_edge_of_not_reachable hnot_reach).anti hsup

private theorem weight_contract_degree_two [DecidableEq K]
    {Γ Γ₁ : ExchangeDiagram K} {v a b : K}
    (hnb : ∀ x, Γ.graph.Adj v x ↔ x = a ∨ x = b) (hw1 : ∀ i j, Γ.weight i j = Γ₁.weight i j)
    (hgr₁ : Γ₁.graph = Γ.graph) (hav₁ : Γ₁.edge a v) (hvb₁ : Γ₁.edge v b)
    (hab0 : Γ₁.entry a b = 0) (x y : {x : K // x ≠ v}) :
    ((Γ₁.mutation v).subdiagram (Subtype.val : {x : K // x ≠ v} → K)).weight x y =
      if (x.val = a ∧ y.val = b) ∨ (x.val = b ∧ y.val = a) then Γ.weight a v * Γ.weight v b
      else Γ.weight x.val y.val := by
  rw [subdiagram_weight]
  split_ifs with hxy
  · have hmut_ab : (Γ₁.mutation v).weight a b = Γ.weight a v * Γ.weight v b := by
      rw [weight_def, Γ₁.mutation_entry_of_edge_edge hav₁ hvb₁, hab0, zero_add, mul_pow,
        ← weight_def, ← weight_def, ← hw1 a v, ← hw1 v b]
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy, hmut_ab]
    · rw [hx, hy, weight_symm, hmut_ab]
  · rcases eq_or_ne x y with rfl | hxy_ne
    · simp
    · rw [weight_def, Γ₁.mutation_entry_of_eq_zero x.property y.property ?_,
        ← weight_def, ← hw1 x.val y.val]
      by_contra hne
      push Not at hne
      have hx_adj : Γ.graph.Adj v x.val :=
        (hgr₁ ▸ (Γ₁.graph_adj v x.val).mpr ((Γ₁.entry_eq_zero_iff _ _).not.mp hne.1))
      have hy_adj : Γ.graph.Adj v y.val :=
        (hgr₁ ▸ (Γ₁.graph_adj v y.val).mpr hne.2)
      rcases (hnb x.val).mp hx_adj with hx' | hx' <;>
        rcases (hnb y.val).mp hy_adj with hy' | hy'
      · exact hxy_ne (Subtype.ext (hx'.trans hy'.symm))
      · exact hxy (Or.inl ⟨hx', hy'⟩)
      · exact hxy (Or.inr ⟨hx', hy'⟩)
      · exact hxy_ne (Subtype.ext (hx'.trans hy'.symm))

/-- Contracting a degree-two vertex `v` (with neighbors `a ≠ b`) in an acyclic 2-finite exchange
diagram yields an acyclic 2-finite diagram on `{x : K // x ≠ v}` in which the weight between `a`
and `b` is `w(a, v) * w(v, b)` and all other weights are unchanged. -/
theorem IsTwoFinite.exists_contract_degree_two [Finite K] [DecidableEq K]
    {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite) (hacyc : Γ.graph.IsAcyclic)
    {v a b : K} (hab : a ≠ b) (hnb : ∀ x, Γ.graph.Adj v x ↔ x = a ∨ x = b) :
    ∃ Γ' : ExchangeDiagram {x : K // x ≠ v}, Γ'.IsTwoFinite ∧ Γ'.graph.IsAcyclic ∧
      ∀ x y : {x : K // x ≠ v}, Γ'.weight x y =
        if (x.val = a ∧ y.val = b) ∨ (x.val = b ∧ y.val = a) then Γ.weight a v * Γ.weight v b
        else Γ.weight x.val y.val := by
  have hav_adj : Γ.graph.Adj a v := ((hnb a).mpr (Or.inl rfl)).symm
  have hvb_adj : Γ.graph.Adj v b := (hnb b).mpr (Or.inr rfl)
  let Γ₁ := (Γ.reorientEdge a v).reorientEdge v b
  have hw1 : ∀ i j, Γ.weight i j = Γ₁.weight i j := fun i j ↦
    ((reorientEdge_weight _ v b i j).trans (reorientEdge_weight Γ a v i j)).symm
  obtain ⟨w, hw, hmut⟩ := exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic hacyc hw1
  have hΓ₁ : Γ₁.IsTwoFinite := hmut ▸ hΓ.mutationWord w
  have hgr₁ : Γ₁.graph = Γ.graph := by
    rw [← hmut, Γ.mutationWord_graph_of_isSourceOrSinkWord hw]
  have hav₁ : Γ₁.edge a v := by
    rw [edge_def, reorientEdge_entry_of_ne]
    · exact (edge_def _ a v).mp (reorientEdge_edge Γ hav_adj)
    · rintro ⟨h1, _⟩; exact Γ.graph.ne_of_adj hav_adj h1
    · rintro ⟨h1, _⟩; exact hab h1
  have hvb₁ : Γ₁.edge v b := reorientEdge_edge _ (by
    rw [graph_adj_iff_weight_pos, reorientEdge_weight]
    exact (Γ.graph_adj_iff_weight_pos v b).mp hvb_adj)
  have hab0 : Γ₁.entry a b = 0 := not_ne_iff.mp ((Γ₁.graph_adj a b).not.mp
    (hgr₁ ▸ isAcyclic_not_adj_third hacyc hav_adj hvb_adj))
  let Γ' := (Γ₁.mutation v).subdiagram (Subtype.val : {x : K // x ≠ v} → K)
  have hw' := weight_contract_degree_two hnb hw1 hgr₁ hav₁ hvb₁ hab0
  refine ⟨Γ', (hΓ₁.mutation v).subdiagram Subtype.val_injective, ?_, hw'⟩
  refine isAcyclic_contract_degree_two hacyc hab hnb fun x y ↦ ?_
  rw [graph_adj_iff_weight_pos, hw' x y]
  split_ifs with hxy
  · have hwpos : 0 < Γ.weight a v * Γ.weight v b :=
      mul_pos ((Γ.graph_adj_iff_weight_pos a v).mp hav_adj)
        ((Γ.graph_adj_iff_weight_pos v b).mp hvb_adj)
    exact iff_of_true hwpos (by tauto)
  · rw [← Γ.graph_adj_iff_weight_pos]
    tauto

end DegreeTwoContraction

/-! ### Fast list-based concrete mutation checker and fixed affine tree obstructions -/

section FixedAffineTrees

private def getEntry (M : List (List ℤ)) (i j : ℕ) : ℤ :=
  (M.getD i []).getD j 0

private def mutateList (n : ℕ) (M : List (List ℤ)) (k : ℕ) : List (List ℤ) :=
  (List.range n).map fun i ↦ (List.range n).map fun j ↦
    if i = k ∨ j = k then -getEntry M i j
    else getEntry M i j + max (getEntry M i k) 0 * max (getEntry M k j) 0 -
      max (-getEntry M i k) 0 * max (-getEntry M k j) 0

private def mutateListWord (n : ℕ) (M : List (List ℤ)) (w : List (Fin n)) : List (List ℤ) :=
  w.foldl (fun A k ↦ mutateList n A k.val) M

private theorem getEntry_mutateList {n : ℕ} (M : List (List ℤ)) (k : ℕ) (i j : Fin n) :
    getEntry (mutateList n M k) i.val j.val =
      if i.val = k ∨ j.val = k then -getEntry M i.val j.val
      else getEntry M i.val j.val + max (getEntry M i.val k) 0 * max (getEntry M k j.val) 0 -
        max (-getEntry M i.val k) 0 * max (-getEntry M k j.val) 0 := by
  simp [getEntry, mutateList, List.getD_eq_getElem?_getD, i.isLt, j.isLt]

private theorem matrixMutationWord_eq_getEntry_mutateListWord {n : ℕ} :
    ∀ (w : List (Fin n)) (B : Matrix (Fin n) (Fin n) ℤ) (M : List (List ℤ)),
      (∀ i j : Fin n, B i j = getEntry M i.val j.val) →
      ∀ i j : Fin n,
        matrixMutationWord (Function.Embedding.refl (Fin n)) B w i j =
          getEntry (mutateListWord n M w) i.val j.val
  | [], B, M, h, i, j => by simpa [matrixMutationWord_nil, mutateListWord] using h i j
  | k :: w, B, M, h, i, j => by
    rw [matrixMutationWord_cons, mutateListWord, List.foldl_cons]
    refine matrixMutationWord_eq_getEntry_mutateListWord w _ (mutateList n M k.val)
      (fun a b ↦ ?_) i j
    rw [matrixMutation_apply, getEntry_mutateList]
    simp only [Function.Embedding.refl_apply, Fin.ext_iff, h, posPart_def, negPart_def]

private def listMatrix (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ getEntry M i.val j.val

private theorem not_isTwoFinite_of_listMatrix {n : ℕ} (M : List (List ℤ)) (s : Fin n → ℤ)
    (hs : (listMatrix n M).IsSkewSymmetrizer s)
    (hacyc : ∀ v u w : Fin n, getEntry M v.val u.val ≠ 0 → getEntry M v.val w.val ≠ 0 →
      u ≤ v → w ≤ v → u = w)
    (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (hgt : 3 < |getEntry (mutateListWord n M w) i.val j.val *
      getEntry (mutateListWord n M w) j.val i.val|)
    {Γ : ExchangeDiagram (Fin n)} (hw : ∀ a b, Γ.weight a b = hs.diagram.weight a b) :
    ¬Γ.IsTwoFinite := by
  intro hΓ
  have hacycD : hs.diagram.graph.IsAcyclic := by
    rw [hs.diagram_graph]
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq id fun v u w hvu hvw huv hwv ↦ ?_
    rw [← hs.diagram_graph] at hvu hvw
    exact hacyc v u w ((hs.diagram_graph_adj_iff).mp hvu).2
      ((hs.diagram_graph_adj_iff).mp hvw).2 huv hwv
  have hgr : Γ.graph = hs.diagram.graph := by
    ext a b
    rw [graph_adj_iff_weight_pos, hw a b, ← graph_adj_iff_weight_pos]
  obtain ⟨w₀, -, hmut⟩ := exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic (hgr ▸ hacycD) hw
  have h2 : hs.diagram.IsTwoFinite := hmut ▸ hΓ.mutationWord w₀
  have hle := (hs.isTwoFinite_diagram_iff.mp h2) w i j hij
  have heq1 := matrixMutationWord_eq_getEntry_mutateListWord w (listMatrix n M) M
    (fun _ _ ↦ rfl) i j
  have heq2 := matrixMutationWord_eq_getEntry_mutateListWord w (listMatrix n M) M
    (fun _ _ ↦ rfl) j i
  rw [heq1, heq2] at hle
  omega

/-- Edge weights of the affine `G₂` diagram on `Fin 3` (`0 -3- 1 -1- 2`). -/
def affineG2Weight (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 3
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else 0

/-- Evaluation formula for `affineG2Weight`. -/
theorem affineG2Weight_apply (i j : Fin 3) :
    affineG2Weight i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 3
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
      else 0 := (rfl)

private def affineG2List : List (List ℤ) :=
  [[0, 3, 0], [-1, 0, 1], [0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `G₂` is not 2-finite. -/
theorem not_isTwoFinite_affineG2 {Γ : ExchangeDiagram (Fin 3)}
    (hw : ∀ i j, Γ.weight i j = affineG2Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 3 affineG2List).IsSkewSymmetrizer ![1, 3, 3] := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineG2List ![1, 3, 3] hs (by decide) [1, 0]
    (i := 1) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineG2Weight, listMatrix, getEntry, affineG2List]

/-- Edge weights of the affine `B₃` diagram on `Fin 4` (`0 -1- 1`, `1 -1- 2`, `1 -2- 3`). -/
def affineB3Weight (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2
  else 0

/-- Evaluation formula for `affineB3Weight`. -/
theorem affineB3Weight_apply (i j : Fin 4) :
    affineB3Weight i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2
      else 0 := (rfl)

private def affineB3List : List (List ℤ) :=
  [[0, 1, 0, 0], [-1, 0, -1, 2], [0, 1, 0, 0], [0, -1, 0, 0]]

/-- An exchange diagram carrying the edge weights of affine `B₃` is not 2-finite. -/
theorem not_isTwoFinite_affineB3 {Γ : ExchangeDiagram (Fin 4)}
    (hw : ∀ i j, Γ.weight i j = affineB3Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 4 affineB3List).IsSkewSymmetrizer ![1, 1, 1, 2] := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineB3List ![1, 1, 1, 2] hs (by decide) [1, 0, 3]
    (i := 0) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineB3Weight, listMatrix, getEntry, affineB3List]

/-- Edge weights of the affine `F₄` diagram on `Fin 5` (`0 -1- 1 -1- 2 -2- 3 -1- 4`). -/
def affineF4Weight (i j : Fin 5) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
  else 0

/-- Evaluation formula for `affineF4Weight`. -/
theorem affineF4Weight_apply (i j : Fin 5) :
    affineF4Weight i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
          (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
      else 0 := (rfl)

private def affineF4List : List (List ℤ) :=
  [[0, 1, 0, 0, 0], [-1, 0, 1, 0, 0], [0, -1, 0, 2, 0], [0, 0, -1, 0, 1], [0, 0, 0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `F₄` is not 2-finite. -/
theorem not_isTwoFinite_affineF4 {Γ : ExchangeDiagram (Fin 5)}
    (hw : ∀ i j, Γ.weight i j = affineF4Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 5 affineF4List).IsSkewSymmetrizer ![1, 1, 1, 2, 2] := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineF4List ![1, 1, 1, 2, 2] hs (by decide) [2, 3, 1, 2, 4]
    (i := 0) (j := 1) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineF4Weight, listMatrix, getEntry, affineF4List]

/-- Edge weights of the affine `D₄` diagram on `Fin 5` (center `0` joined to `1, 2, 3, 4`). -/
def affineD4Weight (i j : Fin 5) : ℝ :=
  if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0

/-- Evaluation formula for `affineD4Weight`. -/
theorem affineD4Weight_apply (i j : Fin 5) :
    affineD4Weight i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := (rfl)

private def affineD4List : List (List ℤ) :=
  [[0, -1, -1, 1, 1], [1, 0, 0, 0, 0], [1, 0, 0, 0, 0], [-1, 0, 0, 0, 0], [-1, 0, 0, 0, 0]]

/-- An exchange diagram carrying the edge weights of affine `D₄` is not 2-finite. -/
theorem not_isTwoFinite_affineD4 {Γ : ExchangeDiagram (Fin 5)}
    (hw : ∀ i j, Γ.weight i j = affineD4Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 5 affineD4List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineD4List (fun _ ↦ 1) hs (by decide) [0, 1, 3, 4]
    (i := 1) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineD4Weight, listMatrix, getEntry, affineD4List]

/-- Edge weights of the affine `D₅` diagram on `Fin 6` (centers `0` and `3`, leaves `{1,2}` and
`{4,5}`). -/
def affineD5Weight (i j : Fin 6) : ℝ :=
  if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
      (i = 3 ∧ (j = 4 ∨ j = 5)) ∨ (j = 3 ∧ (i = 4 ∨ i = 5)) then 1
  else 0

/-- Evaluation formula for `affineD5Weight`. -/
theorem affineD5Weight_apply (i j : Fin 6) :
    affineD5Weight i j =
      if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
          (i = 3 ∧ (j = 4 ∨ j = 5)) ∨ (j = 3 ∧ (i = 4 ∨ i = 5)) then 1
      else 0 := (rfl)

private def affineD5List : List (List ℤ) :=
  [[0, -1, -1, 1, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 1, 1], [0, 0, 0, -1, 0, 0], [0, 0, 0, -1, 0, 0]]

/-- An exchange diagram carrying the edge weights of affine `D₅` is not 2-finite. -/
theorem not_isTwoFinite_affineD5 {Γ : ExchangeDiagram (Fin 6)}
    (hw : ∀ i j, Γ.weight i j = affineD5Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 6 affineD5List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineD5List (fun _ ↦ 1) hs (by decide) [0, 3, 1, 4, 5]
    (i := 1) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineD5Weight, listMatrix, getEntry, affineD5List]

/-- Edge weights of the affine `E₆` diagram on `Fin 7` (center `0`, arms `1-2`, `3-4`, `5-6`). -/
def affineE6Weight (i j : Fin 7) : ℝ :=
  if (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨ (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) then 1
  else 0

/-- Evaluation formula for `affineE6Weight`. -/
theorem affineE6Weight_apply (i j : Fin 7) :
    affineE6Weight i j =
      if (i = 0 ∧ (j = 1 ∨ j = 3 ∨ j = 5)) ∨ (j = 0 ∧ (i = 1 ∨ i = 3 ∨ i = 5)) ∨
          (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
          (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) then 1
      else 0 := (rfl)

private def affineE6List : List (List ℤ) :=
  [[0, -1, 0, 1, 0, 1, 0], [1, 0, -1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
   [-1, 0, 0, 0, 1, 0, 0], [0, 0, 0, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `E₆` is not 2-finite. -/
theorem not_isTwoFinite_affineE6 {Γ : ExchangeDiagram (Fin 7)}
    (hw : ∀ i j, Γ.weight i j = affineE6Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 7 affineE6List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineE6List (fun _ ↦ 1) hs (by decide)
    [0, 3, 5, 1, 0, 4, 6] (i := 1) (j := 2) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineE6Weight, listMatrix, getEntry, affineE6List]

/-- Edge weights of the affine `E₇` diagram on `Fin 8` (center `0`, arms `1`, `2-3-4`, `5-6-7`). -/
def affineE7Weight (i j : Fin 8) : ℝ :=
  if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 5)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 5)) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) then 1
  else 0

/-- Evaluation formula for `affineE7Weight`. -/
theorem affineE7Weight_apply (i j : Fin 8) :
    affineE7Weight i j =
      if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 5)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 5)) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
          (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) then 1
      else 0 := (rfl)

private def affineE7List : List (List ℤ) :=
  [[0, -1, -1, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, -1, 0, 0, 0, 0],
   [0, 0, 1, 0, -1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `E₇` is not 2-finite. -/
theorem not_isTwoFinite_affineE7 {Γ : ExchangeDiagram (Fin 8)}
    (hw : ∀ i j, Γ.weight i j = affineE7Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 8 affineE7List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineE7List (fun _ ↦ 1) hs (by decide)
    [0, 2, 1, 5, 6, 0, 3, 1, 6, 4] (i := 1) (j := 7) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineE7Weight, listMatrix, getEntry, affineE7List]

/-- Edge weights of the affine `E₈` diagram on `Fin 9` (center `0`, arms `1`, `2-3`,
`4-5-6-7-8`). -/
def affineE8Weight (i j : Fin 9) : ℝ :=
  if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 4)) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
      (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) ∨
      (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) then 1
  else 0

/-- Evaluation formula for `affineE8Weight`. -/
theorem affineE8Weight_apply (i j : Fin 9) :
    affineE8Weight i j =
      if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 4)) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
          (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) ∨
          (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) then 1
      else 0 := (rfl)

private def affineE8List : List (List ℤ) :=
  [[0, -1, -1, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, -1, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, -1, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, -1, 0, 1, 0], [0, 0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, 0]]

/-- An exchange diagram carrying the edge weights of affine `E₈` is not 2-finite. -/
theorem not_isTwoFinite_affineE8 {Γ : ExchangeDiagram (Fin 9)}
    (hw : ∀ i j, Γ.weight i j = affineE8Weight i j) : ¬Γ.IsTwoFinite := by
  have hs : (listMatrix 9 affineE8List).IsSkewSymmetrizer (fun _ ↦ 1) := ⟨by decide, by decide⟩
  refine not_isTwoFinite_of_listMatrix affineE8List (fun _ ↦ 1) hs (by decide)
    [0, 4, 1, 5, 6, 2, 3, 7, 8, 1, 4, 6, 7, 0, 7, 8, 2]
    (i := 3) (j := 4) (by decide) (by decide) fun a b ↦ ?_
  rw [hw a b, hs.diagram_weight]
  fin_cases a <;> fin_cases b <;> norm_num [affineE8Weight, listMatrix, getEntry, affineE8List]

end FixedAffineTrees

/-! ### Infinite affine tree families via degree-two contraction -/

section InfiniteAffineTrees

private theorem val_succAbove_eq {m : ℕ} (k : Fin (m + 1)) (i : Fin m) :
    (k.succAbove i : ℕ) = if i.val < k.val then i.val else i.val + 1 := by
  by_cases h : i.val < k.val
  · rw [Fin.succAbove_of_castSucc_lt k i h]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc k i (le_of_not_gt h)]; simp [h]

/-- Symmetrize an upper-triangular weight specification on `Fin m`. -/
private def symmFinWeight {m : ℕ} (f : ℕ → ℕ → ℝ) (i j : Fin m) : ℝ :=
  if i.val < j.val then f i.val j.val
  else if j.val < i.val then f j.val i.val
  else 0

private theorem symmFinWeight_symm {m : ℕ} (f : ℕ → ℕ → ℝ) (i j : Fin m) :
    symmFinWeight f j i = symmFinWeight f i j := by
  dsimp [symmFinWeight]
  split_ifs <;> first | rfl | omega

private theorem symmFinWeight_of_lt {m : ℕ} (f : ℕ → ℕ → ℝ) {i j : Fin m} (h : i.val < j.val) :
    symmFinWeight f i j = f i.val j.val := by
  simp [symmFinWeight, h]

private theorem symmFinWeight_eq_of_lt {m : ℕ} {g : ℕ → ℕ → ℝ} {w : Fin m → Fin m → ℝ}
    (hwsymm : ∀ i j, w j i = w i j) (hwdiag : ∀ i, w i i = 0)
    (h : ∀ i j : Fin m, i.val < j.val → w i j = g i.val j.val) :
    ∀ i j : Fin m, w i j = symmFinWeight g i j := by
  intro i j
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · rw [h i j hij, symmFinWeight_of_lt g hij]
  · have : i = j := Fin.ext hij
    subst this
    simp [symmFinWeight, hwdiag]
  · rw [hwsymm, symmFinWeight_symm, h j i hji, symmFinWeight_of_lt g hji]

/-- Helper to reduce a degree-two contraction step on `Fin (m + 1)` to `Fin m` via
`finSuccAboveEquiv`. -/
private theorem exists_contract_fin {m : ℕ} {Γ : ExchangeDiagram (Fin (m + 1))}
    (hΓ : Γ.IsTwoFinite) (hacyc : Γ.graph.IsAcyclic) (k a b : Fin (m + 1)) (hab : a ≠ b)
    (hnb : ∀ x, Γ.graph.Adj k x ↔ x = a ∨ x = b) :
    ∃ Γ' : ExchangeDiagram (Fin m), Γ'.IsTwoFinite ∧ Γ'.graph.IsAcyclic ∧
      ∀ i j : Fin m, Γ'.weight i j =
        if (k.succAbove i = a ∧ k.succAbove j = b) ∨ (k.succAbove i = b ∧ k.succAbove j = a)
        then Γ.weight a k * Γ.weight k b
        else Γ.weight (k.succAbove i) (k.succAbove j) := by
  obtain ⟨Γ₀, hΓ₀, hacyc₀, hw₀⟩ := hΓ.exists_contract_degree_two hacyc hab hnb
  let e : Fin m ≃ {x : Fin (m + 1) // x ≠ k} := finSuccAboveEquiv k
  refine ⟨Γ₀.subdiagram e, hΓ₀.subdiagram e.injective, ?_, fun i j ↦ ?_⟩
  · rw [subdiagram_graph]
    exact hacyc₀.of_comap ⟨e, e.injective⟩
  · rw [subdiagram_weight]
    convert hw₀ (e i) (e j) <;> simp [e, finSuccAboveEquiv_apply]

private theorem contract_symmFinWeight {m : ℕ} {Γ : ExchangeDiagram (Fin (m + 1))}
    {Γ' : ExchangeDiagram (Fin m)} {f g : ℕ → ℕ → ℝ} {k a b : Fin (m + 1)} {c : ℝ}
    (hak : a.val < k.val) (hkb : k.val < b.val) (hmul : f a.val k.val * f k.val b = c)
    (hw : ∀ x y, Γ.weight x y = symmFinWeight f x y)
    (hw' : ∀ i j : Fin m, Γ'.weight i j =
      if (k.succAbove i = a ∧ k.succAbove j = b) ∨ (k.succAbove i = b ∧ k.succAbove j = a)
      then Γ.weight a k * Γ.weight k b
      else Γ.weight (k.succAbove i) (k.succAbove j))
    (hnat : ∀ i j : Fin m, i.val < j.val →
      (if (if i.val < k.val then i.val else i.val + 1) = a.val ∧
          (if j.val < k.val then j.val else j.val + 1) = b.val
       then c
       else f (if i.val < k.val then i.val else i.val + 1)
         (if j.val < k.val then j.val else j.val + 1)) = g i.val j.val) :
    ∀ i j : Fin m, Γ'.weight i j = symmFinWeight g i j := by
  refine symmFinWeight_eq_of_lt (fun i j ↦ Γ'.weight_symm i j) (fun i ↦ Γ'.weight_self i)
    fun i j hij ↦ ?_
  have hlt : (k.succAbove i).val < (k.succAbove j).val :=
    Fin.succAbove_lt_succAbove_iff.mpr (Fin.lt_def.mpr hij)
  rw [hw' i j, hw a k, symmFinWeight_of_lt f hak, hw k b, symmFinWeight_of_lt f hkb, hmul,
    hw (k.succAbove i) (k.succAbove j), symmFinWeight_of_lt f hlt]
  have hno : ¬(k.succAbove i = b ∧ k.succAbove j = a) := fun ⟨hi, hj⟩ ↦ by
    rw [hi, hj] at hlt
    omega
  simp only [hno, or_false]
  simp only [Fin.ext_iff, val_succAbove_eq]
  exact hnat i j hij

/-- Edge weights of a path of `n + 3` vertices whose two end edges have weight `2` and whose
interior edges have weight `1`. -/
def twoDoubleEdgePathWeight (n : ℕ) : Fin (n + 3) → Fin (n + 3) → ℝ :=
  symmFinWeight fun i j ↦
    if j = i + 1 then (if i = 0 ∨ i = n + 1 then 2 else 1) else 0

/-- Reversing arguments leaves `twoDoubleEdgePathWeight` unchanged. -/
theorem twoDoubleEdgePathWeight_symm (n : ℕ) (i j : Fin (n + 3)) :
    twoDoubleEdgePathWeight n j i = twoDoubleEdgePathWeight n i j :=
  symmFinWeight_symm _ i j

/-- Diagonal weights of `twoDoubleEdgePathWeight` vanish. -/
theorem twoDoubleEdgePathWeight_self (n : ℕ) (i : Fin (n + 3)) :
    twoDoubleEdgePathWeight n i i = 0 := by
  simp [twoDoubleEdgePathWeight, symmFinWeight]

/-- Explicit formula for `twoDoubleEdgePathWeight` when `i.val < j.val`. -/
theorem twoDoubleEdgePathWeight_of_lt (n : ℕ) {i j : Fin (n + 3)} (h : i.val < j.val) :
    twoDoubleEdgePathWeight n i j =
      if j.val = i.val + 1 then (if i.val = 0 ∨ i.val = n + 1 then 2 else 1) else 0 :=
  symmFinWeight_of_lt _ h

/-- An exchange diagram carrying the edge weights of a two-double-edge path is not 2-finite. -/
theorem not_isTwoFinite_twoDoubleEdgePath :
    ∀ (n : ℕ) {Γ : ExchangeDiagram (Fin (n + 3))},
      (∀ i j, Γ.weight i j = twoDoubleEdgePathWeight n i j) → Γ.graph.IsAcyclic → ¬Γ.IsTwoFinite
  | 0, Γ, hw, hacyc, hΓ => by
    have h01 : Γ.graph.Adj 0 1 := (Γ.graph_adj_iff_weight_pos 0 1).mpr (by
      rw [hw]; norm_num [twoDoubleEdgePathWeight, symmFinWeight])
    have h12 : Γ.graph.Adj 1 2 := (Γ.graph_adj_iff_weight_pos 1 2).mpr (by
      rw [hw]; norm_num [twoDoubleEdgePathWeight, symmFinWeight])
    have hmul := hΓ.mul_weight_le_three_of_isAcyclic hacyc h01 h12 (by decide)
    rw [hw 0 1, hw 1 2] at hmul
    norm_num [twoDoubleEdgePathWeight, symmFinWeight] at hmul
  | n + 1, Γ, hw, hacyc, hΓ => by
    let v0 : Fin (n + 4) := ⟨0, by omega⟩
    let v1 : Fin (n + 4) := ⟨1, by omega⟩
    let v2 : Fin (n + 4) := ⟨2, by omega⟩
    have hv0 : v0.val = 0 := rfl
    have hv1 : v1.val = 1 := rfl
    have hv2 : v2.val = 2 := rfl
    have hnb : ∀ x : Fin (n + 4), Γ.graph.Adj v1 x ↔ x = v0 ∨ x = v2 := fun x ↦ by
      rw [graph_adj_iff_weight_pos, hw]
      constructor
      · intro hpos
        contrapose! hpos
        have h0' : x.val ≠ 0 := fun h ↦ hpos.1 (Fin.ext (h.trans hv0.symm))
        have h2' : x.val ≠ 2 := fun h ↦ hpos.2 (Fin.ext (h.trans hv2.symm))
        dsimp only [twoDoubleEdgePathWeight]
        rcases lt_trichotomy x.val 1 with hx | hx | hx
        · exfalso; omega
        · simp [symmFinWeight, hv1, hx]
        · rw [symmFinWeight_of_lt _ (hx.trans_eq' hv1), hv1]
          split_ifs <;> first | (exfalso; omega) | rfl
      · rintro (rfl | rfl) <;> dsimp only [twoDoubleEdgePathWeight]
        · rw [symmFinWeight_symm, symmFinWeight_of_lt _ (by rw [hv0, hv1]; decide), hv0, hv1]
          norm_num
        · rw [symmFinWeight_of_lt _ (by rw [hv1, hv2]; decide), hv1, hv2]
          norm_num
    obtain ⟨Γ', hΓ', hacyc', hw'⟩ := exists_contract_fin hΓ hacyc v1 v0 v2 (by
      simp [Fin.ext_iff, v0, v2]) hnb
    refine not_isTwoFinite_twoDoubleEdgePath n (Γ := Γ') ?_ hacyc' hΓ'
    refine contract_symmFinWeight (k := v1) (a := v0) (b := v2)
      (by simp [v0, v1]) (by simp [v1, v2]) (c := 2) (by norm_num [v0, v1, v2]) hw hw'
      fun i j hij ↦ ?_
    rw [hv0, hv1, hv2]
    split_ifs <;> first
      | (exfalso; (try rw [false_or] at *); omega)
      | rfl

/-- Edge weights of a forked double-edge tree on `n + 4` vertices: center `0` with leaves `1, 2`
and a chain `0 - 3 - 4 - ⋯ - (n + 3)` ending in a double edge. -/
def forkedDoubleEdgeWeight (n : ℕ) : Fin (n + 4) → Fin (n + 4) → ℝ :=
  symmFinWeight fun i j ↦
    if i = 0 ∧ (j = 1 ∨ j = 2) then 1
    else if i = 0 ∧ j = 3 then (if n = 0 then 2 else 1)
    else if 3 ≤ i ∧ j = i + 1 then (if j = n + 3 then 2 else 1)
    else 0

/-- Reversing arguments leaves `forkedDoubleEdgeWeight` unchanged. -/
theorem forkedDoubleEdgeWeight_symm (n : ℕ) (i j : Fin (n + 4)) :
    forkedDoubleEdgeWeight n j i = forkedDoubleEdgeWeight n i j :=
  symmFinWeight_symm _ i j

/-- Diagonal weights of `forkedDoubleEdgeWeight` vanish. -/
theorem forkedDoubleEdgeWeight_self (n : ℕ) (i : Fin (n + 4)) :
    forkedDoubleEdgeWeight n i i = 0 := by
  simp [forkedDoubleEdgeWeight, symmFinWeight]

/-- Explicit formula for `forkedDoubleEdgeWeight` when `i.val < j.val`. -/
theorem forkedDoubleEdgeWeight_of_lt (n : ℕ) {i j : Fin (n + 4)} (h : i.val < j.val) :
    forkedDoubleEdgeWeight n i j =
      if i.val = 0 ∧ (j.val = 1 ∨ j.val = 2) then 1
      else if i.val = 0 ∧ j.val = 3 then (if n = 0 then 2 else 1)
      else if 3 ≤ i.val ∧ j.val = i.val + 1 then (if j.val = n + 3 then 2 else 1)
      else 0 :=
  symmFinWeight_of_lt _ h

/-- An exchange diagram carrying the edge weights of a forked double-edge tree is not 2-finite. -/
theorem not_isTwoFinite_forkedDoubleEdge :
    ∀ (n : ℕ) {Γ : ExchangeDiagram (Fin (n + 4))},
      (∀ i j, Γ.weight i j = forkedDoubleEdgeWeight n i j) → Γ.graph.IsAcyclic → ¬Γ.IsTwoFinite
  | 0, Γ, hw, _, hΓ => by
    let σ : Fin 4 ≃ Fin 4 := Equiv.swap 0 1
    refine not_isTwoFinite_affineB3 (Γ := Γ.subdiagram σ) (fun i j ↦ ?_) (hΓ.subdiagram σ.injective)
    rw [subdiagram_weight, hw]
    fin_cases i <;> fin_cases j <;>
      simp [σ, Equiv.swap_apply_def, forkedDoubleEdgeWeight, symmFinWeight, affineB3Weight]
  | n + 1, Γ, hw, hacyc, hΓ => by
    let v0 : Fin (n + 5) := ⟨0, by omega⟩
    let v3 : Fin (n + 5) := ⟨3, by omega⟩
    let v4 : Fin (n + 5) := ⟨4, by omega⟩
    have hv0 : v0.val = 0 := rfl
    have hv3 : v3.val = 3 := rfl
    have hv4 : v4.val = 4 := rfl
    have hnb : ∀ x : Fin (n + 5), Γ.graph.Adj v3 x ↔ x = v0 ∨ x = v4 := fun x ↦ by
      rw [graph_adj_iff_weight_pos, hw]
      constructor
      · intro hpos
        contrapose! hpos
        have h0' : x.val ≠ 0 := fun h ↦ hpos.1 (Fin.ext (h.trans hv0.symm))
        have h4' : x.val ≠ 4 := fun h ↦ hpos.2 (Fin.ext (h.trans hv4.symm))
        dsimp only [forkedDoubleEdgeWeight]
        rcases lt_trichotomy x.val 3 with hx | hx | hx
        · rw [symmFinWeight_symm, symmFinWeight_of_lt _ (hx.trans_eq hv3.symm), hv3]
          split_ifs <;> first | (exfalso; omega) | norm_num
        · simp [symmFinWeight, hv3, hx]
        · rw [symmFinWeight_of_lt _ (hx.trans_eq' hv3), hv3]
          split_ifs <;> first | (exfalso; omega) | rfl
      · rintro (rfl | rfl) <;> dsimp only [forkedDoubleEdgeWeight]
        · rw [symmFinWeight_symm, symmFinWeight_of_lt _ (by rw [hv0, hv3]; decide), hv0, hv3]
          norm_num
        · rw [symmFinWeight_of_lt _ (by rw [hv3, hv4]; decide), hv3, hv4]
          split_ifs <;> first | (exfalso; omega) | norm_num
    obtain ⟨Γ', hΓ', hacyc', hw'⟩ := exists_contract_fin hΓ hacyc v3 v0 v4 (by
      simp [Fin.ext_iff, v0, v4]) hnb
    refine not_isTwoFinite_forkedDoubleEdge n (Γ := Γ') ?_ hacyc' hΓ'
    refine contract_symmFinWeight (k := v3) (a := v0) (b := v4)
      (by simp [v0, v3]) (by simp [v3, v4]) (c := if n = 0 then 2 else 1) (by
        dsimp only [v0, v3, v4]; split_ifs <;> norm_num <;> omega) hw hw' fun i j hij ↦ ?_
    dsimp only [v0, v3, v4]
    split_ifs <;> first | (exfalso; omega) | rfl

/-- Edge weights of a double-fork tree on `n + 6` vertices: centers `0` and `n + 3` joined by a
chain `0 - 3 - 4 - ⋯ - (n + 3)`, with leaves `{1, 2}` at `0` and `{n + 4, n + 5}` at `n + 3`. -/
def doubleForkWeight (n : ℕ) : Fin (n + 6) → Fin (n + 6) → ℝ :=
  symmFinWeight fun i j ↦
    if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
        (3 ≤ i ∧ j = i + 1 ∧ i < n + 3) ∨
        (i = n + 3 ∧ (j = n + 4 ∨ j = n + 5)) then 1
    else 0

/-- Reversing arguments leaves `doubleForkWeight` unchanged. -/
theorem doubleForkWeight_symm (n : ℕ) (i j : Fin (n + 6)) :
    doubleForkWeight n j i = doubleForkWeight n i j :=
  symmFinWeight_symm _ i j

/-- Diagonal weights of `doubleForkWeight` vanish. -/
theorem doubleForkWeight_self (n : ℕ) (i : Fin (n + 6)) :
    doubleForkWeight n i i = 0 := by
  simp [doubleForkWeight, symmFinWeight]

/-- Explicit formula for `doubleForkWeight` when `i.val < j.val`. -/
theorem doubleForkWeight_of_lt (n : ℕ) {i j : Fin (n + 6)} (h : i.val < j.val) :
    doubleForkWeight n i j =
      if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 3)) ∨
          (3 ≤ i.val ∧ j.val = i.val + 1 ∧ i.val < n + 3) ∨
          (i.val = n + 3 ∧ (j.val = n + 4 ∨ j.val = n + 5)) then 1
      else 0 :=
  symmFinWeight_of_lt _ h

/-- An exchange diagram carrying the edge weights of a double-fork tree is not 2-finite. -/
theorem not_isTwoFinite_doubleFork :
    ∀ (n : ℕ) {Γ : ExchangeDiagram (Fin (n + 6))},
      (∀ i j, Γ.weight i j = doubleForkWeight n i j) → Γ.graph.IsAcyclic → ¬Γ.IsTwoFinite
  | 0, Γ, hw, _, hΓ => by
    refine not_isTwoFinite_affineD5 (Γ := Γ) (fun i j ↦ ?_) hΓ
    rw [hw]
    fin_cases i <;> fin_cases j <;>
      norm_num [doubleForkWeight, symmFinWeight, affineD5Weight]
  | n + 1, Γ, hw, hacyc, hΓ => by
    let v0 : Fin (n + 7) := ⟨0, by omega⟩
    let v3 : Fin (n + 7) := ⟨3, by omega⟩
    let v4 : Fin (n + 7) := ⟨4, by omega⟩
    have hv0 : v0.val = 0 := rfl
    have hv3 : v3.val = 3 := rfl
    have hv4 : v4.val = 4 := rfl
    have hnb : ∀ x : Fin (n + 7), Γ.graph.Adj v3 x ↔ x = v0 ∨ x = v4 := fun x ↦ by
      rw [graph_adj_iff_weight_pos, hw]
      constructor
      · intro hpos
        contrapose! hpos
        have h0' : x.val ≠ 0 := fun h ↦ hpos.1 (Fin.ext (h.trans hv0.symm))
        have h4' : x.val ≠ 4 := fun h ↦ hpos.2 (Fin.ext (h.trans hv4.symm))
        dsimp only [doubleForkWeight]
        rcases lt_trichotomy x.val 3 with hx | hx | hx
        · rw [symmFinWeight_symm, symmFinWeight_of_lt _ (hx.trans_eq hv3.symm), hv3]
          split_ifs <;> first | (exfalso; omega) | rfl
        · simp [symmFinWeight, hv3, hx]
        · rw [symmFinWeight_of_lt _ (hx.trans_eq' hv3), hv3]
          split_ifs <;> first | (exfalso; omega) | rfl
      · rintro (rfl | rfl) <;> dsimp only [doubleForkWeight]
        · rw [symmFinWeight_symm, symmFinWeight_of_lt _ (by rw [hv0, hv3]; decide), hv0, hv3]
          norm_num
        · rw [symmFinWeight_of_lt _ (by rw [hv3, hv4]; decide), hv3, hv4]
          norm_num
    obtain ⟨Γ', hΓ', hacyc', hw'⟩ := exists_contract_fin hΓ hacyc v3 v0 v4 (by
      simp [Fin.ext_iff, v0, v4]) hnb
    refine not_isTwoFinite_doubleFork n (Γ := Γ') ?_ hacyc' hΓ'
    refine contract_symmFinWeight (k := v3) (a := v0) (b := v4)
      (by simp [v0, v3]) (by simp [v3, v4]) (c := 1) (by
        dsimp only [v0, v3, v4]; split_ifs <;> norm_num <;> omega) hw hw' fun i j hij ↦ ?_
    dsimp only [v0, v3, v4]
    split_ifs <;> first | (exfalso; omega) | rfl

end InfiniteAffineTrees

end TauCeti.ExchangeDiagram
