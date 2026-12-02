/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Triadic.SingleColor
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise

/-!
# Induced counting needs top regularity

The induced counting lemma
(`Colored3Graph.abs_inducedCopyCount_sub_expectedInducedCount_le_of_topRegular`) predicts the
labelled induced copies of a colored pattern from a coloring `H'` and a triadic complex `C`
under four conditions: `H'` is close to the counted coloring, the polyads of `C` decompose the
injective triples, the lower skeleton of `C` is regular, and `H'` is top-regular over most
polyads of `C`. This file shows that the last condition cannot be dropped.

Let `X` meet every cell of a vertex partition `P` in exactly half of its vertices, and color a
triple `true` when it lies in `X` (`Colored3Graph.clique X`). Over the complex with cells `P`, one
pair color and all polyads (`TriadicComplex3.ofFinpartition P`), every relative density of `true`
is at most `1 / 8` (`Colored3Graph.relativeDensity_clique_le`): a cell-preserving injection of
`X` into its complement, applied to any subset of the three coordinates, turns the triples of a
polyad inside `X` into eight disjoint families of triples of the same polyad.
So the prediction for the pattern on `k` vertices with all triples `true` is at most
`(|V|)_k / 8 ^ k.choose 3`, while the pattern has `(|X|)_k = (|V| / 2)_k` labelled induced
copies. For four vertices the gap exceeds `|V| ^ 4 / 17` once `|V| ≥ 220`
(`Colored3Graph.lt_inducedCopyCount_clique_sub_expectedInducedCount`).

The coloring approximates itself, the polyads decompose the injective triples, and the lower
skeleton is regular as soon as the cells are large. So at every `ε ≤ 1 / 17`, over an
equipartition into at least `diagonalControl3 4 ε` cells with a regular lower skeleton, the
coloring fails to be top-regular over most polyads at the counting parameters, at every positive
rank (`Colored3Graph.not_topRegularOverMostPolyads_clique`). Such configurations exist: cells of
`2 m` vertices with `m` large make the lower skeleton regular
(`Colored3Graph.exists_lt_abs_inducedCopyCount_sub_expectedInducedCount_clique`).

## Main definitions

* `TauCeti.Colored3Graph.clique`: the coloring marking the triples contained in a set.

## Main results

* `TauCeti.Colored3Graph.inducedCopyCount_clique_const`: the pattern with all triples `true` on
  `k ≥ 3` vertices has `(|X|)_k` labelled induced copies.
* `TauCeti.Colored3Graph.relativeDensity_clique_le`: relative densities below one eighth over a
  single pair color.
* `TauCeti.Colored3Graph.expectedInducedCount_clique_le`: the prediction is at most
  `(|V|)_k / 8 ^ k.choose 3`.
* `TauCeti.Colored3Graph.lt_inducedCopyCount_clique_sub_expectedInducedCount`: the counting
  estimate fails for the pattern on four vertices.
* `TauCeti.Colored3Graph.not_topRegularOverMostPolyads_clique`: the coloring is not top-regular
  over most polyads at the counting parameters, although the other conditions of the counting
  lemma hold.
* `TauCeti.Colored3Graph.exists_lt_abs_inducedCopyCount_sub_expectedInducedCount_clique`: for
  every `ε ≤ 1 / 17` there is a host with controlled cells and a regular lower skeleton on which
  the counting estimate fails.

## References

* V. Rödl and M. Schacht, *Regular partitions of hypergraphs: counting lemmas*,
  Combin. Probab. Comput. 16 (2007).
-/

public section

open Finset Function

namespace TauCeti

open TriadicComplex3

variable {V : Type*} [DecidableEq V]

namespace Colored3Graph

/-- The coloring of the triples of `V` marking those contained in `X`: a triple has color `true`
exactly when its three vertices lie in `X`. -/
def clique (X : Finset V) : Colored3Graph Bool V :=
  ⟨fun s ↦ decide (s.val ⊆ X)⟩

@[simp]
theorem color_clique (X : Finset V) (s : Set.powersetCard V 3) :
    (clique X).color s = decide (s.val ⊆ X) :=
  (rfl)

/-- For `k ≥ 3`, an injection is an induced copy of the pattern on `k` vertices with all triples
`true` exactly when it maps into `X`, since every pattern vertex lies in a pattern triple. -/
private theorem isInducedCopy_clique_const_iff {X : Finset V} {k : ℕ} (hk : 3 ≤ k)
    (f : Fin (FiniteColored3Pattern.const k true).k ↪ V) :
    (clique X).IsInducedCopy (.const k true) f ↔ ∀ i, f i ∈ X := by
  rw [isInducedCopy_iff]
  simp only [FiniteColored3Pattern.graph_const, color_const, color_clique,
    Set.powersetCard.val_map]
  refine ⟨fun h i ↦ ?_, fun h s ↦
    decide_eq_true (map_subset_iff_subset_preimage.2 fun i _ ↦ mem_preimage.2 (h i))⟩
  -- The vertex `i` lies in a triple of pattern vertices.
  obtain ⟨u, hiu, -, hu⟩ := exists_subsuperset_card_eq (subset_univ {i})
    (by simp : #{i} ≤ 3) (by simpa using hk)
  exact of_decide_eq_true (h (Set.powersetCard.ofCard hu))
    (mem_map_of_mem f (singleton_subset_iff.1 hiu))

variable [Fintype V] {X : Finset V}

/-- For `k ≥ 3`, the pattern on `k` vertices with all triples `true` has `(|X|)_k` labelled
induced copies in `clique X`. -/
theorem inducedCopyCount_clique_const {k : ℕ} (hk : 3 ≤ k) :
    (clique X).inducedCopyCount (.const k true) = (#X).descFactorial k := by
  classical
  have h : (clique X).inducedCopies (.const k true) =
      univ.filter fun f : Fin (FiniteColored3Pattern.const k true).k ↪ V ↦ ∀ i, f i ∈ X := by
    ext f
    simp [isInducedCopy_clique_const_iff hk]
  rw [inducedCopyCount_def, h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_embedding_mem_eq_prod_descFactorial (fun _ ↦ X) (s := {X})
      (fun _ ↦ mem_singleton_self X) (by simp), prod_singleton, occCount_def]
  simp

variable {P : Finpartition (univ : Finset V)}

/-- If every cell of `P` meets `X` in at most half of its vertices, some map sends `X` injectively
into its complement and keeps every vertex of `X` in its cell. -/
private theorem exists_injOn_mem_notMem (hX : ∀ A ∈ P.parts, 2 * #(A ∩ X) ≤ #A) :
    ∃ σ : V → V, Set.InjOn σ X ∧ (∀ v ∈ X, σ v ∉ X) ∧
      ∀ A ∈ P.parts, ∀ v ∈ A, v ∈ X → σ v ∈ A := by
  -- In each cell, `A ∩ X` embeds into `A \ X`.
  have hcell (A : Finset V) : ∃ g : V → V, A ∈ P.parts →
      Set.InjOn g ↑(A ∩ X) ∧ Set.MapsTo g ↑(A ∩ X) ↑(A \ X) := by
    by_cases hA : A ∈ P.parts
    · have : Nonempty V := ⟨(P.nonempty_of_mem_parts hA).choose⟩
      have hle : (↑(A ∩ X) : Set V).encard ≤ (↑(A \ X) : Set V).encard := by
        have := card_inter_add_card_sdiff A X
        have := hX A hA
        rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (by omega : #(A ∩ X) ≤ #(A \ X))
      obtain ⟨g, hmaps, hinj⟩ := (finite_toSet _).exists_injOn_of_encard_le hle
      exact ⟨g, fun _ ↦ ⟨hinj, hmaps⟩⟩
    · exact ⟨id, fun h ↦ (hA h).elim⟩
  choose g hg using hcell
  have hmaps {v : V} (hv : v ∈ X) : g (P.part v) v ∈ P.part v \ X :=
    (hg _ (P.part_mem.2 (mem_univ v))).2 (mem_coe.2 (mem_inter.2 ⟨P.mem_part (mem_univ v), hv⟩))
  refine ⟨fun v ↦ g (P.part v) v, fun u hu v hv huv ↦ ?_, fun v hv ↦ (mem_sdiff.1 (hmaps hv)).2,
    fun A hA v hvA hvX ↦ ?_⟩
  · -- Equal images lie in a common cell, so `u` and `v` share a cell.
    have hpart : P.part u = P.part v := calc
      P.part u = P.part (g (P.part u) u) :=
        (P.part_eq_of_mem (P.part_mem.2 (mem_univ u)) (mem_sdiff.1 (hmaps hu)).1).symm
      _ = P.part (g (P.part v) v) := congrArg P.part huv
      _ = P.part v := P.part_eq_of_mem (P.part_mem.2 (mem_univ v)) (mem_sdiff.1 (hmaps hv)).1
    simp only [hpart] at huv
    exact (hg _ (P.part_mem.2 (mem_univ v))).1
      (mem_coe.2 (mem_inter.2 ⟨hpart ▸ P.mem_part (mem_univ u), hu⟩))
      (mem_coe.2 (mem_inter.2 ⟨P.mem_part (mem_univ v), hv⟩)) huv
  · simpa only [P.part_eq_of_mem hA hvA] using (mem_sdiff.1 (hmaps hvX)).1

/-- If every cell of `P` meets `X` in at most half of its vertices, then over every polyad of the
complex with cells `P` and one pair color, the triples of the support inside `X` make up at most
an eighth of the support. Swapping any set of coordinates of such a triple into the complement of
`X`, within its cell, gives eight disjoint copies of them inside the support. -/
private theorem eight_mul_card_filter_mem_le (hX : ∀ A ∈ P.parts, 2 * #(A ∩ X) ≤ #A)
    (Q : Polyad3 (ofFinpartition P).skeleton) :
    8 * #{x ∈ Q.support | ∀ i, x.val i ∈ X} ≤ #Q.support := by
  obtain ⟨σ, hσinj, hσX, hσA⟩ := exists_injOn_mem_notMem hX
  set R := {x ∈ Q.support | ∀ i, x.val i ∈ X}
  -- Swap a vertex of `X` into the complement of `X` when `b` holds.
  let sw (b : Bool) (v : V) : V := if b then σ v else v
  have hswX {b v} (hv : v ∈ X) : sw b v ∈ X ↔ b = false := by
    cases b <;> simp [sw, hv, hσX v hv]
  have hswA {b v A} (hA : A ∈ P.parts) (hvA : v ∈ A) (hv : v ∈ X) : sw b v ∈ A := by
    cases b <;> simp [sw, hvA, hσA A hA v hvA hv]
  have hswinj {b b' u v} (hu : u ∈ X) (hv : v ∈ X) (h : sw b u = sw b' v) : b = b' ∧ u = v := by
    have hb : b = b' := by
      have := (hswX (b := b) hu).symm.trans (h ▸ hswX (b := b') hv)
      cases b <;> cases b' <;> simp_all
    subst hb
    cases b
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, hσinj hu hv h⟩
  let Φ : (Fin 3 → Bool) × {x : Fin 3 → V // Injective x} → Fin 3 → V :=
    fun p i ↦ sw (p.1 i) (p.2.val i)
  have hR {x} (hx : x ∈ R) : ∀ i, x.val i ∈ X := (mem_filter.1 hx).2
  have hΦinj {p} (hp : p.2 ∈ R) : Injective (Φ p) := fun i j hij ↦
    p.2.property (hswinj (hR hp i) (hR hp j) hij).2
  calc 8 * #R = #((univ : Finset (Fin 3 → Bool)) ×ˢ R) := by
        rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        norm_num
    _ ≤ #(Q.support.map (Embedding.subtype _)) := by
      refine card_le_card_of_injOn Φ (fun p hp ↦ ?_) fun p hp q hq hpq ↦ ?_
      · obtain ⟨-, hp⟩ := mem_product.1 (mem_coe.1 hp)
        obtain ⟨h₀, h₁, h₂⟩ := (mem_support_ofFinpartition_iff P).1 (mem_filter.1 hp).1
        refine mem_map.2 ⟨⟨Φ p, hΦinj hp⟩, (mem_support_ofFinpartition_iff P).2 ⟨?_, ?_, ?_⟩, rfl⟩
        exacts [hswA (by simpa using Q.hc₀) h₀ (hR hp 0), hswA (by simpa using Q.hc₁) h₁ (hR hp 1),
          hswA (by simpa using Q.hc₂) h₂ (hR hp 2)]
      · obtain ⟨-, hp⟩ := mem_product.1 (mem_coe.1 hp)
        obtain ⟨-, hq⟩ := mem_product.1 (mem_coe.1 hq)
        have h i := hswinj (hR hp i) (hR hq i) (congrFun hpq i)
        exact Prod.ext (funext fun i ↦ (h i).1) (Subtype.ext (funext fun i ↦ (h i).2))
    _ = #Q.support := card_map _

/-- **Relative densities below one eighth.** If every cell of `P` meets `X` in at most half of its
vertices, then over every polyad of the complex with cells `P` and one pair color, the relative
density of the triples inside `X` is at most `1 / 8`. -/
theorem relativeDensity_clique_le (hX : ∀ A ∈ P.parts, 2 * #(A ∩ X) ≤ #A)
    (Q : Polyad3 (ofFinpartition P).skeleton) : (clique X).relativeDensity true Q ≤ 1 / 8 := by
  have hcolor (x : {x : Fin 3 → V // Injective x}) :
      (clique X).color (Set.powersetCard.ofFinEmb 3 V ⟨x.val, x.property⟩) = true ↔
        ∀ i, x.val i ∈ X := by
    simp [Set.powersetCard.val_ofFinEmb, subset_iff]
  rw [relativeDensity_def, relDensityOn_def, filter_congr fun x _ ↦ hcolor x]
  rcases (Q.support.card).eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    have := eight_mul_card_filter_mem_le hX Q
    have : (8 : ℚ) * #{x ∈ Q.support | ∀ i, x.val i ∈ X} ≤ #Q.support := by exact_mod_cast this
    linarith

/-- If every cell of `P` meets `X` in at most half of its vertices, the prediction over the
complex with cells `P` and one pair color for the pattern on `k` vertices with all triples `true`
is at most `(|V|)_k / 8 ^ k.choose 3`. -/
theorem expectedInducedCount_clique_le (hX : ∀ A ∈ P.parts, 2 * #(A ∩ X) ≤ #A) (k : ℕ) :
    (clique X).expectedInducedCount (ofFinpartition P) (.const k true) ≤
      (Fintype.card V).descFactorial k / 8 ^ k.choose 3 := by
  have := (clique X).expectedInducedCount_le_pow_mul_descFactorial (C := ofFinpartition P)
    (F := .const k true) (by norm_num : (0 : ℝ) ≤ 1 / 8) fun Q _ _ _ _ _ _ ↦ by
      simpa [FiniteColored3Pattern.tripleColor_def] using
        (Rat.cast_le (K := ℝ)).2 (relativeDensity_clique_le hX Q)
  rwa [FiniteColored3Pattern.k_const, one_div_pow, one_div_mul_eq_div] at this

/-- If `X` meets every cell of `P` in exactly half of its vertices, then `X` has half of the
vertices of `V`. -/
private theorem two_mul_card_eq (hX : ∀ A ∈ P.parts, 2 * #(A ∩ X) = #A) :
    2 * #X = Fintype.card V := by
  rw [← card_univ, ← P.sum_card_parts, ← univ_inter X,
    card_eq_sum_card_fiberwise (f := P.part) (t := P.parts) fun v _ ↦ P.part_mem.2 (mem_univ v),
    mul_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [← hX A hA]
  congr 2
  ext v
  simp [P.part_eq_iff_mem hA, and_comm]

/-- **The counting estimate fails without top regularity.** If `X` meets every cell of `P` in
exactly half of its vertices and `|V| ≥ 220`, then for every `ε ≤ 1 / 17` the labelled induced
copies in `clique X` of the pattern on four vertices with all triples `true` exceed the prediction
over the complex with cells `P` and one pair color by more than `ε |V| ^ 4`. -/
theorem lt_inducedCopyCount_clique_sub_expectedInducedCount
    (hX : ∀ A ∈ P.parts, 2 * #(A ∩ X) = #A) (hV : 220 ≤ Fintype.card V) {ε : ℝ}
    (hε : ε ≤ 1 / 17) :
    ε * (Fintype.card V : ℝ) ^ 4 < (clique X).inducedCopyCount (.const 4 true) -
      (clique X).expectedInducedCount (ofFinpartition P) (.const 4 true) := by
  have hn := two_mul_card_eq hX
  have hpred := expectedInducedCount_clique_le (fun A hA ↦ (hX A hA).le) 4
  have hpow : ((Fintype.card V).descFactorial 4 : ℝ) ≤ (Fintype.card V : ℝ) ^ 4 := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  rw [inducedCopyCount_clique_const (by norm_num)]
  -- Write `|X| = y + 3`, so that `(|X|)_4 = (y + 3) (y + 2) (y + 1) y`.
  obtain ⟨y, hy⟩ : ∃ y, #X = y + 3 := ⟨#X - 3, by omega⟩
  have hy' : (107 : ℝ) ≤ y := by exact_mod_cast (by omega : 107 ≤ y)
  have hcount : ((#X).descFactorial 4 : ℝ) = (y + 3) * (y + 2) * (y + 1) * y := by
    rw [hy]
    simp
    ring
  have hcard : (Fintype.card V : ℝ) = 2 * (y + 3) := by
    rw [← hn, hy]
    push_cast
    ring
  rw [hcount, hcard]
  rw [hcard] at hpow
  have hpred' := hpred.trans (div_le_div_of_nonneg_right hpow (by positivity))
  norm_num [Nat.choose] at hpred'
  have hε' : ε * (2 * (y + 3 : ℝ)) ^ 4 ≤ 1 / 17 * (2 * (y + 3)) ^ 4 :=
    mul_le_mul_of_nonneg_right hε (by positivity)
  nlinarith [mul_pos (by positivity : (0 : ℝ) < y) (by positivity : (0 : ℝ) < y),
    mul_pos (mul_pos (by positivity : (0 : ℝ) < y) (by positivity : (0 : ℝ) < y))
      (by linarith : (0 : ℝ) < y - 106)]

/-- For `0 < ε ≤ 1 / 17`, at least `diagonalControl3 4 ε ≥ 144 / ε ≥ 2448` cells are required. -/
private theorem le_diagonalControl3_four {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 17) :
    220 ≤ diagonalControl3 4 ε := by
  have h : (220 : ℝ) ≤ 24 * (Nat.choose 4 2 : ℕ) / ε := by
    rw [le_div_iff₀ hε]
    norm_num [Nat.choose]
    linarith
  exact_mod_cast h.trans (le_diagonalControl3 4 ε)

/-- **Induced counting needs top regularity.** Let `0 < ε ≤ 1 / 17`, let `P` be an equipartition
into at least `diagonalControl3 4 ε` cells, and let `X` meet every cell in exactly half of its
vertices. If the lower skeleton of the complex with cells `P` and one pair color is regular for
the counting schedule, then `clique X` is not top-regular over most polyads of that complex at the
counting parameters, at any positive rank. The other conditions of the induced counting lemma
hold here: the coloring approximates itself and the polyads decompose the injective triples. -/
theorem not_topRegularOverMostPolyads_clique (hP : P.IsEquipartition)
    (hX : ∀ A ∈ P.parts, 2 * #(A ∩ X) = #A) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 17)
    (ht : diagonalControl3 4 ε ≤ #P.parts)
    (hreg : (ofFinpartition P).skeleton.LowerSkeletonRegular (inducedCountingSchedule3 4 ε))
    {r : ℕ} (hr : 1 ≤ r) :
    ¬(clique X).TopRegularOverMostPolyads (ofFinpartition P)
      (inducedCountingSchedule3 4 ε (ofFinpartition P).complexity)
      (inducedCountingParameter3 4 ε) r := by
  intro htop
  have hcount := abs_inducedCopyCount_sub_expectedInducedCount_le_of_topRegular
    (F := .const 4 true) (isPolyadDecomposition_ofFinpartition P) hε
    (approximates3_self _ (inducedCountingParameter3_nonneg _ hε.le))
    (by simpa only [FiniteColored3Pattern.k_const] using hreg) hr
    (by simpa only [FiniteColored3Pattern.k_const] using htop)
    ((vertexCellsControlled_ofFinpartition_iff P).2
      ⟨hP, by simpa only [FiniteColored3Pattern.k_const] using ht⟩)
  have hV : 220 ≤ Fintype.card V := (le_diagonalControl3_four hε hε').trans
    (ht.trans (card_univ (α := V) ▸ P.card_parts_le_card))
  have hlt := lt_inducedCopyCount_clique_sub_expectedInducedCount hX hV hε'
  simp only [FiniteColored3Pattern.k_const] at hcount
  linarith [le_abs_self ((clique X).inducedCopyCount (.const 4 true) -
    (clique X).expectedInducedCount (ofFinpartition P) (.const 4 true) : ℝ)]

/-- If every cell of `P` has an even number of vertices, some set meets every cell in exactly half
of its vertices. -/
private theorem exists_two_mul_card_inter_eq (h : ∀ A ∈ P.parts, Even #A) :
    ∃ X : Finset V, ∀ A ∈ P.parts, 2 * #(A ∩ X) = #A := by
  have hhalf (A : Finset V) : ∃ B ⊆ A, A ∈ P.parts → 2 * #B = #A := by
    by_cases hA : A ∈ P.parts
    · obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (Nat.div_le_self #A 2)
      exact ⟨B, hBA, fun _ ↦ by rw [hB]; exact Nat.two_mul_div_two_of_even (h A hA)⟩
    · exact ⟨∅, empty_subset _, fun h ↦ (hA h).elim⟩
  choose B hBA hB using hhalf
  refine ⟨P.parts.biUnion B, fun A hA ↦ ?_⟩
  -- A vertex of `A` lies in the half `B A'` of its own cell only.
  have : A ∩ P.parts.biUnion B = B A := by
    ext v
    simp only [mem_inter, mem_biUnion]
    refine ⟨fun ⟨hvA, A', hA', hv⟩ ↦ ?_, fun hv ↦ ⟨hBA A hv, A, hA, hv⟩⟩
    rwa [P.eq_of_mem_parts hA hA' hvA (hBA A' hv)]
  rw [this, hB A hA]

/-- **Top regularity cannot be dropped.** For `0 < ε ≤ 1 / 17` there are a host, an equipartition
`P` into at least `diagonalControl3 4 ε` cells and a set `X` such that the lower skeleton of the
complex with cells `P` and one pair color is regular for the counting schedule, while the labelled
induced copies in `clique X` of the pattern on four vertices with all triples `true` differ from
the prediction by more than `ε |V| ^ 4`. The coloring approximates itself and the polyads of that
complex decompose the injective triples (`TriadicComplex3.isPolyadDecomposition_ofFinpartition`),
so among the conditions of the induced counting lemma only top regularity fails. -/
theorem exists_lt_abs_inducedCopyCount_sub_expectedInducedCount_clique {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 17) :
    ∃ (n : ℕ) (P : Finpartition (univ : Finset (Fin n))) (X : Finset (Fin n)),
      (ofFinpartition P).VertexCellsControlled (diagonalControl3 4 ε) ∧
      (ofFinpartition P).skeleton.LowerSkeletonRegular (inducedCountingSchedule3 4 ε) ∧
      ε * (n : ℝ) ^ 4 < |((clique X).inducedCopyCount (.const 4 true) : ℝ) -
        (clique X).expectedInducedCount (ofFinpartition P) (.const 4 true)| := by
  set t := diagonalControl3 4 ε
  set f := inducedCountingSchedule3 4 ε (t + 1)
  have ht : 220 ≤ t := le_diagonalControl3_four hε hε'
  have hf : 0 < f := inducedCountingSchedule3_pos 4 hε _
  -- Cells of `2 m` vertices, with `m > 1 / f`.
  set m := ⌈1 / f⌉₊ + 1
  have hfm : 1 < f * (2 * m : ℕ) := by
    have : 1 / f < m := by
      have := Nat.le_ceil (1 / f)
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith
    rw [div_lt_iff₀ hf] at this
    push_cast
    nlinarith
  obtain ⟨P, hP, hPt⟩ :=
    Finpartition.exists_equipartition_card_eq (univ : Finset (Fin (t * (2 * m)))) (n := t)
      (by omega) (by simpa using Nat.le_mul_of_pos_right t (by omega : 0 < 2 * m))
  -- Every cell has exactly `2 m` vertices, since `t` divides the host size.
  have hcard (A) (hA : A ∈ P.parts) : #A = 2 * m := by
    have hn : #(univ : Finset (Fin (t * (2 * m)))) = t * (2 * m) := by simp
    have hsmall := hP.card_large_parts_eq_mod
    rw [hn, hPt, Nat.mul_mod_right, card_eq_zero, filter_eq_empty_iff] at hsmall
    have hA' := hP.card_parts_eq_average hA
    rw [hn, hPt, Nat.mul_div_cancel_left _ (by omega)] at hA'
    refine hA'.resolve_right fun h ↦ hsmall hA ?_
    rw [Nat.mul_div_cancel_left _ (by omega), h]
  obtain ⟨X, hX⟩ := exists_two_mul_card_inter_eq (P := P) fun A hA ↦ ⟨m, by rw [hcard A hA]; ring⟩
  refine ⟨t * (2 * m), P, X, (vertexCellsControlled_ofFinpartition_iff P).2 ⟨hP, hPt.ge⟩,
    (lowerSkeletonRegular_ofFinpartition_iff P (by rw [hPt]; exact hf)).2 fun A hA ↦
      .inr (by rw [hPt, hcard A hA]; exact hfm), ?_⟩
  have hV : 220 ≤ Fintype.card (Fin (t * (2 * m))) := by
    rw [Fintype.card_fin]
    exact ht.trans (Nat.le_mul_of_pos_right t (by omega))
  have := lt_inducedCopyCount_clique_sub_expectedInducedCount hX hV hε'
  rw [Fintype.card_fin] at this
  exact this.trans_le (le_abs_self _)

end Colored3Graph

end TauCeti
