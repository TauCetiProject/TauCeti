/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# The strong product and strong powers of simple graphs

The strong product `G ⊠ H` of graphs `G` on `V` and `H` on `W` is the graph on `V × W` in which
distinct pairs `(a, b)` and `(a', b')` are adjacent when `a = a'` or `a ~ a'`, and `b = b'` or
`b ~ b'`: the reflexive closures of the adjacency relations multiply
(`SimpleGraph.eq_or_strongProd_adj_iff`). It contains the box product `G □ H`, and in addition
relates pairs that move along an edge in both coordinates at once. The `k`-th strong power
`SimpleGraph.strongPow G k` is the graph on words `Fin k → V` in which distinct words are
adjacent when in every coordinate their letters are equal or adjacent.

If the vertices of `G` are the letters of a channel and adjacency means that two letters can be
confused, then two words of length `k` can be confused exactly when they are adjacent or equal in
`strongPow G k`, so the independent sets of the strong powers are the codes of length `k` that
can be decoded without error. Concatenating such codes gives a code of the sum of the lengths,
which is the supermultiplicativity
`α(strongPow G a) α(strongPow G b) ≤ α(strongPow G (a + b))` of the independence numbers
(`SimpleGraph.indepNum_mul_le_indepNum_strongPow_add`) on which Shannon's zero-error capacity
rests. The strong product is also the product under which Lovász's theta function is
multiplicative.

## Main definitions

* `SimpleGraph.strongProd G H`, written `G ⊠ H` (scoped in `SimpleGraph`): the strong product.
* `SimpleGraph.strongPow G k`: the `k`-th strong power, on `Fin k → V`.
* `SimpleGraph.Iso.strongProdCongr`: isomorphisms of the factors give an isomorphism of strong
  products.
* `SimpleGraph.strongProdComm`, `SimpleGraph.strongProdAssoc`, `SimpleGraph.uniqueStrongProd`,
  `SimpleGraph.Iso.strongProdSumDistrib`: the strong product is commutative and associative up to
  isomorphism, has the graph on a one-point type as a unit, and distributes over disjoint sums.
* `SimpleGraph.Iso.strongPowCongr`: an isomorphism of graphs gives an isomorphism of their strong
  powers.
* `SimpleGraph.strongPowAddIso`, `SimpleGraph.strongPowOneIso`, `SimpleGraph.strongPowSuccIso`:
  `strongPow G (a + b) ≃g strongPow G a ⊠ strongPow G b`, `strongPow G 1 ≃g G` and
  `strongPow G (k + 1) ≃g strongPow G k ⊠ G` (splitting off the last letter).

## Main results

* `SimpleGraph.eq_or_strongProd_adj_iff`: two pairs are equal or adjacent in `G ⊠ H` exactly when
  they are equal or adjacent in each coordinate.
* `SimpleGraph.boxProd_le_strongProd`: the box product is a subgraph of the strong product.
* `SimpleGraph.compl_strongProd_adj`: two pairs are adjacent in the complement of `G ⊠ H` exactly
  when they are adjacent in the complement of `G` or of `H` in some coordinate.
* `SimpleGraph.top_strongProd_top`, `SimpleGraph.bot_strongProd_bot`: the strong product of
  complete graphs is complete and that of edgeless graphs is edgeless.
* `SimpleGraph.isContained_strongProd_top_iff`: `G` is contained in the strong product of `H` with a
  complete graph on `q` vertices exactly when some map from `G` to `H` has fibres of at most `q`
  elements and sends the ends of every edge to equal or adjacent vertices.
* `SimpleGraph.degree_strongProd`, `SimpleGraph.IsRegularOfDegree.strongProd`: a vertex `(a, b)`
  of `G ⊠ H` has degree `(deg a + 1)(deg b + 1) - 1`.
* `SimpleGraph.strongPow_zero`: the strong power `strongPow G 0`, on the one empty word, has no
  edge.
* `SimpleGraph.IsIndepSet.strongProd`, `SimpleGraph.indepNum_mul_le_indepNum_strongProd`:
  products of independent sets are independent, so `α(G) α(H) ≤ α(G ⊠ H)`.
* `SimpleGraph.IsClique.strongProd`, `SimpleGraph.IsClique.image_fst_of_strongProd`,
  `SimpleGraph.IsClique.image_snd_of_strongProd`: products of cliques are cliques, and the
  projections of a clique of `G ⊠ H` are cliques.
* `SimpleGraph.IsIndepSet.image2_append`,
  `SimpleGraph.indepNum_mul_le_indepNum_strongPow_add`: concatenations of independent sets of
  strong powers are independent, so
  `α(strongPow G a) α(strongPow G b) ≤ α(strongPow G (a + b))`.
* `SimpleGraph.indepNum_strongPow_le_natCard_pow`: `α(strongPow G k) ≤ nᵏ` on `n` vertices.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §20.
* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2
  (1956), 8–19.
-/

public section

open Finset

namespace SimpleGraph

variable {V W V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {G' : SimpleGraph V'} {H' : SimpleGraph W'} {G₂ : SimpleGraph V} {H₂ : SimpleGraph W}

/-! ### The strong product -/

/-- The strong product of `G` and `H`, on `V × W`: distinct pairs `x` and `y` are adjacent when
`x.1 = y.1` or `G.Adj x.1 y.1`, and `x.2 = y.2` or `H.Adj x.2 y.2`. -/
def strongProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm.symm _ _ h := ⟨h.1.symm, h.2.1.imp Eq.symm G.adj_symm, h.2.2.imp Eq.symm H.adj_symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- The strong product of simple graphs. -/
scoped infixl:70 " ⊠ " => strongProd

@[simp]
theorem strongProd_adj {x y : V × W} :
    (G ⊠ H).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2) :=
  Iff.rfl

/-- Two pairs are equal or adjacent in the strong product exactly when they are equal or adjacent
in each coordinate: the strong product multiplies the reflexive closures of the adjacency
relations. -/
theorem eq_or_strongProd_adj_iff {x y : V × W} :
    x = y ∨ (G ⊠ H).Adj x y ↔ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2) := by
  rw [strongProd_adj]
  by_cases h : x = y <;> simp [h]

theorem strongProd_adj_left {a₁ a₂ : V} {b : W} : (G ⊠ H).Adj (a₁, b) (a₂, b) ↔ G.Adj a₁ a₂ := by
  simp only [strongProd_adj, ne_eq, Prod.mk.injEq, and_true, true_or]
  exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨h.ne, Or.inr h⟩⟩

theorem strongProd_adj_right {a : V} {b₁ b₂ : W} : (G ⊠ H).Adj (a, b₁) (a, b₂) ↔ H.Adj b₁ b₂ := by
  simp only [strongProd_adj, ne_eq, Prod.mk.injEq, true_and, true_or]
  exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨h.ne, Or.inr h⟩⟩

instance [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G ⊠ H).Adj :=
  fun _ _ => decidable_of_iff' _ strongProd_adj

/-- The box product is a subgraph of the strong product. -/
theorem boxProd_le_strongProd : G □ H ≤ G ⊠ H := by
  rintro x y (⟨h, h₂⟩ | ⟨h, h₁⟩)
  · exact ⟨fun hxy => h.ne (congrArg Prod.fst hxy), Or.inr h, Or.inl h₂⟩
  · exact ⟨fun hxy => h.ne (congrArg Prod.snd hxy), Or.inl h₁, Or.inr h⟩

/-- The strong product is monotone in both factors. -/
theorem strongProd_mono (hG : G ≤ G₂) (hH : H ≤ H₂) : G ⊠ H ≤ G₂ ⊠ H₂ :=
  fun _ _ h => ⟨h.1, h.2.1.imp_right (@hG _ _), h.2.2.imp_right (@hH _ _)⟩

/-- The strong product of complete graphs is complete. -/
@[simp]
theorem top_strongProd_top : (⊤ : SimpleGraph V) ⊠ (⊤ : SimpleGraph W) = ⊤ := by
  ext x y
  simp only [strongProd_adj, top_adj]
  exact ⟨And.left, fun h => ⟨h, em _, em _⟩⟩

/-- The strong product of edgeless graphs is edgeless. -/
@[simp]
theorem bot_strongProd_bot : (⊥ : SimpleGraph V) ⊠ (⊥ : SimpleGraph W) = ⊥ := by
  ext x y
  simp only [strongProd_adj, bot_adj, or_false, iff_false, not_and]
  exact fun hxy h₁ h₂ => hxy (Prod.ext h₁ h₂)

/-- A graph `G` is isomorphic to a subgraph of the strong product of `H` with a finite complete
graph on `U` exactly when there is a map from the vertices of `G` to those of `H` that sends the
ends of every edge to equal or adjacent vertices and whose fibres have at most as many elements as
`U`. -/
theorem isContained_strongProd_top_iff {U : Type*} [Finite U] :
    G ⊑ H ⊠ (⊤ : SimpleGraph U) ↔ ∃ f : V → W,
      (∀ ⦃u v⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) ∧
        ∀ w, (f ⁻¹' {w}).encard ≤ ENat.card U := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun v ↦ (e v).1, fun u v h ↦ (e.toHom.map_adj h).2.1, fun w ↦ ?_⟩
    refine ENat.card_le_card_of_injective (f := fun v ↦ (e v).2) fun u v h ↦ ?_
    exact Subtype.ext (e.injective (Prod.ext (u.property.trans v.property.symm) h))
  · rintro ⟨f, hadj, hf⟩
    have key (w : W) : Nonempty (f ⁻¹' {w} ↪ U) := by
      have := Fintype.ofFinite U
      have hw := (hf w).trans_eq (ENat.card_eq_coe_fintype_card)
      have := (Set.finite_of_encard_le_coe hw).fintype
      refine Function.Embedding.nonempty_of_card_le ?_
      rwa [← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, Nat.cast_le] at hw
    let g (w : W) : f ⁻¹' {w} ↪ U := (key w).some
    have hg' {w w' : W} (h : w = w') {u v : V} (hu : f u = w) (hv : f v = w')
        (huv : g w ⟨u, hu⟩ = g w' ⟨v, hv⟩) : u = v := by
      subst h
      exact congrArg Subtype.val ((g w).injective huv)
    have hg {u v : V} (h : f u = f v) (huv : g (f u) ⟨u, rfl⟩ = g (f v) ⟨v, rfl⟩) : u = v :=
      hg' h rfl rfl huv
    refine ⟨⟨⟨fun v ↦ (f v, g (f v) ⟨v, rfl⟩), fun {u v} h ↦ ?_⟩, fun u v h ↦ ?_⟩⟩
    · exact strongProd_adj.2 ⟨fun he ↦ h.ne (hg (congrArg Prod.fst he) (congrArg Prod.snd he)),
        hadj h, em _⟩
    · exact hg (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Isomorphisms of the factors give an isomorphism of the strong products. -/
def Iso.strongProdCongr (e : G ≃g G') (f : H ≃g H') : G ⊠ H ≃g G' ⊠ H' where
  toEquiv := e.toEquiv.prodCongr f.toEquiv
  map_rel_iff' {x y} := by
    simp only [Equiv.prodCongr_apply, Prod.map, strongProd_adj, ne_eq, RelIso.coe_fn_toEquiv,
      Iso.map_adj_iff, Prod.ext_iff, EmbeddingLike.apply_eq_iff_eq]

@[simp]
theorem Iso.strongProdCongr_apply (e : G ≃g G') (f : H ≃g H') (x : V × W) :
    e.strongProdCongr f x = (e x.1, f x.2) :=
  (rfl)

@[simp]
theorem Iso.strongProdCongr_symm_apply (e : G ≃g G') (f : H ≃g H') (x : V' × W') :
    (e.strongProdCongr f).symm x = (e.symm x.1, f.symm x.2) :=
  (rfl)

/-- Two pairs are adjacent in the complement of `G ⊠ H` exactly when they are adjacent in the
complement of `G` in the first coordinate or in the complement of `H` in the second: distinct
nonadjacent pairs are those that are distinct and nonadjacent in some coordinate. -/
theorem compl_strongProd_adj {x y : V × W} :
    (G ⊠ H)ᶜ.Adj x y ↔ Gᶜ.Adj x.1 y.1 ∨ Hᶜ.Adj x.2 y.2 := by
  have h := (eq_or_strongProd_adj_iff (G := G) (H := H) (x := x) (y := y)).not
  simp only [not_or, not_and_or] at h
  simp only [compl_adj, ne_eq]
  tauto

variable (G H) in
/-- The strong product is commutative up to isomorphism: `Equiv.prodComm` as a graph
isomorphism. -/
def strongProdComm : G ⊠ H ≃g H ⊠ G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' {x y} := by
    simp only [Equiv.prodComm_apply, strongProd_adj, ne_eq, Prod.ext_iff, Prod.fst_swap,
      Prod.snd_swap]
    tauto

@[simp]
theorem strongProdComm_apply (x : V × W) : strongProdComm G H x = x.swap :=
  (rfl)

@[simp]
theorem strongProdComm_symm_apply (x : W × V) : (strongProdComm G H).symm x = x.swap :=
  (rfl)

variable (G H) in
/-- The strong product is associative up to isomorphism: `Equiv.prodAssoc` as a graph
isomorphism. -/
def strongProdAssoc {U : Type*} (K : SimpleGraph U) : G ⊠ H ⊠ K ≃g G ⊠ (H ⊠ K) where
  toEquiv := Equiv.prodAssoc V W U
  map_rel_iff' {x y} := by
    simp only [Equiv.prodAssoc_apply, strongProd_adj, ne_eq, Prod.ext_iff]
    tauto

@[simp]
theorem strongProdAssoc_apply {U : Type*} (K : SimpleGraph U) (x : (V × W) × U) :
    strongProdAssoc G H K x = (x.1.1, (x.1.2, x.2)) :=
  (rfl)

@[simp]
theorem strongProdAssoc_symm_apply {U : Type*} (K : SimpleGraph U) (x : V × (W × U)) :
    (strongProdAssoc G H K).symm x = ((x.1, x.2.1), x.2.2) :=
  (rfl)

/-- The strong product with a graph on a one-point type is isomorphic to the other factor:
`Equiv.uniqueProd` as a graph isomorphism. -/
def uniqueStrongProd {U : Type*} [Unique U] (K : SimpleGraph U) (G : SimpleGraph V) :
    K ⊠ G ≃g G where
  toEquiv := Equiv.uniqueProd V U
  map_rel_iff' {x y} := by
    have h₁ : x.1 = y.1 := Subsingleton.elim _ _
    simp only [Equiv.uniqueProd_apply, strongProd_adj, ne_eq, Prod.ext_iff, h₁, true_and,
      true_or]
    exact ⟨fun h => ⟨h.ne, Or.inr h⟩, fun h => h.2.resolve_left h.1⟩

@[simp]
theorem uniqueStrongProd_apply {U : Type*} [Unique U] (K : SimpleGraph U) (G : SimpleGraph V)
    (x : U × V) : uniqueStrongProd K G x = x.2 :=
  (rfl)

@[simp]
theorem uniqueStrongProd_symm_apply {U : Type*} [Unique U] (K : SimpleGraph U)
    (G : SimpleGraph V) (v : V) : (uniqueStrongProd K G).symm v = (default, v) :=
  (rfl)

/-- The strong product distributes over the disjoint sum of graphs: `Equiv.prodSumDistrib` as a
graph isomorphism. -/
def Iso.strongProdSumDistrib {W₁ W₂ : Type*} (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) : G ⊠ (H₁ ⊕g H₂) ≃g G ⊠ H₁ ⊕g G ⊠ H₂ where
  toEquiv := Equiv.prodSumDistrib V W₁ W₂
  map_rel_iff' {x y} := by
    obtain ⟨a, b | b⟩ := x <;> obtain ⟨c, d | d⟩ := y <;> simp

@[simp]
theorem Iso.strongProdSumDistrib_apply {W₁ W₂ : Type*} (G : SimpleGraph V) (H₁ : SimpleGraph W₁)
    (H₂ : SimpleGraph W₂) (x : V × (W₁ ⊕ W₂)) :
    Iso.strongProdSumDistrib G H₁ H₂ x = Equiv.prodSumDistrib V W₁ W₂ x :=
  (rfl)

@[simp]
theorem Iso.strongProdSumDistrib_symm_apply {W₁ W₂ : Type*} (G : SimpleGraph V)
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (x : V × W₁ ⊕ V × W₂) :
    (Iso.strongProdSumDistrib G H₁ H₂).symm x = (Equiv.prodSumDistrib V W₁ W₂).symm x :=
  (rfl)

/-! ### Neighbourhoods and degrees -/

instance strongProdFintypeNeighborSet [DecidableEq V] [DecidableEq W] (x : V × W)
    [Fintype (G.neighborSet x.1)] [Fintype (H.neighborSet x.2)] :
    Fintype ((G ⊠ H).neighborSet x) :=
  Fintype.ofFinset
    (((insert x.1 (G.neighborFinset x.1)) ×ˢ (insert x.2 (H.neighborFinset x.2))).erase x)
    fun y => by
      simp only [mem_neighborSet, strongProd_adj, mem_erase, mem_product, mem_insert,
        mem_neighborFinset, ne_eq]
      rw [eq_comm (a := y), eq_comm (a := y.1), eq_comm (a := y.2)]

/-- The neighbours of `x` in `G ⊠ H` are the pairs, other than `x`, whose coordinates are equal or
adjacent to those of `x`. -/
theorem neighborFinset_strongProd [DecidableEq V] [DecidableEq W] (x : V × W)
    [Fintype (G.neighborSet x.1)] [Fintype (H.neighborSet x.2)]
    [Fintype ((G ⊠ H).neighborSet x)] :
    (G ⊠ H).neighborFinset x =
      ((insert x.1 (G.neighborFinset x.1)) ×ˢ (insert x.2 (H.neighborFinset x.2))).erase x :=
  (@Set.toFinset_congr _ _ _ _ (strongProdFintypeNeighborSet x) rfl).trans
    (Set.toFinset_ofFinset _ _)

/-- A vertex `(a, b)` of the strong product has degree `(deg a + 1)(deg b + 1) - 1`. -/
theorem degree_strongProd (x : V × W) [Fintype (G.neighborSet x.1)]
    [Fintype (H.neighborSet x.2)] [Fintype ((G ⊠ H).neighborSet x)] :
    (G ⊠ H).degree x = (G.degree x.1 + 1) * (H.degree x.2 + 1) - 1 := by
  classical
  simp only [← card_neighborFinset_eq_degree, neighborFinset_strongProd]
  simp [card_product, card_erase_of_mem, card_insert_of_notMem]

/-- If `G` is `r`-regular and `H` is `s`-regular, then `G ⊠ H` is
`((r + 1)(s + 1) - 1)`-regular. -/
theorem IsRegularOfDegree.strongProd [LocallyFinite G] [LocallyFinite H]
    [LocallyFinite (G ⊠ H)] {r s : ℕ} (hG : G.IsRegularOfDegree r) (hH : H.IsRegularOfDegree s) :
    (G ⊠ H).IsRegularOfDegree ((r + 1) * (s + 1) - 1) := fun x => by
  rw [degree_strongProd, hG x.1, hH x.2]

/-! ### Independent sets -/

/-- The product of an independent set of `G` and an independent set of `H` is an independent set
of `G ⊠ H`. -/
theorem IsIndepSet.strongProd {s : Set V} {t : Set W} (hs : G.IsIndepSet s)
    (ht : H.IsIndepSet t) : (G ⊠ H).IsIndepSet (s ×ˢ t) := by
  rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ hxy ⟨-, h₁, h₂⟩
  have h₁ : x.1 = y.1 := h₁.resolve_right fun h => hs hx₁ hy₁ h.ne h
  have h₂ : x.2 = y.2 := h₂.resolve_right fun h => ht hx₂ hy₂ h.ne h
  exact hxy (Prod.ext h₁ h₂)

/-- The independence number is supermultiplicative under the strong product:
`α(G) α(H) ≤ α(G ⊠ H)`. -/
theorem indepNum_mul_le_indepNum_strongProd [Finite V] [Finite W] :
    G.indepNum * H.indepNum ≤ (G ⊠ H).indepNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨t, ht⟩ := H.exists_isNIndepSet_indepNum
  rw [← hs.card_eq, ← ht.card_eq, ← card_product]
  refine IsIndepSet.card_le_indepNum ?_
  rw [coe_product]
  exact hs.isIndepSet.strongProd ht.isIndepSet

/-! ### Cliques -/

/-- The product of a clique of `G` and a clique of `H` is a clique of `G ⊠ H`. -/
theorem IsClique.strongProd {s : Set V} {t : Set W} (hs : G.IsClique s) (ht : H.IsClique t) :
    (G ⊠ H).IsClique (s ×ˢ t) := fun _ hx _ hy hxy =>
  strongProd_adj.2
    ⟨hxy, or_iff_not_imp_left.2 (hs hx.1 hy.1), or_iff_not_imp_left.2 (ht hx.2 hy.2)⟩

/-- The first projection of a clique of `G ⊠ H` is a clique of `G`. -/
theorem IsClique.image_fst_of_strongProd {s : Set (V × W)} (hs : (G ⊠ H).IsClique s) :
    G.IsClique (Prod.fst '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  exact (strongProd_adj.1 (hs hx hy fun h => hxy (congrArg _ h))).2.1.resolve_left hxy

/-- The second projection of a clique of `G ⊠ H` is a clique of `H`. -/
theorem IsClique.image_snd_of_strongProd {s : Set (V × W)} (hs : (G ⊠ H).IsClique s) :
    H.IsClique (Prod.snd '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  exact (strongProd_adj.1 (hs hx hy fun h => hxy (congrArg _ h))).2.2.resolve_left hxy

/-! ### Strong powers -/

/-- The `k`-th strong power of `G`, on words `Fin k → V`: distinct words `x` and `y` are adjacent
when for every `i` the letters `x i` and `y i` are equal or adjacent. -/
def strongPow (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm.symm _ _ h := ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm G.adj_symm⟩
  loopless.irrefl _ h := h.1 rfl

@[simp]
theorem strongPow_adj {k : ℕ} {x y : Fin k → V} :
    (G.strongPow k).Adj x y ↔ x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i) :=
  Iff.rfl

/-- Two words are equal or adjacent in the strong power exactly when their letters are equal or
adjacent in every coordinate. -/
theorem eq_or_strongPow_adj_iff {k : ℕ} {x y : Fin k → V} :
    x = y ∨ (G.strongPow k).Adj x y ↔ ∀ i, x i = y i ∨ G.Adj (x i) (y i) := by
  rw [strongPow_adj]
  by_cases h : x = y <;> simp [h]

instance [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} : DecidableRel (G.strongPow k).Adj :=
  fun _ _ => decidable_of_iff' _ strongPow_adj

/-- The strong power `strongPow G 0` lives on the single empty word and has no edge. -/
@[simp]
theorem strongPow_zero (G : SimpleGraph V) : G.strongPow 0 = ⊥ := by
  ext x y
  simp [Subsingleton.elim x y]

/-- The strong powers of a complete graph are complete. -/
@[simp]
theorem strongPow_top (k : ℕ) : (⊤ : SimpleGraph V).strongPow k = ⊤ := by
  ext x y
  simp only [strongPow_adj, top_adj]
  exact ⟨And.left, fun h => ⟨h, fun _ => em _⟩⟩

/-- The strong powers of an edgeless graph are edgeless. -/
@[simp]
theorem strongPow_bot (k : ℕ) : (⊥ : SimpleGraph V).strongPow k = ⊥ := by
  ext x y
  simp only [strongPow_adj, bot_adj, or_false, iff_false, not_and]
  exact fun hxy h => hxy (funext h)

/-- Each strong power is monotone in the graph. -/
theorem strongPow_mono (hG : G ≤ G₂) (k : ℕ) : G.strongPow k ≤ G₂.strongPow k :=
  fun _ _ h => ⟨h.1, fun i => (h.2 i).imp_right (@hG _ _)⟩

/-- An isomorphism of graphs gives an isomorphism of their strong powers, by applying it to every
letter of a word. -/
def Iso.strongPowCongr (e : G ≃g G') (k : ℕ) : G.strongPow k ≃g G'.strongPow k where
  toEquiv := Equiv.piCongrRight fun _ => e.toEquiv
  map_rel_iff' {x y} := by
    simp only [strongPow_adj, (Equiv.injective _).ne_iff, Equiv.piCongrRight_apply, Pi.map_apply,
      RelIso.coe_fn_toEquiv, Iso.map_adj_iff, EmbeddingLike.apply_eq_iff_eq]

@[simp]
theorem Iso.strongPowCongr_apply (e : G ≃g G') (k : ℕ) (x : Fin k → V) :
    e.strongPowCongr k x = fun i => e (x i) :=
  (rfl)

@[simp]
theorem Iso.strongPowCongr_symm_apply (e : G ≃g G') (k : ℕ) (x : Fin k → V') :
    (e.strongPowCongr k).symm x = fun i => e.symm (x i) :=
  (rfl)

variable (G) in
/-- The strong power `strongPow G (a + b)` is the strong product of `strongPow G a` and
`strongPow G b`: a word of length `a + b` is split into its first `a` and its last `b` letters. -/
def strongPowAddIso (a b : ℕ) : G.strongPow (a + b) ≃g G.strongPow a ⊠ G.strongPow b where
  toEquiv := (Fin.appendEquiv a b).symm
  map_rel_iff' {x y} := by
    rw [strongProd_adj, eq_or_strongPow_adj_iff, eq_or_strongPow_adj_iff, strongPow_adj,
      Fin.forall_fin_add, Equiv.injective _ |>.ne_iff]
    simp

@[simp]
theorem strongPowAddIso_apply (a b : ℕ) (x : Fin (a + b) → V) :
    G.strongPowAddIso a b x = (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j)) :=
  (rfl)

@[simp]
theorem strongPowAddIso_symm_apply (a b : ℕ) (x : (Fin a → V) × (Fin b → V)) :
    (G.strongPowAddIso a b).symm x = Fin.append x.1 x.2 :=
  (rfl)

variable (G) in
/-- The strong power `strongPow G 1` is isomorphic to `G`, by reading off the single letter of a
word. -/
def strongPowOneIso : G.strongPow 1 ≃g G where
  toEquiv := Equiv.funUnique (Fin 1) V
  map_rel_iff' {x y} := by
    simp only [strongPow_adj, Equiv.funUnique_apply, Fin.forall_fin_one, ne_eq, funext_iff,
      Fin.default_eq_zero]
    exact ⟨fun h => ⟨h.ne, Or.inr h⟩, fun h => h.2.resolve_left h.1⟩

@[simp]
theorem strongPowOneIso_apply (x : Fin 1 → V) : G.strongPowOneIso x = x 0 :=
  (rfl)

@[simp]
theorem strongPowOneIso_symm_apply (v : V) : G.strongPowOneIso.symm v = fun _ => v :=
  (rfl)

variable (G) in
/-- The strong power `strongPow G (k + 1)` is the strong product of `strongPow G k` and `G`, by
splitting off the last letter of a word. -/
def strongPowSuccIso (k : ℕ) : G.strongPow (k + 1) ≃g G.strongPow k ⊠ G :=
  (G.strongPowAddIso k 1).trans (Iso.strongProdCongr .refl G.strongPowOneIso)

@[simp]
theorem strongPowSuccIso_apply (k : ℕ) (x : Fin (k + 1) → V) :
    G.strongPowSuccIso k x = (Fin.init x, x (Fin.last k)) := by
  ext i
  · simp [strongPowSuccIso, Fin.init, Fin.castSucc]
  · simp only [strongPowSuccIso, RelIso.trans_apply, strongPowAddIso_apply,
      Iso.strongProdCongr_apply, strongPowOneIso_apply]
    exact congrArg x (Fin.ext (by simp))

@[simp]
theorem strongPowSuccIso_symm_apply (k : ℕ) (x : (Fin k → V) × V) :
    (G.strongPowSuccIso k).symm x = Fin.snoc x.1 x.2 := by
  simp [strongPowSuccIso, Fin.append_right_eq_snoc]

/-- Concatenating the words of an independent set of `strongPow G a` with those of an independent
set of `strongPow G b` gives an independent set of `strongPow G (a + b)`. -/
theorem IsIndepSet.image2_append {a b : ℕ} {s : Set (Fin a → V)} {t : Set (Fin b → V)}
    (hs : (G.strongPow a).IsIndepSet s) (ht : (G.strongPow b).IsIndepSet t) :
    (G.strongPow (a + b)).IsIndepSet (Set.image2 Fin.append s t) := by
  have he : Function.uncurry Fin.append = (G.strongPowAddIso a b).symm :=
    funext fun x => (strongPowAddIso_symm_apply a b x).symm
  rw [isIndepSet_iff_isAntichain_adj, ← Set.image_uncurry_prod, he]
  exact ((isIndepSet_iff_isAntichain_adj _).1 (hs.strongProd ht)).image_relEmbedding
    (G.strongPowAddIso a b).symm.toEmbedding

/-- The independence numbers of the strong powers are supermultiplicative:
`α(strongPow G a) α(strongPow G b) ≤ α(strongPow G (a + b))`. It is the bound for strong
products, transported along `strongPowAddIso`. -/
theorem indepNum_mul_le_indepNum_strongPow_add [Finite V] (a b : ℕ) :
    (G.strongPow a).indepNum * (G.strongPow b).indepNum ≤ (G.strongPow (a + b)).indepNum :=
  indepNum_mul_le_indepNum_strongProd.trans_eq (indepNum_congr (G.strongPowAddIso a b)).symm

variable (G) in
/-- The independence number of the `k`-th strong power is at most `nᵏ`, with `n = Nat.card V`:
there are `nᵏ` words of length `k`. -/
theorem indepNum_strongPow_le_natCard_pow [Finite V] (k : ℕ) :
    (G.strongPow k).indepNum ≤ Nat.card V ^ k := by
  rw [← cliqueNum_compl]
  exact (cliqueNum_le_natCard _).trans_eq (by rw [Nat.card_fun, Nat.card_fin])

end SimpleGraph
