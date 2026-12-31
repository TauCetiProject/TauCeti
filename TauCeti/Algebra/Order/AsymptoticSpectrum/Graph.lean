/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Order.Defs.Unbundled
public import TauCeti.Algebra.Order.AsymptoticSpectrum.StrassenPreorder
public import TauCeti.Combinatorics.SimpleGraph.StrongProduct

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Finite graphs and the cohomomorphism preorder

On `TauCeti.FinGraph`, addition is `SimpleGraph.sum` and multiplication is
`SimpleGraph.strongProd`. The relation `TauCeti.cohomLE` orders finite graphs by the existence
of homomorphisms between their complements: `G` lies below `H` when some map of vertices sends
distinct nonadjacent vertices of `G` to distinct nonadjacent vertices of `H`.

With these operations `TauCeti.cohomLE` is a Strassen preorder
(`TauCeti.isStrassenPreorder_cohomLE`): isomorphic graphs are equivalent, which gives the
semiring identities up to equivalence; homomorphisms of complements extend along disjoint unions
and strong products; the natural number `n` is the edgeless graph on `n` vertices, and an edgeless
graph lies below another exactly when it has at most as many vertices
(`TauCeti.cohomLE_iff_card_le_of_eq_bot`); and a graph with a vertex dominates every graph after
multiplication by a large enough edgeless graph. The duality theory of Strassen preorders then
applies to graphs, which is how the Shannon capacity is described by the asymptotic spectrum of
graphs.

## Main results

* `TauCeti.antisymmRel_cohomLE_of_iso`: isomorphic graphs are equivalent for `cohomLE`.
* `TauCeti.cohomLE_add_right`, `TauCeti.cohomLE_mul_right`: `cohomLE` is compatible with
  disjoint union and strong product.
* `TauCeti.FinGraph.npowRecIso`: the `k`-th power of `G` is isomorphic to the strong power
  `G^⊠k`.
* `TauCeti.cohomLE_iff_card_le_indepNum_of_eq_bot`: an edgeless graph on `n` vertices lies below
  `H` exactly when `H` has an independent set with `n` vertices.
* `TauCeti.cohomLE_iff_card_le_of_eq_bot`: edgeless graphs are ordered by their numbers of
  vertices.
* `TauCeti.isStrassenPreorder_cohomLE`: `cohomLE` is a Strassen preorder.

## References

* J. Zuiddam, *The asymptotic spectrum of graphs and the Shannon capacity*, Combinatorica 39
  (2019), arXiv:1807.00169, §4, Lemmas 4.1 and 4.2.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Example 2.19.
-/

public section

namespace TauCeti

open SimpleGraph

/-- A `SimpleGraph` bundled with a finite vertex type. -/
structure FinGraph where
  /-- The vertex type. -/
  V : Type
  /-- A finite enumeration of the vertices. -/
  [fintype : Fintype V]
  /-- The simple graph on the vertex type `V`. -/
  G : SimpleGraph V

attribute [instance] FinGraph.fintype

namespace FinGraph

/-- Zero is the edgeless graph on `Fin 0`. -/
instance : Zero FinGraph := ⟨⟨Fin 0, ⊥⟩⟩

@[simp] theorem V_zero : (0 : FinGraph).V = Fin 0 := rfl
@[simp] theorem G_zero : (0 : FinGraph).G = ⊥ := rfl

instance : IsEmpty (0 : FinGraph).V := inferInstanceAs (IsEmpty (Fin 0))

/-- One is the edgeless graph on `Fin 1`. -/
instance : One FinGraph := ⟨⟨Fin 1, ⊥⟩⟩

@[simp] theorem V_one : (1 : FinGraph).V = Fin 1 := rfl
@[simp] theorem G_one : (1 : FinGraph).G = ⊥ := rfl

instance : Unique (1 : FinGraph).V := inferInstanceAs (Unique (Fin 1))

/-- Addition is `SimpleGraph.sum` on the sum of the vertex types. -/
instance : Add FinGraph := ⟨fun G H => ⟨G.V ⊕ H.V, G.G.sum H.G⟩⟩

@[simp] theorem V_add (G H : FinGraph) : (G + H).V = (G.V ⊕ H.V) := rfl
@[simp] theorem G_add (G H : FinGraph) : (G + H).G = G.G.sum H.G := rfl

/-- Multiplication is `SimpleGraph.strongProd` on the product of the vertex types. -/
instance : Mul FinGraph := ⟨fun G H => ⟨G.V × H.V, G.G.strongProd H.G⟩⟩

@[simp] theorem V_mul (G H : FinGraph) : (G * H).V = (G.V × H.V) := rfl
@[simp] theorem G_mul (G H : FinGraph) : (G * H).G = G.G.strongProd H.G := rfl

/-- The `k`-th power `npowRec k G` of a finite graph is isomorphic to the strong power `G^⊠k`;
the last factor of `npowRec (k + 1) G` corresponds to the last letter of a word, as in
`SimpleGraph.strongPowSuccIso`. -/
def npowRecIso (G : FinGraph) : ∀ k : ℕ, (npowRec k G).G ≃g G.G.strongPow k
  | 0 => ⟨Equiv.ofUnique (1 : FinGraph).V (Fin 0 → G.V), fun {a b} => by
      rw [Subsingleton.elim (α := (1 : FinGraph).V) a b]
      simp⟩
  | k + 1 => (Iso.strongProdCongr (npowRecIso G k) .refl).trans (G.G.strongPowSuccIso k).symm

end FinGraph

/-- `cohomLE G H` means that there is a graph homomorphism from the complement of `G` to
the complement of `H`. -/
def cohomLE (G H : FinGraph) : Prop :=
  Nonempty (G.Gᶜ →g H.Gᶜ)

/-- The relation `cohomLE` is the existence of a homomorphism between the complements. -/
@[simp]
theorem cohomLE_iff {G H : FinGraph} : cohomLE G H ↔ Nonempty (G.Gᶜ →g H.Gᶜ) :=
  Iff.rfl

/-- The relation `cohomLE` is a preorder by identity and composition of graph homomorphisms. -/
instance isPreorder_cohomLE : IsPreorder FinGraph cohomLE where
  refl G := cohomLE_iff.mpr ⟨Hom.id⟩
  trans G H K hGH hHK := by
    obtain ⟨f⟩ := cohomLE_iff.mp hGH
    obtain ⟨g⟩ := cohomLE_iff.mp hHK
    exact cohomLE_iff.mpr ⟨g.comp f⟩

variable {G H : FinGraph}

/-- A graph embedding `G ↪g H` maps distinct nonadjacent vertices to distinct nonadjacent
vertices, so `G` lies below `H`. -/
theorem cohomLE_of_embedding (f : G.G ↪g H.G) : cohomLE G H :=
  ⟨(Embedding.complEquiv f).toHom⟩

/-- Isomorphic graphs are equivalent for `cohomLE`. -/
theorem antisymmRel_cohomLE_of_iso (e : G.G ≃g H.G) : AntisymmRel cohomLE G H :=
  ⟨cohomLE_of_embedding e.toEmbedding, cohomLE_of_embedding e.symm.toEmbedding⟩

/-- A graph without vertices lies below every graph. -/
theorem cohomLE_of_isEmpty [IsEmpty G.V] (H : FinGraph) : cohomLE G H :=
  ⟨default⟩

/-- A graph lies below the graph `0` exactly when it has no vertices. -/
theorem cohomLE_zero_iff : cohomLE G 0 ↔ IsEmpty G.V :=
  ⟨fun ⟨f⟩ => (⇑f).isEmpty, fun _ => cohomLE_of_isEmpty 0⟩

/-- A graph with a vertex lies above the one-vertex graph. -/
theorem one_cohomLE_of_nonempty [Nonempty G.V] : cohomLE 1 G := by
  obtain ⟨v⟩ := ‹Nonempty G.V›
  exact cohomLE_iff.2 ⟨⟨fun _ => v, fun {a b} hab => absurd (Subsingleton.elim a b) hab.ne⟩⟩

/-- `cohomLE` is compatible with disjoint union: if `G` lies below `H`, then `G + K` lies below
`H + K`. -/
theorem cohomLE_add_right (h : cohomLE G H) (K : FinGraph) : cohomLE (G + K) (H + K) := by
  obtain ⟨f⟩ := h
  refine ⟨⟨Sum.map f id, ?_⟩⟩
  rintro (a | a) (b | b) hab
  · simpa using f.map_adj (by simpa using hab)
  · simp
  · simp
  · simpa using hab

/-- `cohomLE` is compatible with the strong product: if `G` lies below `H`, then `G * K` lies
below `H * K`. -/
theorem cohomLE_mul_right (h : cohomLE G H) (K : FinGraph) : cohomLE (G * K) (H * K) := by
  obtain ⟨f⟩ := h
  refine ⟨⟨Prod.map f id, fun {x y} hxy => ?_⟩⟩
  rw [FinGraph.G_mul, compl_strongProd_adj] at hxy ⊢
  exact hxy.imp f.map_adj id

/-- An edgeless graph on `n` vertices lies below `H` exactly when `H` has an independent set with
`n` vertices. -/
theorem cohomLE_iff_card_le_indepNum_of_eq_bot (hG : G.G = ⊥) :
    cohomLE G H ↔ Fintype.card G.V ≤ H.G.indepNum := by
  classical
  rw [cohomLE_iff, hG, compl_bot, ← cliqueNum_compl]
  refine ⟨fun ⟨f⟩ => ?_, fun h => ?_⟩
  · have hle := f.cliqueNum_le ⟨_, cliqueFree_of_card_lt (Nat.lt_succ_self (Fintype.card H.V))⟩
    rwa [cliqueNum_top, Nat.card_eq_fintype_card] at hle
  · obtain ⟨s, hs⟩ := H.Gᶜ.exists_isNClique_cliqueNum
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (h.trans hs.card_eq.ge)
    let e : G.V ≃ t := Fintype.equivOfCardEq (by rw [Fintype.card_coe, htc])
    exact ⟨⟨fun v => e v, fun {v w} hvw => hs.isClique.subset hts (e v).property (e w).property
      (Subtype.coe_injective.ne (e.injective.ne hvw))⟩⟩

/-- Edgeless graphs are ordered by their numbers of vertices. -/
theorem cohomLE_iff_card_le_of_eq_bot (hG : G.G = ⊥) (hH : H.G = ⊥) :
    cohomLE G H ↔ Fintype.card G.V ≤ Fintype.card H.V := by
  rw [cohomLE_iff_card_le_indepNum_of_eq_bot hG, hH, ← cliqueNum_compl, compl_bot, cliqueNum_top,
    Nat.card_eq_fintype_card]

namespace FinGraph

/-- The natural number `n` in `FinGraph` is an edgeless graph. -/
@[simp]
theorem G_unaryCast (n : ℕ) : (Nat.unaryCast n : FinGraph).G = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.unaryCast, G_add, ih, G_one, sum_bot_bot]

/-- The natural number `n` in `FinGraph` has `n` vertices. -/
@[simp]
theorem card_V_unaryCast (n : ℕ) : Fintype.card (Nat.unaryCast n : FinGraph).V = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.unaryCast, Fintype.card_congr' (V_add _ _), Fintype.card_sum, ih,
      Fintype.card_congr' V_one, Fintype.card_fin]

end FinGraph

/-- `cohomLE` orders the natural numbers in `FinGraph` as `ℕ` does. -/
theorem unaryCast_cohomLE_unaryCast_iff {m n : ℕ} :
    cohomLE (Nat.unaryCast m) (Nat.unaryCast n) ↔ m ≤ n := by
  rw [cohomLE_iff_card_le_of_eq_bot (FinGraph.G_unaryCast m) (FinGraph.G_unaryCast n),
    FinGraph.card_V_unaryCast, FinGraph.card_V_unaryCast]

/-- `cohomLE` is Archimedean: if `H` has a vertex, then `G` lies below the strong product of the
edgeless graph on `|V(G)|` vertices with `H`. -/
theorem cohomLE_unaryCast_mul_of_nonempty (G : FinGraph) [Nonempty H.V] :
    cohomLE G (Nat.unaryCast (Fintype.card G.V) * H) := by
  obtain ⟨h₀⟩ := ‹Nonempty H.V›
  let e : G.V ≃ (Nat.unaryCast (Fintype.card G.V) : FinGraph).V :=
    Fintype.equivOfCardEq (FinGraph.card_V_unaryCast _).symm
  refine ⟨⟨fun v => (e v, h₀), fun {v w} hvw => ?_⟩⟩
  rw [FinGraph.G_mul, compl_strongProd_adj, FinGraph.G_unaryCast, compl_bot, top_adj]
  exact Or.inl (e.injective.ne hvw.ne)

/-- **Zuiddam.** Finite graphs with disjoint union, strong product and the cohomomorphism preorder
`cohomLE` form a Strassen preorder. -/
theorem isStrassenPreorder_cohomLE : IsStrassenPreorder cohomLE where
  refl_le := isPreorder_cohomLE.refl
  trans_le _ _ _ := isPreorder_cohomLE.trans _ _ _
  add_comm_le a b := cohomLE_of_embedding (Iso.sumComm (G := a.G) (H := b.G)).toEmbedding
  add_assoc_equiv a b c :=
    antisymmRel_cohomLE_of_iso (Iso.sumAssoc (G := a.G) (H := b.G) (I := c.G))
  zero_add_equiv a := antisymmRel_cohomLE_of_iso <|
    (Iso.sumComm (G := (0 : FinGraph).G) (H := a.G)).trans (Iso.sumEmpty a.G _)
  mul_comm_le a b := cohomLE_of_embedding (strongProdComm a.G b.G).toEmbedding
  mul_assoc_equiv a b c := antisymmRel_cohomLE_of_iso (strongProdAssoc a.G b.G c.G)
  one_mul_equiv a := antisymmRel_cohomLE_of_iso (uniqueStrongProd (1 : FinGraph).G a.G)
  zero_mul_equiv a :=
    have : IsEmpty (0 * a).V := inferInstanceAs (IsEmpty (Fin 0 × a.V))
    ⟨cohomLE_of_isEmpty 0, cohomLE_of_isEmpty _⟩
  mul_add_equiv a b c := antisymmRel_cohomLE_of_iso (Iso.strongProdSumDistrib a.G b.G c.G)
  add_right_mono _ _ c h := cohomLE_add_right h c
  mul_right_mono _ _ c h := cohomLE_mul_right h c
  unaryCast_le_iff _ _ := unaryCast_cohomLE_unaryCast_iff
  exists_le_unaryCast_mul a b hb :=
    have : Nonempty b.V := not_isEmpty_iff.1 (mt cohomLE_zero_iff.2 hb)
    ⟨_, cohomLE_unaryCast_mul_of_nonempty a⟩

end TauCeti
