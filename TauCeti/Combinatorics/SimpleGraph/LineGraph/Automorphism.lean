/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Defs
public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LineGraph.Whitney
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Automorphisms of line graphs

Every automorphism `φ` of a graph `G` induces an automorphism of its line graph `L(G)`, sending
the edge `e` to `Sym2.map φ e`. Bundled, this is the group homomorphism
`SimpleGraph.lineGraphAutHom G : (G ≃g G) →* (G.lineGraph ≃g G.lineGraph)`. Whitney's automorphism
theorem says that for a preconnected graph (finite or infinite) other than `K₂`, `K₄`, the diamond
and the paw, this homomorphism is an isomorphism (`SimpleGraph.bijective_lineGraphAutHom` and
`SimpleGraph.lineGraphAutEquiv`).

For injectivity (`SimpleGraph.injective_lineGraphAutHom`), only `K₂` must be excluded: a vertex
with two distinct neighbours `u`, `w` is the only common point of the edges to `u` and to `w`, so
it is fixed; a vertex of degree one is the other endpoint of an edge whose far endpoint has a
second neighbour, unless the graph is `K₂`. For `K₂` the swap of the two vertices fixes the only
edge.

For surjectivity (`SimpleGraph.surjective_lineGraphAutHom`), only `K₄`, the diamond and the paw
must be excluded: if an automorphism `φ` of `L(G)` fails to preserve stars, it sends a `3`-star at
some vertex `v` onto a triangle, which forces every edge of `G` to be one of the three spokes at
`v` or a chord between their outer endpoints. Since `G` has a triangle, at least one chord is
present, so `G` is `pawGraph`, `diamondGraph` or `K₄`. Otherwise both `φ` and `φ.symm` preserve
stars, and `SimpleGraph.Iso.ofStarPreserving` recovers a vertex automorphism inducing `φ`. Each of
`K₄`, `diamondGraph` and `pawGraph` admits an automorphism of its line graph swapping two
non-adjacent twin edges and carrying a `3`-star onto a triangle, so none of the three hypotheses
can be dropped.

## Main definitions

* `SimpleGraph.lineGraphAutHom G`: the homomorphism `Aut G → Aut L(G)` given by
  `SimpleGraph.Iso.lineGraph`.
* `SimpleGraph.lineGraphAutEquiv`: the group isomorphism `Aut G ≃* Aut L(G)` for a preconnected
  graph not isomorphic to `K₂`, `K₄`, the diamond or the paw.

## Main results

* `SimpleGraph.lineGraphAutHom_apply`: the image of `φ` is `SimpleGraph.Iso.lineGraph φ`, which
  sends the edge `e` to `Sym2.map φ e` (`SimpleGraph.Iso.coe_lineGraph_apply`).
* `SimpleGraph.lineGraphAutHom_eq_one_iff`: the kernel consists of the automorphisms fixing every
  edge.
* `SimpleGraph.injective_lineGraphAutHom`: for a preconnected graph not isomorphic to `K₂` the
  homomorphism is injective.
* `SimpleGraph.Iso.starPreserving_of_preconnected`: for a preconnected graph not isomorphic to
  `K₄`, the diamond or the paw, every automorphism of `L(G)` preserves stars.
* `SimpleGraph.surjective_lineGraphAutHom`: for a preconnected graph not isomorphic to `K₄`, the
  diamond or the paw, the homomorphism is surjective.
* `SimpleGraph.bijective_lineGraphAutHom`: Whitney's automorphism theorem: for a preconnected
  graph not isomorphic to `K₂`, `K₄`, the diamond or the paw, `lineGraphAutHom` is bijective.
* `SimpleGraph.not_injective_lineGraphAutHom_top_fin_two`: for `K₂` injectivity fails.
* `SimpleGraph.not_surjective_lineGraphAutHom_top_fin_four`,
  `SimpleGraph.not_surjective_lineGraphAutHom_diamondGraph`,
  `SimpleGraph.not_surjective_lineGraphAutHom_pawGraph`: for `K₄`, the diamond and the paw,
  surjectivity fails.

## References

* H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932),
  150–168.
* U. Knauer and K. Knauer, *Algebraic Graph Theory*, 2nd ed., De Gruyter Studies in Mathematics
  41, De Gruyter, 2019, Section 7.1, Corollary 7.1.5 and Theorem 7.1.6, p. 138.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The homomorphism from the automorphism group of `G` to that of its line graph, sending an
automorphism `φ` to the automorphism `e ↦ Sym2.map φ e` of `L(G)`. -/
def lineGraphAutHom : (G ≃g G) →* (G.lineGraph ≃g G.lineGraph) where
  toFun φ := φ.lineGraph
  map_one' := by
    ext e
    simp
  map_mul' φ ψ := by
    ext e
    simp [Sym2.map_map]

variable {G}

/-- The image of `φ` under `SimpleGraph.lineGraphAutHom` is `SimpleGraph.Iso.lineGraph φ`. -/
@[simp]
theorem lineGraphAutHom_apply (φ : G ≃g G) : G.lineGraphAutHom φ = φ.lineGraph := (rfl)

/-- An automorphism induces the identity of the line graph exactly when it fixes every edge. -/
theorem lineGraphAutHom_eq_one_iff {φ : G ≃g G} :
    G.lineGraphAutHom φ = 1 ↔ ∀ e ∈ G.edgeSet, e.map φ = e := by
  refine ⟨fun h e he ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg (fun ψ : G.lineGraph ≃g G.lineGraph ↦ (ψ ⟨e, he⟩ : Sym2 V)) h
  · ext e
    simp [h e e.property]

/-- An automorphism fixing every edge fixes every vertex with two distinct neighbours: the vertex
is the only common point of the two edges to them. -/
private theorem apply_eq_self_of_lineGraphAutHom_eq_one {φ : G ≃g G}
    (hφ : G.lineGraphAutHom φ = 1) {v u w : V} (hu : G.Adj v u) (hw : G.Adj v w) (huw : u ≠ w) :
    φ v = v := by
  have h := lineGraphAutHom_eq_one_iff.1 hφ
  have hu' := h _ (G.mem_edgeSet.2 hu)
  have hw' := h _ (G.mem_edgeSet.2 hw)
  simp only [Sym2.map_mk, Sym2.eq_iff] at hu' hw'
  grind

/-- For a preconnected graph not isomorphic to `K₂`, an automorphism is determined by the
automorphism it induces on the line graph. -/
theorem injective_lineGraphAutHom (hG : G.Preconnected)
    (h2 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 2)))) :
    Function.Injective G.lineGraphAutHom := by
  refine (injective_iff_map_eq_one _).2 fun φ hφ ↦ RelIso.ext fun x ↦ ?_
  simp only [RelIso.coe_one, id_eq]
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subsingleton.elim _ _
  obtain ⟨u, hxu⟩ := hG.exists_adj_of_nontrivial x
  by_cases hx : ∃ w, G.Adj x w ∧ w ≠ u
  · obtain ⟨w, hxw, hwu⟩ := hx
    exact apply_eq_self_of_lineGraphAutHom_eq_one hφ hxu hxw hwu.symm
  push Not at hx
  by_cases hu : ∃ w, G.Adj u w ∧ w ≠ x
  · -- `u` has two neighbours `x` and `w`, so it is fixed, and then so is `x`.
    obtain ⟨w, huw, hwx⟩ := hu
    have hφu : φ u = u := apply_eq_self_of_lineGraphAutHom_eq_one hφ hxu.symm huw hwx.symm
    have h := lineGraphAutHom_eq_one_iff.1 hφ _ (G.mem_edgeSet.2 hxu)
    rwa [Sym2.map_mk, hφu, Sym2.congr_left] at h
  push Not at hu
  exact h2.elim (hG.nonempty_iso_top_fin_two_of_adj hxu hx hu).some

/-- The hypothesis excluding `K₂` in `SimpleGraph.injective_lineGraphAutHom` cannot be dropped:
the swap of the two vertices of `K₂` fixes its only edge. -/
theorem not_injective_lineGraphAutHom_top_fin_two :
    ¬ Function.Injective (⊤ : SimpleGraph (Fin 2)).lineGraphAutHom := by
  intro h
  have hswap : (⊤ : SimpleGraph (Fin 2)).lineGraphAutHom
      (Iso.completeGraph (Equiv.swap 0 1)) = 1 := by
    refine lineGraphAutHom_eq_one_iff.2 fun e he ↦ ?_
    induction e with
    | _ a b => fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap, Iso.completeGraph]
  have := congrArg (· 0) (h (hswap.trans (map_one _).symm))
  simp [Iso.completeGraph] at this

/-- A graph on four vertices `A₀, A₁, A₂, v` in which `v` is adjacent to `A₀, A₁, A₂` and at least
one chord among `A₀, A₁, A₂` is present is isomorphic to `K₄`, `diamondGraph` or `pawGraph`. -/
private theorem nonempty_iso_top_or_diamond_or_paw {v A₀ A₁ A₂ : V}
    (hvA₀ : v ≠ A₀) (hvA₁ : v ≠ A₁) (hvA₂ : v ≠ A₂)
    (hA₀₁ : A₀ ≠ A₁) (hA₀₂ : A₀ ≠ A₂) (hA₁₂ : A₁ ≠ A₂)
    (hverts : ∀ x, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂)
    (h0 : G.Adj v A₀) (h1 : G.Adj v A₁) (h2 : G.Adj v A₂)
    (hchord : G.Adj A₀ A₁ ∨ G.Adj A₀ A₂ ∨ G.Adj A₁ A₂) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨
      Nonempty (G ≃g diamondGraph) ∨ Nonempty (G ≃g pawGraph) := by
  let f : Fin 4 → V := ![A₀, A₁, A₂, v]
  have hf : Function.Bijective f :=
    ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm], fun x ↦ by
      rcases hverts x with rfl | rfl | rfl | rfl
      exacts [⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  let e : Fin 4 ≃ V := Equiv.ofBijective f hf
  let eG : G ≃g G.comap e := { toEquiv := e.symm, map_rel_iff' := fun {_ _} ↦ by simp }
  have mkIso (H : SimpleGraph (Fin 4)) (σ : Equiv.Perm (Fin 4))
      (hσ : ∀ i j : Fin 4, H.Adj (σ i) (σ j) ↔ G.Adj (f i) (f j)) : Nonempty (G ≃g H) :=
    ⟨eG.trans { toEquiv := σ, map_rel_iff' := fun {i j} ↦ hσ i j }⟩
  have h0' := h0.symm; have h1' := h1.symm; have h2' := h2.symm
  by_cases h01 : G.Adj A₀ A₁ <;> by_cases h02 : G.Adj A₀ A₂ <;> by_cases h12 : G.Adj A₁ A₂
  · exact Or.inl <| mkIso ⊤ (Equiv.refl _) fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, h0, h0', h1, h1', h2, h2', h01, h01.symm, h02, h02.symm, h12, h12.symm]
  · exact Or.inr <| Or.inl <| mkIso diamondGraph (Equiv.swap 0 2) fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, Equiv.swap_apply_def, h0, h0', h1, h1', h2, h2', h01, h01.symm, h02, h02.symm,
          h12, mt Adj.symm h12]
  · exact Or.inr <| Or.inl <| mkIso diamondGraph (Equiv.swap 1 2) fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, Equiv.swap_apply_def, h0, h0', h1, h1', h2, h2', h01, h01.symm, h02,
          mt Adj.symm h02, h12, h12.symm]
  · exact Or.inr <| Or.inr <| mkIso pawGraph (Equiv.swap 2 3) fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, Equiv.swap_apply_def, h0, h0', h1, h1', h2, h2', h01, h01.symm, h02,
          mt Adj.symm h02, h12, mt Adj.symm h12]
  · exact Or.inr <| Or.inl <| mkIso diamondGraph (Equiv.refl _) fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, h0, h0', h1, h1', h2, h2', h01, mt Adj.symm h01, h02, h02.symm, h12, h12.symm]
  · exact Or.inr <| Or.inr <| mkIso pawGraph ((Equiv.swap 1 2).trans (Equiv.swap 2 3)) fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, Equiv.swap_apply_def, h0, h0', h1, h1', h2, h2', h01, mt Adj.symm h01, h02,
          h02.symm, h12, mt Adj.symm h12]
  · exact Or.inr <| Or.inr <| mkIso pawGraph ((Equiv.swap 0 2).trans (Equiv.swap 2 3)) fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, Equiv.swap_apply_def, h0, h0', h1, h1', h2, h2', h01, mt Adj.symm h01, h02,
          mt Adj.symm h02, h12, h12.symm]
  · exact (hchord.elim h01 (·.elim h02 h12)).elim

/-- For a preconnected graph not isomorphic to `K₄`, the diamond or the paw, every automorphism of
its line graph preserves stars. -/
theorem Iso.starPreserving_of_preconnected (φ : G.lineGraph ≃g G.lineGraph) (hG : G.Preconnected)
    (h4 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hd : IsEmpty (G ≃g diamondGraph)) (hp : IsEmpty (G ≃g pawGraph)) :
    φ.StarPreserving := by
  by_contra hstar
  simp only [Iso.starPreserving_iff, not_forall, not_exists, exists_prop] at hstar
  obtain ⟨v, hv⟩ := hstar
  have : Nonempty V := ⟨v⟩
  obtain ⟨e₀, e₁, e₂, he₀, he₁, he₂, hcover, a, b, c, hab, hac, hbc, hφ₀, hφ₁, hφ₂⟩ :=
    φ.exists_triangle_of_not_star hv
  obtain ⟨d₀₁, d₀₂, d₁₂⟩ := φ.ne_of_triangle_image hab hac hbc hφ₀ hφ₁ hφ₂
  obtain ⟨A₀, A₁, A₂, hA₀eq, hA₁eq, hA₂eq, hA₀, hA₁, hA₂, hvA₀, hvA₁, hvA₂,
    hA₀₁, hA₀₂, hA₁₂⟩ := exists_endpoints_of_three_star he₀ he₁ he₂ d₀₁ d₀₂ d₁₂
  have hlocal := φ.eq_spoke_or_chord_of_triangle_image hG he₀ he₁ he₂ hcover
    hab hac hbc hφ₀ hφ₁ hφ₂
  simp only [← hA₀eq, ← hA₁eq, ← hA₂eq] at hlocal
  have hverts : ∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂ :=
    hG.mem_of_forall_edge_endpoints_mem ⟨e₀, e₀.property⟩
      (S := {x | x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂}) fun e x hx ↦ by
        rcases hlocal e with rfl | rfl | rfl | h | h | h
        · rw [hA₀, Sym2.mem_iff] at hx; grind
        · rw [hA₁, Sym2.mem_iff] at hx; grind
        · rw [hA₂, Sym2.mem_iff] at hx; grind
        · rw [h, Sym2.mem_iff] at hx; grind
        · rw [h, Sym2.mem_iff] at hx; grind
        · rw [h, Sym2.mem_iff] at hx; grind
  by_cases hchord : G.Adj A₀ A₁ ∨ G.Adj A₀ A₂ ∨ G.Adj A₁ A₂
  · rcases nonempty_iso_top_or_diamond_or_paw hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hverts
      ((mem_edgeSet G).1 (hA₀ ▸ e₀.property)) ((mem_edgeSet G).1 (hA₁ ▸ e₁.property))
      ((mem_edgeSet G).1 (hA₂ ▸ e₂.property)) hchord with h | h | h
    · exact h4.elim h.some
    · exact hd.elim h.some
    · exact hp.elim h.some
  · -- Without any chord, every edge of `G` contains `v`, contradicting the triangle `a, b, c`.
    have hvall : ∀ e : G.edgeSet, v ∈ (e : Sym2 V) := fun e ↦ by
      rcases hlocal e with rfl | rfl | rfl | h | h | h
      · exact mem_incidenceSetEdges.1 he₀
      · exact mem_incidenceSetEdges.1 he₁
      · exact mem_incidenceSetEdges.1 he₂
      · exact absurd ((mem_edgeSet G).1 (h ▸ e.property)) (fun h' ↦ hchord (Or.inl h'))
      · exact absurd ((mem_edgeSet G).1 (h ▸ e.property)) (fun h' ↦ hchord (Or.inr (Or.inl h')))
      · exact absurd ((mem_edgeSet G).1 (h ▸ e.property)) (fun h' ↦ hchord (Or.inr (Or.inr h')))
    have h1 : v ∈ s(a, b) := hφ₀ ▸ hvall (φ e₀)
    have h2 : v ∈ s(a, c) := hφ₁ ▸ hvall (φ e₁)
    have h3 : v ∈ s(b, c) := hφ₂ ▸ hvall (φ e₂)
    simp only [Sym2.mem_iff] at h1 h2 h3
    grind

/-- For a preconnected graph not isomorphic to `K₄`, the diamond or the paw, every automorphism of
its line graph is induced by an automorphism of the graph. -/
theorem surjective_lineGraphAutHom (hG : G.Preconnected)
    (h4 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hd : IsEmpty (G ≃g diamondGraph)) (hp : IsEmpty (G ≃g pawGraph)) :
    Function.Surjective G.lineGraphAutHom := by
  intro φ
  by_cases hE : G.edgeSet.Nontrivial
  · exact ⟨Iso.ofStarPreserving hG hG φ (φ.starPreserving_of_preconnected hG h4 hd hp)
      (φ.symm.starPreserving_of_preconnected hG h4 hd hp) hE,
      Iso.lineGraph_ofStarPreserving hG hG φ _ _ hE⟩
  · have : Subsingleton G.edgeSet := (Set.subsingleton_coe _).2 (Set.not_nontrivial_iff.1 hE)
    exact ⟨1, RelIso.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- **Whitney's automorphism theorem.** For a preconnected graph (finite or infinite) not
isomorphic to `K₂`, `K₄`, the diamond or the paw, every automorphism of the line graph is induced
by a unique automorphism of the graph.

See H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932),
150–168; U. Knauer and K. Knauer, *Algebraic Graph Theory*, 2nd ed., De Gruyter, 2019,
Corollary 7.1.5 and Theorem 7.1.6, p. 138. -/
theorem bijective_lineGraphAutHom (hG : G.Preconnected)
    (h2 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 2))))
    (h4 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hd : IsEmpty (G ≃g diamondGraph)) (hp : IsEmpty (G ≃g pawGraph)) :
    Function.Bijective G.lineGraphAutHom :=
  ⟨injective_lineGraphAutHom hG h2, surjective_lineGraphAutHom hG h4 hd hp⟩

/-- The group isomorphism `Aut G ≃* Aut L(G)` given by Whitney's automorphism theorem for a
preconnected graph not isomorphic to `K₂`, `K₄`, the diamond or the paw. -/
noncomputable def lineGraphAutEquiv (hG : G.Preconnected)
    (h2 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 2))))
    (h4 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hd : IsEmpty (G ≃g diamondGraph)) (hp : IsEmpty (G ≃g pawGraph)) :
    (G ≃g G) ≃* (G.lineGraph ≃g G.lineGraph) :=
  MulEquiv.ofBijective G.lineGraphAutHom (bijective_lineGraphAutHom hG h2 h4 hd hp)

/-- Applying `SimpleGraph.lineGraphAutEquiv` sends `φ` to `φ.lineGraph`. -/
@[simp]
theorem lineGraphAutEquiv_apply (hG : G.Preconnected)
    (h2 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 2))))
    (h4 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hd : IsEmpty (G ≃g diamondGraph)) (hp : IsEmpty (G ≃g pawGraph)) (φ : G ≃g G) :
    lineGraphAutEquiv hG h2 h4 hd hp φ = φ.lineGraph := (rfl)

/-- Coercing `SimpleGraph.lineGraphAutEquiv` to a monoid homomorphism recovers
`SimpleGraph.lineGraphAutHom`. -/
@[simp]
theorem coe_lineGraphAutEquiv (hG : G.Preconnected)
    (h2 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 2))))
    (h4 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hd : IsEmpty (G ≃g diamondGraph)) (hp : IsEmpty (G ≃g pawGraph)) :
    (lineGraphAutEquiv hG h2 h4 hd hp : (G ≃g G) →* (G.lineGraph ≃g G.lineGraph)) =
      G.lineGraphAutHom := (rfl)

/-- The inverse of `SimpleGraph.lineGraphAutEquiv` recovers an automorphism of `G` inducing `φ`. -/
@[simp]
theorem lineGraph_lineGraphAutEquiv_symm (hG : G.Preconnected)
    (h2 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 2))))
    (h4 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hd : IsEmpty (G ≃g diamondGraph)) (hp : IsEmpty (G ≃g pawGraph))
    (φ : G.lineGraph ≃g G.lineGraph) :
    ((lineGraphAutEquiv hG h2 h4 hd hp).symm φ).lineGraph = φ :=
  (lineGraphAutEquiv hG h2 h4 hd hp).apply_symm_apply φ

/-- Applying the inverse of `SimpleGraph.lineGraphAutEquiv` to `φ.lineGraph` recovers `φ`. -/
@[simp]
theorem lineGraphAutEquiv_symm_lineGraph (hG : G.Preconnected)
    (h2 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 2))))
    (h4 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hd : IsEmpty (G ≃g diamondGraph)) (hp : IsEmpty (G ≃g pawGraph)) (φ : G ≃g G) :
    (lineGraphAutEquiv hG h2 h4 hd hp).symm φ.lineGraph = φ :=
  (lineGraphAutEquiv hG h2 h4 hd hp).symm_apply_apply φ

/-- Swapping two edges `e₁, e₂` with identical line-graph neighbourhoods gives an automorphism of
`G.lineGraph`; if it carries three edges incident to `v` onto three edges with no common vertex,
then `G.lineGraphAutHom` is not surjective. -/
private theorem not_surjective_lineGraphAutHom_of_swap_star
    {e₁ e₂ f₁ f₂ : G.edgeSet} (v : V)
    (hnbr : ∀ f, G.lineGraph.Adj f e₁ ↔ G.lineGraph.Adj f e₂)
    (hv₁ : v ∈ (e₁ : Sym2 V)) (hvf₁ : v ∈ (f₁ : Sym2 V)) (hvf₂ : v ∈ (f₂ : Sym2 V))
    (hf₁₁ : f₁ ≠ e₁) (hf₁₂ : f₁ ≠ e₂) (hf₂₁ : f₂ ≠ e₁) (hf₂₂ : f₂ ≠ e₂)
    (htri : ∀ w : V, ¬ (w ∈ (e₂ : Sym2 V) ∧ w ∈ (f₁ : Sym2 V) ∧ w ∈ (f₂ : Sym2 V))) :
    ¬ Function.Surjective G.lineGraphAutHom := by
  classical
  let φ : G.lineGraph ≃g G.lineGraph :=
    { toEquiv := Equiv.swap e₁ e₂
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.swap_apply_def]
        split_ifs <;> simp_all [adj_comm] }
  intro hsurj
  obtain ⟨ψ, hψ⟩ := hsurj φ
  have hmem (e : G.edgeSet) (hv : v ∈ (e : Sym2 V)) : ψ v ∈ (φ e : Sym2 V) := by
    rw [← hψ, lineGraphAutHom_apply, Iso.coe_lineGraph_apply]
    exact Sym2.mem_map.2 ⟨v, hv, rfl⟩
  refine htri (ψ v) ⟨?_, ?_, ?_⟩
  · simpa [φ, Equiv.swap_apply_left] using hmem e₁ hv₁
  · simpa [φ, Equiv.swap_apply_of_ne_of_ne hf₁₁ hf₁₂] using hmem f₁ hvf₁
  · simpa [φ, Equiv.swap_apply_of_ne_of_ne hf₂₁ hf₂₂] using hmem f₂ hvf₂

/-- The hypothesis excluding `K₄` in `SimpleGraph.surjective_lineGraphAutHom` cannot be dropped:
swapping opposite edges `s(0, 1)` and `s(2, 3)` is an automorphism of `L(K₄)` that maps the
`3`-star at `0` onto the triangle `{0, 2, 3}`. -/
theorem not_surjective_lineGraphAutHom_top_fin_four :
    ¬ Function.Surjective (⊤ : SimpleGraph (Fin 4)).lineGraphAutHom := by
  refine not_surjective_lineGraphAutHom_of_swap_star (G := (⊤ : SimpleGraph (Fin 4))) (v := 0)
    (e₁ := ⟨s(0, 1), by decide⟩) (e₂ := ⟨s(2, 3), by decide⟩)
    (f₁ := ⟨s(0, 2), by decide⟩) (f₂ := ⟨s(0, 3), by decide⟩)
    (fun ⟨f, hf⟩ ↦ ?_) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  induction f using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at hf
    fin_cases x <;> fin_cases y <;>
      simp_all [lineGraph_adj_iff_exists, Subtype.ext_iff]

/-- The hypothesis excluding `diamondGraph` in `SimpleGraph.surjective_lineGraphAutHom` cannot be
dropped: swapping `s(0, 2)` and `s(1, 3)` is an automorphism of `L(diamondGraph)` that maps the
`3`-star at `2` onto the triangle `{1, 2, 3}`. -/
theorem not_surjective_lineGraphAutHom_diamondGraph :
    ¬ Function.Surjective diamondGraph.lineGraphAutHom := by
  refine not_surjective_lineGraphAutHom_of_swap_star (G := diamondGraph) (v := 2)
    (e₁ := ⟨s(0, 2), by decide⟩) (e₂ := ⟨s(1, 3), by decide⟩)
    (f₁ := ⟨s(1, 2), by decide⟩) (f₂ := ⟨s(2, 3), by decide⟩)
    (fun ⟨f, hf⟩ ↦ ?_) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  induction f using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at hf
    fin_cases x <;> fin_cases y <;>
      simp_all [lineGraph_adj_iff_exists, Subtype.ext_iff]

/-- The hypothesis excluding `pawGraph` in `SimpleGraph.surjective_lineGraphAutHom` cannot be
dropped: swapping `s(2, 3)` and `s(0, 1)` is an automorphism of `L(pawGraph)` that maps the
`3`-star at `2` onto the triangle `{0, 1, 2}`. -/
theorem not_surjective_lineGraphAutHom_pawGraph :
    ¬ Function.Surjective pawGraph.lineGraphAutHom := by
  refine not_surjective_lineGraphAutHom_of_swap_star (G := pawGraph) (v := 2)
    (e₁ := ⟨s(2, 3), by decide⟩) (e₂ := ⟨s(0, 1), by decide⟩)
    (f₁ := ⟨s(0, 2), by decide⟩) (f₂ := ⟨s(1, 2), by decide⟩)
    (fun ⟨f, hf⟩ ↦ ?_) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  induction f using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at hf
    fin_cases x <;> fin_cases y <;>
      simp_all [lineGraph_adj_iff_exists, Subtype.ext_iff]

end SimpleGraph
