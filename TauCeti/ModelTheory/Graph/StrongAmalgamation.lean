/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Graph
public import TauCeti.Combinatorics.SimpleGraph.FreeAmalgam
import TauCeti.ModelTheory.BackAndForth.Graph
public import TauCeti.ModelTheory.Fraisse.StrongAmalgamation

/-!
# Strong amalgamation of finite graphs

The free amalgam of two simple graphs over a common induced subgraph identifies the root and
puts no edges between the two new parts. Transported to the language of graphs, this construction
shows that the finite models of the theory of simple graphs have the strong amalgamation
property: the images of the two factors meet exactly in the image of the base.

## Main definitions

* `FirstOrder.Language.graph.freeAmalgamGraph`: the free amalgam of two graph structures over a
  common root.
* `FirstOrder.Language.graph.freeAmalgamInlEmbedding` and
  `FirstOrder.Language.graph.freeAmalgamInrEmbedding`: the embeddings of the two factors.

## Main results

* `FirstOrder.Language.graph.range_freeAmalgam_inter`: the images meet exactly in the root.
* `FirstOrder.Language.graph.freeAmalgamGraph_adj_iff`: every edge comes from one of the factors.
* `FirstOrder.Language.graph.not_freeAmalgamGraph_adj_of_notMem_range`: there are no edges between
  the two new parts.
* `FirstOrder.Language.strongAmalgamation_finiteGraphs`: finite graphs have strong amalgamation.
-/

public section

universe w

open CategoryTheory Set SimpleGraph

namespace FirstOrder.Language.graph

open Structure

private theorem comp_pair {X Y : Type*} (u : X → Y) (a b : X) :
    u ∘ ![a, b] = ![u a, u b] := by
  funext i
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => simp
  | 1, _ => simp

private theorem map_adj_pair {X Y : Type*} [Language.graph.Structure X]
    [Language.graph.Structure Y] (u : X ↪[Language.graph] Y) (a b : X) :
    RelMap adj ![u a, u b] ↔ RelMap adj ![a, b] := by
  rw [← comp_pair]
  exact u.map_rel adj ![a, b]

/-- Convert an embedding of the graph underlying a model of the theory of simple graphs into an
embedding in the language of graphs. -/
private def toLanguageEmbeddingOfModel {V W : Type w} [Language.graph.Structure V]
    [V ⊨ Theory.simpleGraph] {H : SimpleGraph W} (e : simpleGraphOfStructure V ↪g H) :
    letI := H.structure
    V ↪[Language.graph] W :=
  letI := H.structure
  { toEmbedding := e.toEmbedding
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun
      | .adj, x => by
        have hx : x = ![x 0, x 1] := by
          funext i
          rcases i with ⟨i, hi⟩
          match i, hi with
          | 0, _ => simp
          | 1, _ => simp
        rw [SimpleGraph.relMap_adj]
        -- Function composition evaluates the composite at either index.
        refine e.map_rel_iff.trans ?_
        rw [simpleGraphOfStructure_adj, ← hx] }

variable {M N P : Type w} [Language.graph.Structure M] [Language.graph.Structure N]
  [Language.graph.Structure P] [N ⊨ Theory.simpleGraph] [P ⊨ Theory.simpleGraph]

variable (f : M ↪[Language.graph] N) (g : M ↪[Language.graph] P)

/-- The identification of the image of `g` in `P` with the image of `f` in `N`. -/
private noncomputable def freeAmalgamRoot :
    (simpleGraphOfStructure P).induce (range g) ↪g simpleGraphOfStructure N where
  toFun p := f (Classical.choose (mem_range.1 p.property))
  inj' := by
    intro p q h
    have hp := Classical.choose_spec (mem_range.1 p.property)
    have hq := Classical.choose_spec (mem_range.1 q.property)
    exact Subtype.ext <| hp.symm.trans <| (congrArg g (f.injective h)).trans hq
  map_rel_iff' := by
    intro p q
    have hp := Classical.choose_spec (mem_range.1 p.property)
    have hq := Classical.choose_spec (mem_range.1 q.property)
    simp only [SimpleGraph.induce_adj, simpleGraphOfStructure_adj]
    exact (map_adj_pair f _ _).trans ((map_adj_pair g _ _).symm.trans (by rw [hp, hq]))

/-- The free amalgam of two graph structures over embeddings of a common base: the two images of
the base are identified, and no edges are added between the new vertices of the two factors. -/
noncomputable def freeAmalgamGraph : SimpleGraph (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
  freeAmalgam fun _ : Unit => freeAmalgamRoot f g

/-- The free amalgam graph is the free amalgam of simple graphs along the root. -/
private theorem freeAmalgamGraph_def :
    freeAmalgamGraph f g = freeAmalgam fun _ : Unit => freeAmalgamRoot f g :=
  (rfl)

/-- The free amalgam of models of the theory of simple graphs is again a model of that theory,
when its vertices carry the structure of the free amalgam. -/
instance freeAmalgamGraph_model :
    @Theory.Model _ _ (freeAmalgamGraph f g).structure Theory.simpleGraph :=
  simpleGraph_model _

/-- The embedding of the first factor in the free amalgam, as a language embedding. -/
noncomputable def freeAmalgamInlEmbedding :
    letI := (freeAmalgamGraph f g).structure
    N ↪[Language.graph] (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
  toLanguageEmbeddingOfModel (freeAmalgamInl fun _ : Unit => freeAmalgamRoot f g)

/-- The embedding of the second factor in the free amalgam, as a language embedding. -/
noncomputable def freeAmalgamInrEmbedding :
    letI := (freeAmalgamGraph f g).structure
    P ↪[Language.graph] (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
  toLanguageEmbeddingOfModel (freeAmalgamEmbedding (fun _ : Unit => freeAmalgamRoot f g) ())

@[simp]
theorem freeAmalgamInlEmbedding_apply (x : N) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInlEmbedding f g x = .inl x :=
  freeAmalgamInl_apply (fun _ : Unit => freeAmalgamRoot f g) x

@[simp]
theorem freeAmalgamInrEmbedding_apply_self (m : M) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInrEmbedding f g (g m) = .inl (f m) := by
  let := (freeAmalgamGraph f g).structure
  have hg : g m ∈ range g := mem_range_self m
  have he : freeAmalgamInrEmbedding f g (g m) =
      freeAmalgamGlue (fun _ : Unit => freeAmalgamRoot f g) () (g m) :=
    freeAmalgamEmbedding_apply (fun _ : Unit => freeAmalgamRoot f g) () (g m)
  rw [he, freeAmalgamGlue_of_mem (fun _ : Unit => freeAmalgamRoot f g) hg]
  -- The recovered base point is `m`, by injectivity of `g`.
  exact congrArg Sum.inl (congrArg f (g.injective (Classical.choose_spec (mem_range.1 hg))))

@[simp]
theorem freeAmalgamInrEmbedding_of_notMem {x : P} (hx : x ∉ range g) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInrEmbedding f g x = .inr ⟨(), ⟨x, hx⟩⟩ := by
  let := (freeAmalgamGraph f g).structure
  have he : freeAmalgamInrEmbedding f g x =
      freeAmalgamGlue (fun _ : Unit => freeAmalgamRoot f g) () x :=
    freeAmalgamEmbedding_apply (fun _ : Unit => freeAmalgamRoot f g) () x
  rw [he, freeAmalgamGlue_of_notMem (fun _ : Unit => freeAmalgamRoot f g) hx]

private theorem freeAmalgamInrEmbedding_eq_glue (x : P) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInrEmbedding f g x =
      freeAmalgamGlue (fun _ : Unit => freeAmalgamRoot f g) () x :=
  freeAmalgamEmbedding_apply (fun _ : Unit => freeAmalgamRoot f g) () x

/-- The two embeddings of the free amalgam agree on the base. -/
theorem freeAmalgamEmbedding_comp :
    letI := (freeAmalgamGraph f g).structure
    (freeAmalgamInlEmbedding f g).comp f = (freeAmalgamInrEmbedding f g).comp g := by
  let := (freeAmalgamGraph f g).structure
  apply Embedding.ext
  intro m
  simp only [Embedding.comp_apply, freeAmalgamInlEmbedding_apply,
    freeAmalgamInrEmbedding_apply_self]

/-- The images of the two factors meet exactly in the image of the base. -/
theorem range_freeAmalgam_inter :
    letI := (freeAmalgamGraph f g).structure
    range (freeAmalgamInlEmbedding f g) ∩ range (freeAmalgamInrEmbedding f g) =
      range ((freeAmalgamInlEmbedding f g).comp f) := by
  let := (freeAmalgamGraph f g).structure
  refine Subset.antisymm ?_ (range_comp_subset_inter_range f g _ _
    (freeAmalgamEmbedding_comp f g))
  rintro x ⟨⟨n, hn⟩, ⟨p, hp⟩⟩
  by_cases h : p ∈ range g
  · obtain ⟨m, rfl⟩ := h
    refine ⟨m, ?_⟩
    rw [Embedding.comp_apply, freeAmalgamInlEmbedding_apply, ← hp,
      freeAmalgamInrEmbedding_apply_self]
  · rw [freeAmalgamInrEmbedding_of_notMem f g h] at hp
    rw [freeAmalgamInlEmbedding_apply] at hn
    exact (Sum.inr_ne_inl (hp.trans hn.symm)).elim

/-- Every edge of the free amalgam is an edge of the first factor or of the second factor, and
both factors preserve their edges. -/
theorem freeAmalgamGraph_adj_iff {x y : N ⊕ Σ _ : Unit, ↥(range g)ᶜ} :
    letI := (freeAmalgamGraph f g).structure
    (freeAmalgamGraph f g).Adj x y ↔
      (∃ u v, (simpleGraphOfStructure N).Adj u v ∧
        x = freeAmalgamInlEmbedding f g u ∧ y = freeAmalgamInlEmbedding f g v) ∨
      (∃ u v, (simpleGraphOfStructure P).Adj u v ∧
        x = freeAmalgamInrEmbedding f g u ∧ y = freeAmalgamInrEmbedding f g v) := by
  let := (freeAmalgamGraph f g).structure
  simp only [freeAmalgamInlEmbedding_apply, freeAmalgamInrEmbedding_eq_glue]
  rw [freeAmalgamGraph, freeAmalgam_adj]
  constructor
  · rintro (h | ⟨i, u, v, h⟩)
    · exact .inl h
    · cases i
      exact .inr ⟨u, v, h⟩
  · rintro (h | ⟨u, v, h⟩)
    · exact .inl h
    · exact .inr ⟨(), u, v, h⟩

/-- The first factor preserves and reflects adjacency in the free amalgam. -/
@[simp]
theorem freeAmalgamGraph_adj_inl_inl (x y : N) :
    letI := (freeAmalgamGraph f g).structure
    (freeAmalgamGraph f g).Adj (freeAmalgamInlEmbedding f g x)
      (freeAmalgamInlEmbedding f g y) ↔ (simpleGraphOfStructure N).Adj x y := by
  let := (freeAmalgamGraph f g).structure
  rw [freeAmalgamInlEmbedding_apply, freeAmalgamInlEmbedding_apply, freeAmalgamGraph]
  exact freeAmalgam_adj_inl_inl _

/-- The second factor preserves and reflects adjacency in the free amalgam. -/
@[simp]
theorem freeAmalgamGraph_adj_inr_inr (x y : P) :
    letI := (freeAmalgamGraph f g).structure
    (freeAmalgamGraph f g).Adj (freeAmalgamInrEmbedding f g x)
      (freeAmalgamInrEmbedding f g y) ↔ (simpleGraphOfStructure P).Adj x y := by
  let := (freeAmalgamGraph f g).structure
  rw [freeAmalgamInrEmbedding_eq_glue, freeAmalgamInrEmbedding_eq_glue, freeAmalgamGraph]
  exact freeAmalgam_adj_glue_glue _

/-- There is no edge in the free amalgam between a vertex of the first factor outside the base
and a vertex of the second factor outside the base. -/
theorem not_freeAmalgamGraph_adj_of_notMem_range {x : N} {y : P}
    (hx : x ∉ range f) (hy : y ∉ range g) :
    letI := (freeAmalgamGraph f g).structure
    ¬ (freeAmalgamGraph f g).Adj (freeAmalgamInlEmbedding f g x)
      (freeAmalgamInrEmbedding f g y) := by
  let := (freeAmalgamGraph f g).structure
  intro h
  rw [freeAmalgamGraph_adj_iff] at h
  rcases h with ⟨u, v, _, _, hv⟩ | ⟨u, v, _, hu, _⟩
  · rw [freeAmalgamInrEmbedding_of_notMem f g hy, freeAmalgamInlEmbedding_apply] at hv
    cases hv
  · by_cases h : u ∈ range g
    · obtain ⟨m, rfl⟩ := h
      rw [freeAmalgamInlEmbedding_apply, freeAmalgamInrEmbedding_apply_self] at hu
      exact hx ⟨m, (Sum.inl_injective hu).symm⟩
    · rw [freeAmalgamInlEmbedding_apply, freeAmalgamInrEmbedding_of_notMem f g h] at hu
      cases hu

end FirstOrder.Language.graph

namespace FirstOrder.Language

open graph

/-- **Finite graphs have strong amalgamation.** Two embeddings of a finite graph into finite
graphs amalgamate freely: the images meet exactly in the image of the base. -/
theorem strongAmalgamation_finiteGraphs :
    StrongAmalgamation {M : Bundled.{w} Language.graph.Structure |
      Finite M ∧ M ⊨ Theory.simpleGraph} := by
  rw [strongAmalgamation_iff]
  intro M N P f g _ hN hP
  rw [mem_ofPred_eq] at hN hP
  obtain ⟨hNf, hNs⟩ := hN
  obtain ⟨hPf, hPs⟩ := hP
  let Q : Bundled.{w} Language.graph.Structure :=
    @Bundled.of _ (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) (freeAmalgamGraph f g).structure
  refine ⟨Q, freeAmalgamInlEmbedding f g, freeAmalgamInrEmbedding f g, ?_,
    freeAmalgamEmbedding_comp f g, range_freeAmalgam_inter f g⟩
  rw [mem_ofPred_eq]
  exact ⟨inferInstanceAs (Finite (N ⊕ Σ _ : Unit, ↥(range g)ᶜ)),
    freeAmalgamGraph_model f g⟩

end FirstOrder.Language
