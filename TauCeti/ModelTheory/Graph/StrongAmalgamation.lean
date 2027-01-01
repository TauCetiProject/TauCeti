/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Graph
public import TauCeti.Combinatorics.SimpleGraph.FreeAmalgam
public import TauCeti.ModelTheory.BackAndForth.Graph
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

* `FirstOrder.Language.graph.range_freeAmalgamInlEmbedding_inter_range_freeAmalgamInrEmbedding`:
  the images meet exactly in the root.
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

variable {M N P : Type w} [Language.graph.Structure M] [Language.graph.Structure N]
  [Language.graph.Structure P] [N ⊨ Theory.simpleGraph] [P ⊨ Theory.simpleGraph]

variable (f : M ↪[Language.graph] N) (g : M ↪[Language.graph] P)

/-- The identification of the image of `g` in `P` with the image of `f` in `N`. -/
private noncomputable def freeAmalgamRoot :
    (simpleGraphOfStructure P).induce (range g) ↪g simpleGraphOfStructure N :=
  let G₀ := (simpleGraphOfStructure N).comap f
  let g' : G₀ ↪g simpleGraphOfStructure P :=
    { toFun := g
      inj' := g.injective
      map_rel_iff' := by
        intro a b
        simp only [G₀, SimpleGraph.comap_adj, simpleGraphOfStructure_adj]
        exact (_root_.FirstOrder.Language.Embedding.relMap_adj_pair_iff g a b).trans
          (_root_.FirstOrder.Language.Embedding.relMap_adj_pair_iff f a b).symm }
  (SimpleGraph.Embedding.comap ⟨f, f.injective⟩ (simpleGraphOfStructure N)).comp
    g'.isoInduceRange.symm.toEmbedding

private theorem freeAmalgamRoot_apply_self (m : M) :
    freeAmalgamRoot f g ⟨g m, mem_range_self m⟩ = f m := by
  -- The root embedding applies the inverse isomorphism onto the range of g,
  -- which is built from Equiv.ofInjective, and then applies f.
  have h : freeAmalgamRoot f g ⟨g m, mem_range_self m⟩ =
      f ((Equiv.ofInjective g g.injective).symm ⟨g m, mem_range_self m⟩) := rfl
  rw [h, Equiv.ofInjective_symm_apply]

/-- The free amalgam of two graph structures over embeddings of a common base: the two images of
the base are identified, and no edges are added between the new vertices of the two factors. -/
noncomputable def freeAmalgamGraph : SimpleGraph (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
  freeAmalgam fun _ : Unit => freeAmalgamRoot f g

/-- The embedding of the first factor in the free amalgam, as a language embedding. -/
noncomputable def freeAmalgamInlEmbedding :
    letI := (freeAmalgamGraph f g).structure
    N ↪[Language.graph] (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
  Embedding.toLanguageEmbeddingOfModel (freeAmalgamInl fun _ : Unit => freeAmalgamRoot f g)

/-- The embedding of the second factor in the free amalgam, as a language embedding. -/
noncomputable def freeAmalgamInrEmbedding :
    letI := (freeAmalgamGraph f g).structure
    P ↪[Language.graph] (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
  Embedding.toLanguageEmbeddingOfModel
    (freeAmalgamEmbedding (fun _ : Unit => freeAmalgamRoot f g) ())

@[simp]
theorem freeAmalgamInlEmbedding_apply (x : N) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInlEmbedding f g x = .inl x :=
  (Embedding.toLanguageEmbeddingOfModel_apply _ x).trans
    (freeAmalgamInl_apply (fun _ : Unit => freeAmalgamRoot f g) x)

private theorem freeAmalgamInrEmbedding_eq_glue (x : P) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInrEmbedding f g x =
      freeAmalgamGlue (fun _ : Unit => freeAmalgamRoot f g) () x :=
  (Embedding.toLanguageEmbeddingOfModel_apply _ x).trans
    (freeAmalgamEmbedding_apply (fun _ : Unit => freeAmalgamRoot f g) () x)

@[simp]
theorem freeAmalgamInrEmbedding_apply_self (m : M) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInrEmbedding f g (g m) = .inl (f m) := by
  let := (freeAmalgamGraph f g).structure
  have hg : g m ∈ range g := mem_range_self m
  rw [freeAmalgamInrEmbedding_eq_glue,
    freeAmalgamGlue_of_mem (fun _ : Unit => freeAmalgamRoot f g) hg,
    freeAmalgamRoot_apply_self]

@[simp]
theorem freeAmalgamInrEmbedding_of_notMem {x : P} (hx : x ∉ range g) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInrEmbedding f g x = .inr ⟨(), ⟨x, hx⟩⟩ := by
  let := (freeAmalgamGraph f g).structure
  rw [freeAmalgamInrEmbedding_eq_glue,
    freeAmalgamGlue_of_notMem (fun _ : Unit => freeAmalgamRoot f g) hx]

/-- The two embeddings of the free amalgam agree on the base. -/
theorem freeAmalgamInlEmbedding_comp_eq_freeAmalgamInrEmbedding_comp :
    letI := (freeAmalgamGraph f g).structure
    (freeAmalgamInlEmbedding f g).comp f = (freeAmalgamInrEmbedding f g).comp g := by
  let := (freeAmalgamGraph f g).structure
  apply Embedding.ext
  intro m
  simp only [Embedding.comp_apply, freeAmalgamInlEmbedding_apply,
    freeAmalgamInrEmbedding_apply_self]

/-- The images of the two factors meet exactly in the image of the base. -/
theorem range_freeAmalgamInlEmbedding_inter_range_freeAmalgamInrEmbedding :
    letI := (freeAmalgamGraph f g).structure
    range (freeAmalgamInlEmbedding f g) ∩ range (freeAmalgamInrEmbedding f g) =
      range ((freeAmalgamInlEmbedding f g).comp f) := by
  let := (freeAmalgamGraph f g).structure
  have h1 : ⇑(freeAmalgamInlEmbedding f g) =
      (Sum.inl : N → N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
    funext (freeAmalgamInlEmbedding_apply f g)
  have h2 : ⇑(freeAmalgamInrEmbedding f g) =
      freeAmalgamGlue (fun _ : Unit => freeAmalgamRoot f g) () :=
    funext (freeAmalgamInrEmbedding_eq_glue f g)
  rw [h1, h2, range_inl_inter_range_freeAmalgamGlue,
    ← (rangeFactorization_surjective (f := ⇑g)).range_comp]
  congr 1
  funext m
  rw [Function.comp_apply, Embedding.comp_apply, freeAmalgamInlEmbedding_apply]
  exact congrArg Sum.inl (freeAmalgamRoot_apply_self f g m)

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
    (freeAmalgamGraph f g).Adj (.inl x) (.inl y) ↔ (simpleGraphOfStructure N).Adj x y := by
  rw [freeAmalgamGraph]
  exact freeAmalgam_adj_inl_inl _

/-- The second factor preserves and reflects adjacency in the free amalgam. -/
@[simp]
theorem freeAmalgamGraph_adj_freeAmalgamInrEmbedding_freeAmalgamInrEmbedding (x y : P) :
    letI := (freeAmalgamGraph f g).structure
    (freeAmalgamGraph f g).Adj (freeAmalgamInrEmbedding f g x)
      (freeAmalgamInrEmbedding f g y) ↔ (simpleGraphOfStructure P).Adj x y := by
  let := (freeAmalgamGraph f g).structure
  rw [freeAmalgamInrEmbedding_eq_glue, freeAmalgamInrEmbedding_eq_glue, freeAmalgamGraph]
  exact freeAmalgam_adj_glue_glue _

/-- The neighbours of a new vertex of the second factor lie in the second factor. -/
@[simp]
theorem freeAmalgamGraph_adj_inr (x : ↥(range g)ᶜ)
    (y : N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :
    letI := (freeAmalgamGraph f g).structure
    (freeAmalgamGraph f g).Adj (.inr ⟨(), x⟩) y ↔
      ∃ w, (simpleGraphOfStructure P).Adj x w ∧ y = freeAmalgamInrEmbedding f g w := by
  let := (freeAmalgamGraph f g).structure
  simp only [freeAmalgamInrEmbedding_eq_glue]
  rw [freeAmalgamGraph]
  exact freeAmalgam_adj_inr _

/-- A vertex of the first factor is adjacent to a new vertex of the second factor exactly when it
is the image of a base point whose image in the second factor is adjacent to that vertex. -/
@[simp]
theorem freeAmalgamGraph_adj_inl_inr (x : N) (y : ↥(range g)ᶜ) :
    (freeAmalgamGraph f g).Adj (.inl x) (.inr ⟨(), y⟩) ↔
      ∃ m : M, f m = x ∧ (simpleGraphOfStructure P).Adj y (g m) := by
  let := (freeAmalgamGraph f g).structure
  rw [SimpleGraph.adj_comm, freeAmalgamGraph_adj_inr]
  constructor
  · rintro ⟨w, hw, he⟩
    rw [freeAmalgamInrEmbedding_eq_glue] at he
    obtain ⟨hmem, hm⟩ := (freeAmalgamGlue_eq_inl_iff _).1 he.symm
    obtain ⟨m, rfl⟩ := hmem
    rw [freeAmalgamRoot_apply_self] at hm
    exact ⟨m, hm, hw⟩
  · rintro ⟨m, rfl, hm⟩
    exact ⟨g m, hm, (freeAmalgamInrEmbedding_apply_self f g m).symm⟩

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
    freeAmalgamInlEmbedding_comp_eq_freeAmalgamInrEmbedding_comp f g,
    range_freeAmalgamInlEmbedding_inter_range_freeAmalgamInrEmbedding f g⟩
  rw [mem_ofPred_eq]
  exact ⟨inferInstanceAs (Finite (N ⊕ Σ _ : Unit, ↥(range g)ᶜ)),
    simpleGraph_model (freeAmalgamGraph f g)⟩

end FirstOrder.Language
