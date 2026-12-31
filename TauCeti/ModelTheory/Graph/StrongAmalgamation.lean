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

* `FirstOrder.Language.graph.finiteGraphs`: the finite models of the theory of simple graphs.

## Main results

* `FirstOrder.Language.graph.strongAmalgamation_finiteGraphs`: finite graphs have strong
  amalgamation.
-/

public section

universe w

open CategoryTheory FirstOrder FirstOrder.Language Structure Set SimpleGraph

namespace FirstOrder.Language.graph

/-- The finite simple graphs, as structures in the language of graphs. -/
def finiteGraphs : Set (Bundled.{w} Language.graph.Structure) :=
  {M | Finite M ∧ M ⊨ Theory.simpleGraph}

/-- Membership in the class of finite simple graphs. -/
@[simp]
theorem mem_finiteGraphs_iff {M : Bundled.{w} Language.graph.Structure} :
    M ∈ finiteGraphs ↔ Finite M ∧ M ⊨ Theory.simpleGraph :=
  Iff.rfl

variable {M N P : Type w} [Language.graph.Structure M] [Language.graph.Structure N]
  [Language.graph.Structure P] [M ⊨ Theory.simpleGraph] [N ⊨ Theory.simpleGraph]
  [P ⊨ Theory.simpleGraph]

/-- An embedding of models of the theory of simple graphs, as an embedding of the corresponding
simple graphs. -/
def embeddingToGraphEmbedding (f : M ↪[Language.graph] N) :
    simpleGraphOfStructure M ↪g simpleGraphOfStructure N where
  toEmbedding := f.toEmbedding
  map_rel_iff' := fun {a b} => by
    change RelMap adj ![f a, f b] ↔ RelMap adj ![a, b]
    have hf : ![f a, f b] = f ∘ ![a, b] := by
      ext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [hf]
    exact f.map_rel adj ![a, b]

@[simp]
theorem embeddingToGraphEmbedding_apply (f : M ↪[Language.graph] N) (x : M) :
    embeddingToGraphEmbedding f x = f x :=
  (rfl)

variable (f : M ↪[Language.graph] N) (g : M ↪[Language.graph] P)

/-- The identification of the image of `g` in `P` with the image of `f` in `N`. -/
noncomputable def rootEmbedding :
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
    have hfp :
        (![f (Classical.choose (mem_range.1 p.property)),
            f (Classical.choose (mem_range.1 q.property))] : Fin 2 → N) =
          f ∘ ![Classical.choose (mem_range.1 p.property),
            Classical.choose (mem_range.1 q.property)] := by
      ext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hgp :
        (![(p : P), q] : Fin 2 → P) =
          g ∘ ![Classical.choose (mem_range.1 p.property),
            Classical.choose (mem_range.1 q.property)] := by
      ext i; match i with
      | ⟨0, _⟩ => exact hp.symm
      | ⟨1, _⟩ => exact hq.symm
    change RelMap adj ![f (Classical.choose (mem_range.1 p.property)),
        f (Classical.choose (mem_range.1 q.property))] ↔ RelMap adj ![(p : P), q]
    rw [hfp, hgp]
    exact (f.map_rel adj _).trans (g.map_rel adj _).symm

/-- The free amalgam of two graph structures over embeddings of a common base. -/
noncomputable def freeAmalgamGraph : SimpleGraph (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
  freeAmalgam fun _ : Unit => rootEmbedding f g

/-- The free amalgam of models of the theory of simple graphs is again a model. -/
instance freeAmalgamGraph_model :
    @Theory.Model _ _ (freeAmalgamGraph f g).structure Theory.simpleGraph :=
  simpleGraph_model _

/-- The embedding of the first factor in the free amalgam, as a language embedding. -/
noncomputable def freeAmalgamInlEmbedding :
    letI := (freeAmalgamGraph f g).structure
    N ↪[Language.graph] (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
  letI := (freeAmalgamGraph f g).structure
  let e : simpleGraphOfStructure N ↪g freeAmalgamGraph f g := freeAmalgamInl _
  { toEmbedding := e.toEmbedding
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun
      | .adj, x => by
        have hx : RelMap adj (⇑e ∘ x) ↔ (freeAmalgamGraph f g).Adj (e (x 0)) (e (x 1)) :=
          relMap_adj _ _
        have hN : RelMap adj x ↔ (simpleGraphOfStructure N).Adj (x 0) (x 1) := by
          have hxN : x = ![x 0, x 1] := by
            ext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          rw [hxN]
          change RelMap adj ![x 0, x 1] ↔ RelMap adj ![x 0, x 1]
          rfl
        exact hx.trans (e.map_rel_iff.trans hN.symm) }

/-- The embedding of the second factor in the free amalgam, as a language embedding. -/
noncomputable def freeAmalgamInrEmbedding :
    letI := (freeAmalgamGraph f g).structure
    P ↪[Language.graph] (N ⊕ Σ _ : Unit, ↥(range g)ᶜ) :=
  letI := (freeAmalgamGraph f g).structure
  let e : simpleGraphOfStructure P ↪g freeAmalgamGraph f g :=
    freeAmalgamEmbedding (fun _ : Unit => rootEmbedding f g) ()
  { toEmbedding := e.toEmbedding
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun
      | .adj, x => by
        have hx : RelMap adj (⇑e ∘ x) ↔ (freeAmalgamGraph f g).Adj (e (x 0)) (e (x 1)) :=
          relMap_adj _ _
        have hP : RelMap adj x ↔ (simpleGraphOfStructure P).Adj (x 0) (x 1) := by
          have hxP : x = ![x 0, x 1] := by
            ext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          rw [hxP]
          change RelMap adj ![x 0, x 1] ↔ RelMap adj ![x 0, x 1]
          rfl
        exact hx.trans (e.map_rel_iff.trans hP.symm) }

omit [M ⊨ Theory.simpleGraph] in
@[simp]
theorem freeAmalgamInlEmbedding_apply (x : N) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInlEmbedding f g x = .inl x :=
  freeAmalgamInl_apply (fun _ : Unit => rootEmbedding f g) x

omit [M ⊨ Theory.simpleGraph] in
theorem freeAmalgamInrEmbedding_apply (x : P) :
    letI := (freeAmalgamGraph f g).structure
    freeAmalgamInrEmbedding f g x =
      freeAmalgamGlue (fun _ : Unit => rootEmbedding f g) () x :=
  freeAmalgamEmbedding_apply (fun _ : Unit => rootEmbedding f g) () x

omit [M ⊨ Theory.simpleGraph] in
/-- The two embeddings of the free amalgam agree on the base. -/
theorem freeAmalgamEmbedding_comp :
    letI := (freeAmalgamGraph f g).structure
    (freeAmalgamInlEmbedding f g).comp f = (freeAmalgamInrEmbedding f g).comp g := by
  let := (freeAmalgamGraph f g).structure
  ext m
  simp only [Embedding.comp_apply, freeAmalgamInlEmbedding_apply, freeAmalgamInrEmbedding_apply]
  have hg : g m ∈ range g := mem_range_self m
  erw [freeAmalgamGlue_of_mem (fun _ : Unit => rootEmbedding f g) hg]
  refine congrArg Sum.inl ?_
  have hchoose := Classical.choose_spec (mem_range.1 hg)
  exact congrArg f (g.injective hchoose.symm)

omit [M ⊨ Theory.simpleGraph] in
/-- The images of the two factors meet exactly in the image of the base. -/
theorem range_freeAmalgam_inter :
    letI := (freeAmalgamGraph f g).structure
    range (freeAmalgamInlEmbedding f g) ∩ range (freeAmalgamInrEmbedding f g) =
      range ((freeAmalgamInlEmbedding f g).comp f) := by
  let := (freeAmalgamGraph f g).structure
  ext x
  constructor
  · intro hx
    obtain ⟨⟨n, hn⟩, ⟨p, hp⟩⟩ := hx
    have hn' : x = .inl n := by simpa using hn.symm
    have hp' : x = freeAmalgamGlue (fun _ : Unit => rootEmbedding f g) () p := by
      simpa [freeAmalgamInrEmbedding_apply] using hp.symm
    obtain ⟨hpS, hroot⟩ :=
      (freeAmalgamGlue_eq_inl_iff (fun _ : Unit => rootEmbedding f g)).1 (hp'.symm.trans hn')
    obtain ⟨m, hm⟩ := mem_range.mp hpS
    refine ⟨m, ?_⟩
    simp only [Embedding.comp_apply, freeAmalgamInlEmbedding_apply, hn']
    refine congrArg Sum.inl ?_
    have hchoose := Classical.choose_spec hpS
    have hgm : g (Classical.choose hpS) = g m := hchoose.trans hm.symm
    have : Classical.choose hpS = m := g.injective hgm
    change f (Classical.choose hpS) = n at hroot
    rwa [this] at hroot
  · intro hx
    obtain ⟨m, hm⟩ := hx
    refine ⟨⟨f m, by simpa [Embedding.comp_apply] using hm⟩, ⟨g m, ?_⟩⟩
    have := DFunLike.congr_fun (freeAmalgamEmbedding_comp f g) m
    simpa [Embedding.comp_apply] using this.symm.trans hm

end FirstOrder.Language.graph

namespace FirstOrder.Language

open graph

/-- **Finite graphs have strong amalgamation.** Two embeddings of a finite graph into finite
graphs amalgamate freely: the images meet exactly in the image of the base. -/
theorem strongAmalgamation_finiteGraphs : StrongAmalgamation (finiteGraphs.{w}) := by
  rw [strongAmalgamation_iff]
  intro M N P MN MP hM hN hP
  obtain ⟨hMf, hMs⟩ := mem_finiteGraphs_iff.mp hM
  obtain ⟨hNf, hNs⟩ := mem_finiteGraphs_iff.mp hN
  obtain ⟨hPf, hPs⟩ := mem_finiteGraphs_iff.mp hP
  let := hMs
  let := hNs
  let := hPs
  have := hMf
  have := hNf
  have := hPf
  let Q : Bundled.{w} Language.graph.Structure :=
    @Bundled.of _ (N ⊕ Σ _ : Unit, ↥(range MP)ᶜ) (freeAmalgamGraph MN MP).structure
  refine ⟨Q, freeAmalgamInlEmbedding MN MP, freeAmalgamInrEmbedding MN MP, ?_, ?_, ?_⟩
  · refine mem_finiteGraphs_iff.mpr ⟨?_, inferInstance⟩
    exact inferInstanceAs (Finite (N ⊕ Σ _ : Unit, ↥(range MP)ᶜ))
  · exact freeAmalgamEmbedding_comp MN MP
  · exact range_freeAmalgam_inter MN MP

end FirstOrder.Language
