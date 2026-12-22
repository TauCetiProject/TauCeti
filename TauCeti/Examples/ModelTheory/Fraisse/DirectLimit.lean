/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.ModelTheory.Fraisse.DirectLimit
public import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# Regression examples: direct limits and chains serving extension requests

* In the empty language, the chain `Fin 0 ⊂ Fin 1 ⊂ Fin 2 ⊂ ⋯` has direct limit `ℕ`, and an
  embedding of a two-element set onto `{0, 1}` factors through stage `2`.
* Stage membership cannot be dropped from
  `FirstOrder.Language.ServesExtensionRequests.isUltrahomogeneous`. For the class of finite graphs,
  take every stage to be the Rado graph with an isolated vertex added, with identity transitions.
  The class is the age of the Rado graph, so it is hereditary and has amalgamation, and the stages
  are countably generated. The chain covers every finite graph, and serves every extension request
  vacuously, since an infinite stage embeds in no finite graph. But no stage is a finite graph, and
  the limit is not ultrahomogeneous: the isolated vertex and a vertex of the Rado graph span
  isomorphic substructures, but only the second has a neighbour.
-/

public section

open CategoryTheory FirstOrder FirstOrder.Language FirstOrder.Language.DirectLimit
open TauCeti (radoGraph hasExtensionProperty_radoGraph)

namespace TauCeti.FraisseDirectLimitExamples

/-! ### The chain of finite sets -/

section FinChain

/-- `Fin n` as a structure in the empty language. -/
local instance emptyStructureFin (n : ℕ) : Language.empty.Structure (Fin n) :=
  Language.emptyStructure

/-- `ℕ` as a structure in the empty language. -/
local instance emptyStructureNat : Language.empty.Structure ℕ := Language.emptyStructure

/-- The transition maps of the chain `Fin 0 ⊂ Fin 1 ⊂ ⋯`. -/
def finChain (i j : ℕ) (h : i ≤ j) : Fin i ↪[Language.empty] Fin j :=
  StrongHomClass.toEmbedding (Fin.castLEEmb h)

instance : DirectedSystem Fin fun i j h => finChain i j h where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

/-- The comparison of the direct limit of the chain with `ℕ`. -/
noncomputable def finChainLift : Language.DirectLimit Fin finChain ↪[Language.empty] ℕ :=
  Language.DirectLimit.lift _ _ _ _ (fun _ => StrongHomClass.toEmbedding Fin.valEmbedding)
    fun _ _ _ _ => rfl

/-- The comparison map sends the image of `x : Fin n` in the limit to `x`. -/
theorem finChainLift_of {n : ℕ} (x : Fin n) :
    finChainLift (of Language.empty ℕ Fin finChain n x) = x :=
  Language.DirectLimit.lift_of ..

-- The direct limit of the chain is `ℕ`.
example : Function.Bijective finChainLift :=
  ⟨finChainLift.injective, fun n => ⟨_, finChainLift_of (Fin.last n)⟩⟩

-- An embedding of a two-element set onto `{0, 1}` factors through stage `2`.
example (e : Fin 2 ↪[Language.empty] Language.DirectLimit Fin finChain)
    (he : ∀ x, finChainLift (e x) < 2) :
    ∃ g : Fin 2 ↪[Language.empty] Fin 2, (of Language.empty ℕ Fin finChain 2).comp g = e := by
  have hg (x : Fin 2) : of Language.empty ℕ Fin finChain 2 ⟨finChainLift (e x), he x⟩ = e x :=
    finChainLift.injective (finChainLift_of _)
  let g : Fin 2 ↪ Fin 2 := ⟨fun x => ⟨finChainLift (e x), he x⟩, fun _ _ hxy =>
    e.injective (finChainLift.injective (Fin.mk.inj_iff.1 hxy))⟩
  exact ⟨StrongHomClass.toEmbedding g, Embedding.ext hg⟩

end FinChain

/-! ### Stage membership is needed -/

section Graph

/-- A graph embedding is an embedding of structures in the language of graphs. -/
def graphEmbedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H) :
    letI := G.structure
    letI := H.structure
    V ↪[Language.graph] W :=
  letI := G.structure
  letI := H.structure
  { toEmbedding := e.toEmbedding
    map_fun' := fun f => isEmptyElim f
    map_rel' := fun
      | .adj, _ => e.map_rel_iff }

/-- The finite graphs, up to isomorphism: all graphs on the sets `Fin n`. -/
def finiteGraph (k : Σ n, SimpleGraph (Fin n)) : Bundled.{0} Language.graph.Structure :=
  @Bundled.of _ (Fin k.1) k.2.structure

/-- `ℕ` with the edges of the Rado graph. -/
local instance radoStructure : Language.graph.Structure ℕ := radoGraph.structure

/-- Every countable graph embeds in the Rado graph. -/
theorem nonempty_embedding_radoGraph {V : Type*} [Countable V] (H : SimpleGraph V) :
    letI := H.structure
    Nonempty (V ↪[Language.graph] ℕ) :=
  letI := H.structure
  haveI : IsEmpty Language.graph.Constants := inferInstanceAs (IsEmpty Empty)
  haveI : IsEmpty (Language.graph.Relations 0) := ⟨nofun⟩
  (embedding_from_cg Structure.cg_of_countable default
    (hasExtensionProperty_radoGraph.isExtensionPair H)).nonempty

/-- The finite graphs are the age of the Rado graph. -/
theorem representativeClass_finiteGraph :
    representativeClass finiteGraph = Language.graph.age ℕ := by
  ext N
  rw [mem_representativeClass_iff]
  constructor
  · rintro ⟨⟨n, H⟩, ⟨e⟩⟩
    let := H.structure
    obtain ⟨g⟩ := nonempty_embedding_radoGraph H
    exact ⟨e.fg_iff.2 (Structure.FG.of_finite (M := Fin n)), ⟨g.comp e.toEmbedding⟩⟩
  · rintro ⟨hfg, ⟨g⟩⟩
    have := hfg.finite
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin N
    refine ⟨⟨n, radoGraph.comap (g ∘ e.symm)⟩, ⟨?_⟩⟩
    let := (radoGraph.comap (g ∘ e.symm)).structure
    exact { toEquiv := e
            map_fun' := fun f => isEmptyElim f
            map_rel' := fun
              | .adj, x => by
                refine ((SimpleGraph.relMap_adj _ (e ∘ x)).trans ?_).trans (g.map_rel .adj x)
                refine Iff.trans ?_ (SimpleGraph.relMap_adj radoGraph (g ∘ x)).symm
                simp }

-- The class of finite graphs is hereditary, with amalgamation.
example : Hereditary (representativeClass finiteGraph) :=
  representativeClass_finiteGraph ▸ age.hereditary ℕ

example : Amalgamation (representativeClass finiteGraph) :=
  representativeClass_finiteGraph ▸ ((isUltrahomogeneous_iff_IsExtensionPair
    Structure.cg_of_countable).2
      (hasExtensionProperty_radoGraph.isExtensionPair radoGraph)).amalgamation_age

/-- The Rado graph with an isolated vertex added. -/
abbrev radoIsolated : SimpleGraph (ℕ ⊕ Unit) := radoGraph ⊕g ⊥

/-- `ℕ ⊕ Unit` with the edges of the Rado graph on `ℕ`. -/
local instance radoIsolatedStructure : Language.graph.Structure (ℕ ⊕ Unit) := radoIsolated.structure

/-- The constant chain of copies of the Rado graph with an isolated vertex. -/
def constChain (i j : ℕ) (_ : i ≤ j) : ℕ ⊕ Unit ↪[Language.graph] ℕ ⊕ Unit :=
  Embedding.refl _ _

instance : DirectedSystem (fun _ : ℕ => ℕ ⊕ Unit) fun i j h => constChain i j h where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

-- The chain covers the finite graphs.
example : CoversRepresentatives finiteGraph fun _ : ℕ => ℕ ⊕ Unit :=
  coversRepresentatives_iff.2 fun k =>
    ⟨0, (nonempty_embedding_radoGraph k.2).map (graphEmbedding SimpleGraph.Embedding.sumInl).comp⟩

-- The chain serves every extension request, since an infinite stage embeds in no finite graph.
example : ServesExtensionRequests finiteGraph constChain :=
  servesExtensionRequests_iff.2 fun _ k e =>
    have : Finite (ℕ ⊕ Unit) := Finite.of_injective (β := Fin k.1) e e.injective
    (not_finite (ℕ ⊕ Unit)).elim

-- The stages are not finite graphs.
example : (Bundled.of (ℕ ⊕ Unit) : Bundled Language.graph.Structure) ∉
    representativeClass finiteGraph := by
  rw [mem_representativeClass_iff]
  rintro ⟨k, ⟨e⟩⟩
  have : Finite (ℕ ⊕ Unit) := Finite.of_injective (β := Fin k.1) e e.injective
  exact not_finite (ℕ ⊕ Unit)

-- The stages are countably generated.
example (_ : ℕ) : Structure.CG Language.graph (ℕ ⊕ Unit) :=
  Structure.cg_of_countable

-- The limit is not ultrahomogeneous.
example : ¬ Language.graph.IsUltrahomogeneous
    (Language.DirectLimit (fun _ : ℕ => ℕ ⊕ Unit) constChain) := by
  intro h
  let _ : Language.graph.Structure Unit := (⊥ : SimpleGraph Unit).structure
  let _ : Language.graph.Structure (Fin 2) := (⊤ : SimpleGraph (Fin 2)).structure
  let φ := of Language.graph ℕ (fun _ => ℕ ⊕ Unit) constChain 0
  -- an edge of the Rado graph, as a substructure of the limit
  obtain ⟨g⟩ := nonempty_embedding_radoGraph (⊤ : SimpleGraph (Fin 2))
  have : Nonempty (Fin 2 ↪[Language.graph]
      Language.DirectLimit (fun _ : ℕ => ℕ ⊕ Unit) constChain) :=
    ⟨φ.comp ((graphEmbedding SimpleGraph.Embedding.sumInl).comp g)⟩
  -- the isolated vertex would extend to an edge
  obtain ⟨f, hf⟩ := h.extend_embedding (S := Unit) (T := Fin 2) Structure.FG.of_finite
    (φ.comp (graphEmbedding SimpleGraph.Embedding.sumInr))
    (graphEmbedding ⟨⟨fun _ => 0, fun _ _ _ => rfl⟩, by simp⟩)
  have h₀ : φ (Sum.inr ()) = f 0 := Embedding.ext_iff.1 hf ()
  obtain ⟨j, y, hy⟩ := exists_of (f 1)
  have hy : φ y = f 1 := by rw [← hy]; exact (of_f (hij := Nat.zero_le j)).symm
  have hadj : Structure.RelMap adj (f ∘ ![0, 1]) :=
    (f.map_rel adj ![0, 1]).2 (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by simp)
  have he : f ∘ ![0, 1] = φ ∘ ![Sum.inr (), y] := by
    funext i
    fin_cases i
    exacts [h₀.symm, hy.symm]
  rw [he] at hadj
  have hiso : radoIsolated.Adj (Sum.inr ()) y := (φ.map_rel adj _).1 hadj
  cases y <;> simp at hiso

end Graph

end TauCeti.FraisseDirectLimitExamples
