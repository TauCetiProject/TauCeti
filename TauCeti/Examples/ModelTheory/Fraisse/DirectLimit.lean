/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Fraisse.DirectLimit
public import TauCeti.ModelTheory.Graph.Fraisse
import Mathlib.Combinatorics.SimpleGraph.Sum
import TauCeti.Data.Fin.VecNotation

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
  isomorphic substructures, but only the second has a neighbour. This is
  `TauCeti.FraisseDirectLimitExamples.exists_servesExtensionRequests_not_isUltrahomogeneous`.
-/

public section

open CategoryTheory FirstOrder FirstOrder.Language FirstOrder.Language.DirectLimit

namespace TauCeti.FraisseDirectLimitExamples

/-! ### The chain of finite sets -/

section FinChain

/-- `Fin n` as a structure in the empty language. -/
private local instance emptyStructureFin (n : ℕ) : Language.empty.Structure (Fin n) :=
  Language.emptyStructure

/-- `ℕ` as a structure in the empty language. -/
private local instance emptyStructureNat : Language.empty.Structure ℕ := Language.emptyStructure

/-- The transition maps of the chain `Fin 0 ⊂ Fin 1 ⊂ ⋯`. -/
private def finChain (i j : ℕ) (h : i ≤ j) : Fin i ↪[Language.empty] Fin j :=
  StrongHomClass.toEmbedding (Fin.castLEEmb h)

private instance : DirectedSystem Fin fun i j h => finChain i j h where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

/-- The comparison of the direct limit of the chain with `ℕ`. -/
private noncomputable def finChainLift : Language.DirectLimit Fin finChain ↪[Language.empty] ℕ :=
  Language.DirectLimit.lift _ _ _ _ (fun _ => StrongHomClass.toEmbedding Fin.valEmbedding)
    fun _ _ _ _ => rfl

/-- The comparison map sends the image of `x : Fin n` in the limit to `x`. -/
private theorem finChainLift_of {n : ℕ} (x : Fin n) :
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

/-- `ℕ` with the edges of the Rado graph. -/
private local instance radoStructure : Language.graph.Structure ℕ := radoGraph.structure

/-- The class of finite graphs is hereditary. -/
private theorem hereditary_finiteGraph : Hereditary (representativeClass finiteGraph) :=
  representativeClass_finiteGraph ▸ age.hereditary ℕ

/-- The class of finite graphs has amalgamation. -/
private theorem amalgamation_finiteGraph : Amalgamation (representativeClass finiteGraph) :=
  representativeClass_finiteGraph ▸ ((isUltrahomogeneous_iff_IsExtensionPair
    Structure.cg_of_countable).2
      (hasExtensionProperty_radoGraph.isExtensionPair radoGraph)).amalgamation_age

/-- The Rado graph with an isolated vertex added. -/
private abbrev radoIsolated : SimpleGraph (ℕ ⊕ Unit) := radoGraph ⊕g ⊥

/-- `ℕ ⊕ Unit` with the edges of the Rado graph on `ℕ`. -/
private local instance radoIsolatedStructure : Language.graph.Structure (ℕ ⊕ Unit) :=
  radoIsolated.structure

/-- The constant chain of copies of the Rado graph with an isolated vertex. -/
private def constChain (i j : ℕ) (_ : i ≤ j) : ℕ ⊕ Unit ↪[Language.graph] ℕ ⊕ Unit :=
  Embedding.refl _ _

private instance : DirectedSystem (fun _ : ℕ => ℕ ⊕ Unit) fun i j h => constChain i j h where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

/-- The chain covers the finite graphs. -/
private theorem coversRepresentatives_constChain :
    CoversRepresentatives finiteGraph fun _ : ℕ => ℕ ⊕ Unit :=
  coversRepresentatives_iff.2 fun k => by
    rw [finiteGraph_def]
    exact ⟨0, k.2.nonempty_embedding_radoGraph.map fun g =>
      (SimpleGraph.Embedding.sumInl.comp g).toLanguageEmbedding⟩

/-- An infinite stage embeds in no finite graph. -/
private theorem isEmpty_embedding_finiteGraph (k : Σ n, SimpleGraph (Fin n)) :
    IsEmpty (ℕ ⊕ Unit ↪[Language.graph] finiteGraph k) := by
  rw [finiteGraph_def]
  exact ⟨fun e => not_injective_infinite_finite (β := Fin k.1) e e.injective⟩

/-- The chain serves every extension request, since there are none. -/
private theorem servesExtensionRequests_constChain :
    ServesExtensionRequests finiteGraph constChain :=
  servesExtensionRequests_iff.2 fun _ k e => ((isEmpty_embedding_finiteGraph k).false e).elim

/-- The stages are not finite graphs. -/
private theorem notMem_representativeClass_finiteGraph :
    (Bundled.of (ℕ ⊕ Unit) : Bundled Language.graph.Structure) ∉
      representativeClass finiteGraph := by
  rw [mem_representativeClass_iff]
  rintro ⟨k, ⟨e⟩⟩
  exact (isEmpty_embedding_finiteGraph k).false e.toEmbedding

/-- The limit is not ultrahomogeneous. -/
private theorem not_isUltrahomogeneous_constChain : ¬ Language.graph.IsUltrahomogeneous
    (Language.DirectLimit (fun _ : ℕ => ℕ ⊕ Unit) constChain) := by
  intro h
  let _ : Language.graph.Structure Unit := (⊥ : SimpleGraph Unit).structure
  let _ : Language.graph.Structure (Fin 2) := (⊤ : SimpleGraph (Fin 2)).structure
  let φ := of Language.graph ℕ (fun _ => ℕ ⊕ Unit) constChain 0
  -- an edge of the Rado graph, as a substructure of the limit
  obtain ⟨g⟩ := (⊤ : SimpleGraph (Fin 2)).nonempty_embedding_radoGraph
  have : Nonempty (Fin 2 ↪[Language.graph]
      Language.DirectLimit (fun _ : ℕ => ℕ ⊕ Unit) constChain) :=
    ⟨φ.comp (SimpleGraph.Embedding.sumInl.comp g).toLanguageEmbedding⟩
  -- the isolated vertex would extend to an edge
  let e₀ : (⊥ : SimpleGraph Unit) ↪g (⊤ : SimpleGraph (Fin 2)) :=
    ⟨⟨fun _ => 0, fun _ _ _ => rfl⟩, by simp⟩
  obtain ⟨f, hf⟩ := h.extend_embedding (S := Unit) (T := Fin 2) Structure.FG.of_finite
    (φ.comp SimpleGraph.Embedding.sumInr.toLanguageEmbedding) e₀.toLanguageEmbedding
  have he₀ : e₀ () = 0 := rfl
  have h₀ : φ (Sum.inr ()) = f 0 := by simpa [he₀] using Embedding.ext_iff.1 hf ()
  obtain ⟨j, y, hy⟩ := exists_of (f 1)
  have hy : φ y = f 1 := by rw [← hy]; exact (of_f (hij := Nat.zero_le j)).symm
  have hadj : Structure.RelMap adj (f ∘ ![0, 1]) :=
    (f.map_rel adj ![0, 1]).2 ((SimpleGraph.relMap_adj ⊤ _).2 (by simp))
  have he : f ∘ ![0, 1] = φ ∘ ![Sum.inr (), y] := by
    simp only [Matrix.comp_vec2, h₀, hy]
  rw [he] at hadj
  have hiso : radoIsolated.Adj (Sum.inr ()) y :=
    (SimpleGraph.relMap_adj radoIsolated ![Sum.inr (), y]).1 ((φ.map_rel adj _).1 hadj)
  cases y <;> simp at hiso

/-- **Stage membership cannot be dropped from
`FirstOrder.Language.ServesExtensionRequests.isUltrahomogeneous`.** The class of finite graphs is
hereditary and has amalgamation, and some chain of countably generated graphs covers it and serves
its extension requests, but no stage lies in the class and the direct limit is not
ultrahomogeneous. -/
theorem exists_servesExtensionRequests_not_isUltrahomogeneous :
    Hereditary (representativeClass finiteGraph) ∧
      Amalgamation (representativeClass finiteGraph) ∧
      ∃ (G : ℕ → Type) (_ : ∀ i, Language.graph.Structure (G i))
        (f : ∀ i j, i ≤ j → G i ↪[Language.graph] G j) (_ : DirectedSystem G fun i j h => f i j h),
        (∀ i, Structure.CG Language.graph (G i)) ∧ CoversRepresentatives finiteGraph G ∧
          ServesExtensionRequests finiteGraph f ∧
          (∀ i, (Bundled.of (G i) : Bundled Language.graph.Structure) ∉
            representativeClass finiteGraph) ∧
          ¬ Language.graph.IsUltrahomogeneous (Language.DirectLimit G f) :=
  ⟨hereditary_finiteGraph, amalgamation_finiteGraph, fun _ => ℕ ⊕ Unit, fun _ => inferInstance,
    constChain, inferInstance, fun _ => Structure.cg_of_countable,
    coversRepresentatives_constChain, servesExtensionRequests_constChain,
    fun _ => notMem_representativeClass_finiteGraph, not_isUltrahomogeneous_constChain⟩

end Graph

end TauCeti.FraisseDirectLimitExamples
