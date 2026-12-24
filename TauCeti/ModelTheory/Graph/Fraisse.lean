/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Fraisse.Representative
public import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# The class of finite graphs

`TauCeti.finiteGraph` lists the finite graphs, up to isomorphism, as structures in the language of
graphs. The class they represent is the age of every graph with the extension property
(`TauCeti.representativeClass_finiteGraph_eq_age`), in particular of the Rado graph. So it is
hereditary
(`TauCeti.hereditary_representativeClass_finiteGraph`) and has amalgamation
(`TauCeti.amalgamation_representativeClass_finiteGraph`).
-/

public section

open CategoryTheory FirstOrder FirstOrder.Language

namespace TauCeti

/-- The finite graphs, up to isomorphism: all graphs on the sets `Fin n`. -/
def finiteGraph (k : Σ n, SimpleGraph (Fin n)) : Bundled.{0} Language.graph.Structure :=
  @Bundled.of _ (Fin k.1) k.2.structure

/-- Unfolding lemma for `TauCeti.finiteGraph`: the `k`th representative is the set `Fin k.1` with
the structure of the graph `k.2`. -/
theorem finiteGraph_def (k : Σ n, SimpleGraph (Fin n)) :
    finiteGraph k = @Bundled.of _ (Fin k.1) k.2.structure :=
  (rfl)

/-- The finite graphs are the age of every graph with the extension property. -/
theorem representativeClass_finiteGraph_eq_age {W : Type} {H : SimpleGraph W}
    (hH : H.HasExtensionProperty) :
    letI := H.structure
    representativeClass finiteGraph = Language.graph.age W := by
  let := H.structure
  ext N
  rw [mem_representativeClass_iff]
  constructor
  · rintro ⟨⟨n, G⟩, ⟨e⟩⟩
    let := G.structure
    obtain ⟨g⟩ := hH.nonempty_embedding G
    exact ⟨e.fg_iff.2 (Structure.FG.of_finite (M := Fin n)),
      ⟨g.toLanguageEmbedding.comp e.toEmbedding⟩⟩
  · rintro ⟨hfg, ⟨g⟩⟩
    have := hfg.finite
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin N
    refine ⟨⟨n, H.comap (g ∘ e.symm)⟩, ⟨?_⟩⟩
    let := (H.comap (g ∘ e.symm)).structure
    exact { toEquiv := e
            map_fun' := fun f => isEmptyElim f
            map_rel' := fun
              | .adj, x => by
                refine ((SimpleGraph.relMap_adj _ (e ∘ x)).trans ?_).trans (g.map_rel .adj x)
                refine Iff.trans ?_ (SimpleGraph.relMap_adj H (g ∘ x)).symm
                simp }

/-- The class of finite graphs is hereditary. -/
theorem hereditary_representativeClass_finiteGraph :
    Hereditary (representativeClass finiteGraph) :=
  let := radoGraph.structure
  representativeClass_finiteGraph_eq_age hasExtensionProperty_radoGraph ▸ age.hereditary ℕ

/-- The class of finite graphs has amalgamation. -/
theorem amalgamation_representativeClass_finiteGraph :
    Amalgamation (representativeClass finiteGraph) :=
  let := radoGraph.structure
  representativeClass_finiteGraph_eq_age hasExtensionProperty_radoGraph ▸
    ((isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable).2
      (hasExtensionProperty_radoGraph.isExtensionPair radoGraph)).amalgamation_age

end TauCeti
