/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Pair

/-!
# Relative singular homology and fibre homotopy equivalences

A fibre homotopy equivalence over `B` induces isomorphisms on relative singular homology,
relative to the preimage of any subset of `B`
(`TauCeti.FiberHomotopyEquiv.isIso_singularHomologyMap_preimagePairMap`). No openness or
closedness assumption on that subset is needed: the inverse homotopies stay over the base and
hence preserve its preimage. In absolute homology, a class of `E` comes from the preimage of a
subset of `B` exactly when its image under the equivalence comes from the preimage in `E'`
(`TauCeti.FiberHomotopyEquiv.mem_range_singularHomologyMap_subtypeVal_iff`).
-/

public section

open CategoryTheory Limits

namespace TauCeti.FiberHomotopyEquiv

universe u v w w'

variable {E E' : Type u} {B : Type v}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  {p : C(E, B)} {q : C(E', B)}

/-- **A fibre homotopy equivalence induces isomorphisms on relative singular homology**: its map
of pairs relative to the preimages of any subset of the base induces isomorphisms on relative
singular homology in every degree. -/
theorem isIso_singularHomologyMap_preimagePairMap (Φ : FiberHomotopyEquiv p q) (S : Set B)
    {C : Type w} [Category.{w'} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    IsIso ((TopPair.ofSubset (X := TopCat.of E) (p ⁻¹' S)).singularHomologyMap
      (Φ.preimagePairMap S) R n) := by
  -- The homotopy for the other composite comes from `Φ.symm`, whose `symm` is `Φ` again.
  have H' := Φ.symm.preimagePairCompHomotopy S
  rw [symm_symm] at H'
  exact TopPair.isIso_singularHomologyMap _ _ (Φ.preimagePairCompHomotopy S) H' R n

/-- **Classes over a subset of the base correspond under a fibre homotopy equivalence**: a class
of `Hₙ(E)` is the image of a class of the preimage `p⁻¹(S)` exactly when its image under `Φ` is
the image of a class of `q⁻¹(S)`. -/
theorem mem_range_singularHomologyMap_subtypeVal_iff (Φ : FiberHomotopyEquiv p q) (S : Set B)
    {k : Type u} [Ring k] {n : ℕ} (α : ((singularChains k).obj (TopCat.of E)).homology n) :
    α ∈ LinearMap.range (ContinuousMap.singularHomologyMap k n (.subtypeVal (p ⁻¹' S))) ↔
      ContinuousMap.singularHomologyMap k n Φ.toFun α ∈
        LinearMap.range (ContinuousMap.singularHomologyMap k n (.subtypeVal (q ⁻¹' S))) := by
  -- `Φ` and its inverse lie over `B`, so they restrict to maps between the preimages of `S`.
  have hf : Set.MapsTo Φ.toFun (p ⁻¹' S) (q ⁻¹' S) := fun x hx ↦ by
    rwa [Set.mem_preimage, ← ContinuousMap.comp_apply, Φ.comp_toFun]
  have hg : Set.MapsTo Φ.invFun (q ⁻¹' S) (p ⁻¹' S) := fun x hx ↦ by
    rwa [Set.mem_preimage, ← ContinuousMap.comp_apply, Φ.comp_invFun]
  let f : C(p ⁻¹' S, q ⁻¹' S) := ⟨hf.restrict _ _ _, Φ.toFun.continuous.restrict hf⟩
  let g : C(q ⁻¹' S, p ⁻¹' S) := ⟨hg.restrict _ _ _, Φ.invFun.continuous.restrict hg⟩
  have hfS : Φ.toFun.comp (.subtypeVal _) = (ContinuousMap.subtypeVal _).comp f := rfl
  have hgS : Φ.invFun.comp (.subtypeVal _) = (ContinuousMap.subtypeVal _).comp g := rfl
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨ContinuousMap.singularHomologyMap k n f β, ?_⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨ContinuousMap.singularHomologyMap k n g γ, ?_⟩⟩
  · rw [← hβ, ← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp,
      hfS]
  · -- `Φ⁻¹ ∘ Φ` is homotopic to the identity, so it fixes `α`.
    rw [← ContinuousMap.singularHomologyMap_comp, ← hgS, ContinuousMap.singularHomologyMap_comp,
      hγ, ← ContinuousMap.singularHomologyMap_comp,
      ContinuousMap.singularHomologyMap_eq_of_homotopic k n (Φ.left_inv.map (·.toHomotopy)),
      ContinuousMap.singularHomologyMap_id]

end TauCeti.FiberHomotopyEquiv
