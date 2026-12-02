/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Pair

/-!
# Relative singular homology and fibre homotopy equivalences

A fibre homotopy equivalence over `B` induces isomorphisms on relative singular homology,
relative to the preimage of any subset of `B`
(`TauCeti.FiberHomotopyEquiv.isIso_singularHomologyMap_preimagePairMap`). No openness or
closedness assumption on that subset is needed: the inverse homotopies stay over the base and
hence preserve its preimage.

A fibre homotopy equivalence `Φ` also preserves and reflects the classes living over the
fundamental class of the base at any point
(`TauCeti.FiberHomotopyEquiv.livesOverFundamentalClass_homologyMap_iff`): `Φ` and its inverse lie
over the base, and the inverse undoes `Φ` on homology.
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

/-- **A fibre homotopy equivalence preserves and reflects living over the fundamental class.**
For a fibre homotopy equivalence `Φ` from `p : E → B` to `q : E' → B`, the image under `Φ` of a
class `α ∈ Hₖ(E)` lives over the fundamental class at `b` for `q` exactly when `α` does for `p`. -/
theorem livesOverFundamentalClass_homologyMap_iff (Φ : FiberHomotopyEquiv p q) {Λ : Type*} [Ring Λ]
    (R : ModuleCat.{u} Λ) {b : B} {k : ℕ}
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{u} Λ)} :
    LivesOverFundamentalClass R q b
        ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom Φ.toFun)) R k).hom α) ↔
      LivesOverFundamentalClass R p b α := by
  refine ⟨fun hα ↦ hα.of_homologyMap R Φ.toFun (congrArg DFunLike.coe Φ.comp_toFun), fun hα ↦ ?_⟩
  -- The composite `Φ⁻¹ ∘ Φ` is homotopic to the identity, so it acts trivially on homology.
  have key : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom Φ.invFun)) R k).hom
      ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom Φ.toFun)) R k).hom α) = α := by
    rw [← ContinuousMap.homologyMap_comp_apply,
      ContinuousMap.Homotopic.homologyMap_eq ⟨Φ.left_inv.some.toHomotopy⟩]
    simp
  exact LivesOverFundamentalClass.of_homologyMap R Φ.invFun
    (congrArg DFunLike.coe Φ.comp_invFun) (key.symm ▸ hα)

end TauCeti.FiberHomotopyEquiv
