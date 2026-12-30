/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor

/-!
# Derivability structures for bifibrant objects

The inclusion of bifibrant objects into cofibrant objects is a right derivability
structure, and the inclusion of bifibrant objects into fibrant objects is a left
derivability structure.

The first statement rests on two instances of independent use: the bifibrant right resolutions of a
cofibrant object form a connected category, and maps between cofibrant objects have bifibrant right
resolutions. The second rests on the dual instances, for the bifibrant left resolutions of fibrant
objects and of maps between fibrant objects.

The proofs are adapted from Joël Riou's in Mathlib. Those for right resolutions follow
`Mathlib/AlgebraicTopology/ModelCategory/DerivabilityStructureFibrant.lean`, on the inclusion of
fibrant objects into all objects, with bifibrant resolutions of cofibrant objects in place of
fibrant resolutions. Those for left resolutions follow
`Mathlib/AlgebraicTopology/ModelCategory/DerivabilityStructureCofibrant.lean`, on the inclusion of
cofibrant objects, with the cofibrant resolutions of fibrant objects, which are bifibrant.

## References

* B. Kahn and G. Maltsiniotis, *Structures de dérivabilité*, Advances in Mathematics 218 (2008),
  1286-1318; Corollaire 10.10 is the statement for fibrant objects.
-/

public section

open CategoryTheory Limits

universe v u

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

open BifibrantObject (ιCofibrantObjectLocalizerMorphism ιFibrantObjectLocalizerMorphism)

/-- The right resolutions of a cofibrant object by bifibrant objects form a connected category. -/
instance CofibrantObject.isConnected_rightResolution_ιCofibrantObjectLocalizerMorphism
    (X : CofibrantObject C) :
    IsConnected ((ιCofibrantObjectLocalizerMorphism C).RightResolution X) := by
  let R₀ : (ιCofibrantObjectLocalizerMorphism C).RightResolution X :=
    { X₁ := CofibrantObject.bifibrantResolutionObj X
      w := CofibrantObject.iBifibrantResolutionObj X
      hw := by
        simpa [ιCofibrantObjectLocalizerMorphism] using
          mem_weakEquivalences (CofibrantObject.iBifibrantResolutionObj X) }
  have hR₀ (R) : Nonempty (Zigzag R R₀) := by
    have sq : CommSq R.w.hom (CofibrantObject.iBifibrantResolutionObj X).hom
      (terminal.from R.X₁.obj)
      (terminal.from (CofibrantObject.bifibrantResolutionObj X).obj) :=
        ⟨Subsingleton.elim _ _⟩
    have hip : HasLiftingProperty (CofibrantObject.iBifibrantResolutionObj X).hom
      (terminal.from R.X₁.obj) := inferInstance
    have : sq.HasLift := hip.sq_hasLift sq
    exact ⟨Zigzag.of_inv
      { f := BifibrantObject.homMk sq.lift
        comm := by
          ext
          exact sq.fac_left }⟩
  have : Nonempty ((ιCofibrantObjectLocalizerMorphism C).RightResolution X) := ⟨R₀⟩
  exact zigzag_isConnected (fun R₁ R₂ ↦ (hR₀ R₁).some.trans (hR₀ R₂).some.symm)

/-- Every map between cofibrant objects has a right resolution by a map between bifibrant
objects. -/
instance BifibrantObject.hasRightResolutions_arrow_ιCofibrantObjectLocalizerMorphism :
    (ιCofibrantObjectLocalizerMorphism C).arrow.HasRightResolutions :=
  fun f ↦ ⟨{
    X₁ := Arrow.mk (CofibrantObject.bifibrantResolutionMap f.hom)
    w := Arrow.homMk (CofibrantObject.iBifibrantResolutionObj f.left)
      (CofibrantObject.iBifibrantResolutionObj f.right)
      (CofibrantObject.bifibrantResolutionMap_fac f.hom)
    hw := ⟨mem_weakEquivalences (CofibrantObject.iBifibrantResolutionObj f.left),
      mem_weakEquivalences (CofibrantObject.iBifibrantResolutionObj f.right)⟩ }⟩

/-- The inclusion of bifibrant objects into cofibrant objects is a right derivability
structure. -/
instance BifibrantObject.isRightDerivabilityStructure_ιCofibrantObjectLocalizerMorphism :
    (ιCofibrantObjectLocalizerMorphism C).IsRightDerivabilityStructure :=
  .mk' _

/-- The left resolutions of a fibrant object by bifibrant objects form a connected category. -/
instance FibrantObject.isConnected_leftResolution_ιFibrantObjectLocalizerMorphism
    (X : FibrantObject C) :
    IsConnected ((ιFibrantObjectLocalizerMorphism C).LeftResolution X) := by
  let L₀ : (ιFibrantObjectLocalizerMorphism C).LeftResolution X :=
    { X₁ := .mk (CofibrantObject.HoCat.resolutionObj X.obj)
      w := FibrantObject.homMk (CofibrantObject.HoCat.pResolutionObj X.obj)
      hw := mem_weakEquivalences (CofibrantObject.HoCat.pResolutionObj X.obj) }
  have hL₀ (L) : Nonempty (Zigzag L L₀) := by
    have sq : CommSq (initial.to (CofibrantObject.HoCat.resolutionObj X.obj))
      (initial.to L.X₁.obj) (CofibrantObject.HoCat.pResolutionObj X.obj) L.w.hom :=
        ⟨Subsingleton.elim _ _⟩
    have hip : HasLiftingProperty (initial.to L.X₁.obj)
      (CofibrantObject.HoCat.pResolutionObj X.obj) := inferInstance
    have : sq.HasLift := hip.sq_hasLift sq
    exact ⟨Zigzag.of_hom
      { f := BifibrantObject.homMk sq.lift
        comm := by
          ext
          exact sq.fac_right }⟩
  have : Nonempty ((ιFibrantObjectLocalizerMorphism C).LeftResolution X) := ⟨L₀⟩
  exact zigzag_isConnected (fun L₁ L₂ ↦ (hL₀ L₁).some.trans (hL₀ L₂).some.symm)

/-- Every map between fibrant objects has a left resolution by a map between bifibrant objects. -/
instance BifibrantObject.hasLeftResolutions_arrow_ιFibrantObjectLocalizerMorphism :
    (ιFibrantObjectLocalizerMorphism C).arrow.HasLeftResolutions :=
  fun f ↦ ⟨{
    X₁ := Arrow.mk (BifibrantObject.homMk (CofibrantObject.HoCat.resolutionMap f.hom.hom) :
      BifibrantObject.mk (CofibrantObject.HoCat.resolutionObj f.left.obj) ⟶
        BifibrantObject.mk (CofibrantObject.HoCat.resolutionObj f.right.obj))
    w := Arrow.homMk (FibrantObject.homMk (CofibrantObject.HoCat.pResolutionObj f.left.obj))
      (FibrantObject.homMk (CofibrantObject.HoCat.pResolutionObj f.right.obj)) (by
        ext
        exact (CofibrantObject.HoCat.resolutionMap_fac f.hom.hom).symm)
    hw := ⟨mem_weakEquivalences (CofibrantObject.HoCat.pResolutionObj f.left.obj),
      mem_weakEquivalences (CofibrantObject.HoCat.pResolutionObj f.right.obj)⟩ }⟩

/-- The inclusion of bifibrant objects into fibrant objects is a left derivability
structure. -/
instance BifibrantObject.isLeftDerivabilityStructure_ιFibrantObjectLocalizerMorphism :
    (ιFibrantObjectLocalizerMorphism C).IsLeftDerivabilityStructure :=
  .mk' _

end HomotopicalAlgebra
