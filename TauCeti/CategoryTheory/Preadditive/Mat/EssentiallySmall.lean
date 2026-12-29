/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Preadditive.Mat
import TauCeti.CategoryTheory.Preadditive.Mat

/-!
# The matrix category of an essentially small category

The objects of `Mat_ C` are finite families of objects of `C`, and its morphisms are matrices of
morphisms of `C`. So `Mat_ C` is locally small if `C` is, and essentially small if `C` is. With
`CategoryTheory.Idempotents.essentiallySmall_karoubi`, the additive and idempotent envelope
`Karoubi (Mat_ C)` of an essentially small preadditive category is essentially small, so that it has
a split Grothendieck group.

## Main results

* `CategoryTheory.Mat_.locallySmall`: `Mat_ C` is locally small if `C` is.
* `CategoryTheory.Mat_.essentiallySmall`: `Mat_ C` is essentially small if `C` is.
-/

public section

universe w v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The matrix category of a locally small category is locally small: a morphism is determined by
its finitely many entries. -/
instance locallySmall [LocallySmall.{w} C] : LocallySmall.{w} (Mat_ C) where
  hom_small M N := small_of_injective (f := fun (φ : M ⟶ N) i j ↦ φ i j) fun φ ψ h ↦
    Mat_.hom_ext φ ψ fun i j ↦ congrFun₂ h i j

/-- The matrix category of an essentially small category is essentially small: every object is
isomorphic to a family indexed by some `Fin n` of objects from a small model of `C`. -/
instance essentiallySmall [EssentiallySmall.{w} C] : EssentiallySmall.{w} (Mat_ C) := by
  refine (essentiallySmall_iff _).2 ⟨?_, inferInstance⟩
  let E := equivSmallModel.{w} C
  refine small_of_surjective (α := Σ n : ℕ, Fin n → SmallModel.{w} C)
    (f := fun x ↦ toSkeleton (Mat_.mk (Fin x.1) fun i ↦ E.inverse.obj (x.2 i))) fun M ↦ ?_
  let N := (fromSkeleton (Mat_ C)).obj M
  let e := Fintype.equivFin N.ι
  exact ⟨⟨Fintype.card N.ι, fun k ↦ E.functor.obj (N.X (e.symm k))⟩,
    toSkeleton_eq_iff.2 ⟨isoOfEquiv e.symm fun k ↦ (E.unitIso.app (N.X (e.symm k))).symm⟩⟩

end CategoryTheory.Mat_
