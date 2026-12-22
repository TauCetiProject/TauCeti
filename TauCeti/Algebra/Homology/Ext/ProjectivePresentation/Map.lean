/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.ProjectivePresentation.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Transport of Yoneda representatives along exact functors

An exact functor preserving projectives sends a chain of projective presentations to
a chain of the same length. Applying the functor to the last syzygy map computes
the image of the represented extension under Mathlib's
`CategoryTheory.Abelian.Ext.mapExactFunctor`. This includes internal shifts of graded modules.

Adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.ProjectivePresentationChain

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {n : ℕ} {X U Y : C}

section

variable [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- Apply an exact functor preserving projective objects to every presentation in the chain. -/
def mapExact {n : ℕ} {X U : C} (T : ProjectivePresentationChain C n X U) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesProjectiveObjects] : ProjectivePresentationChain D n (F.obj X) (F.obj U) :=
  match T with
  | .nil X => .nil (F.obj X)
  | .snoc B hs hp =>
    .snoc (mapExact B F) (hs.map_of_exact F) (F.projective_obj_of_projective hp)

variable {F : C ⥤ D} [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [F.PreservesProjectiveObjects]

@[simp] theorem mapExact_nil (X : C) : (nil X).mapExact F = nil (F.obj X) := (rfl)

@[simp] theorem mapExact_snoc {S : ShortComplex C} (T : ProjectivePresentationChain C n X S.X₃)
    (hs : S.ShortExact) (hp : Projective S.X₂) :
    (T.snoc hs hp).mapExact F =
      (T.mapExact F).snoc (hs.map_of_exact F) (F.projective_obj_of_projective hp) := (rfl)

end

variable [Abelian C] [Abelian D] [HasExt.{w} C] [HasExt.{w'} D]
  {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.PreservesProjectiveObjects]

attribute [local instance] Functor.additive_of_preserves_binary_products

/-- The image of a spliced class is the splice of the images. -/
@[simp] theorem mapExactFunctor_extension (T : ProjectivePresentationChain C n X U) :
    T.extension.mapExactFunctor F = (T.mapExact F).extension := by
  induction T with
  | nil X => simp [Ext.mapExactFunctor_mk₀]
  | snoc T hs hp ih =>
    simp only [extension_snoc, mapExact_snoc, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass, ih]

/-- Applying the functor to a representative computes the image of its extension class. -/
@[simp] theorem mapExactFunctor_boundary (T : ProjectivePresentationChain C n X U) (f : U ⟶ Y) :
    (T.boundary f).mapExactFunctor F = (T.mapExact F).boundary (F.map f) := by
  rw [boundary_def, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, mapExactFunctor_extension,
    boundary_def]

end TauCeti.ProjectivePresentationChain
