/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Basic

/-!
# The bundle of sections of a line bundle over a field

On a proper scheme over a field, the direct image of an invertible sheaf is finite locally
free. The underlying sheaf of the bundle of sections is this direct image.
-/

public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
local notation "S" => Spec (CommRingCat.of k)
local notation "f" => X ↘ Spec (CommRingCat.of k)

variable [IsProper (X ↘ Spec (.of k))] (L : InvertibleSheaf X)

/-- The direct image of an invertible sheaf on a proper scheme over a field, viewed as a
finite locally free sheaf of sections over the field. -/
def sectionBundle : FiniteLocallyFreeSheaf S :=
  ⟨(pushforward f).obj L.obj,
    (isFiniteLocallyFree S).prop_of_iso ((f).higherDirectImageZeroIso.app L.obj)
      (L.obj.isFiniteLocallyFree_higherDirectImage_of_isProper_of_field (k := k) 0)⟩

/-- The underlying sheaf of the bundle of sections is the ordinary direct image. -/
@[simp]
theorem sectionBundle_obj : (L.sectionBundle (k := k)).obj = (pushforward f).obj L.obj :=
  by unfold sectionBundle; rfl

end TauCeti.AlgebraicGeometry.InvertibleSheaf
