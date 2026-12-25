/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.CategoryTheory.Preadditive.OrthogonalDecomposition.Basic
import TauCeti.Algebra.Homology.Ext.Center
import TauCeti.Algebra.Homology.Ext.Map.Adjunction
import TauCeti.CategoryTheory.Preadditive.OrthogonalDecomposition.Component

/-!
# `Ext` groups in an orthogonal decomposition

Let `F t : A t ⥤ C` be an orthogonal decomposition of an abelian category `C`
(`TauCeti.IsOrthogonalDecomposition`). The `Ext` groups between objects from different factors
vanish in every degree. If `B` is an abelian category and `G : B ⥤ C` identifies it with one of the
factors, then `G` induces isomorphisms on `Ext` groups. Such a functor `G` is exact, by
`TauCeti.IsOrthogonalDecomposition.isLeftAdjoint_of_iso` and
`TauCeti.IsOrthogonalDecomposition.isRightAdjoint_of_iso`.

## Main results

* `TauCeti.IsOrthogonalDecomposition.ext_eq_zero`: `Ext` groups between objects from different
  factors vanish.
* `TauCeti.IsOrthogonalDecomposition.mapExtAddHom_bijective`: the `Ext` groups of a factor are those
  of `C`.
-/

public section

universe w' w'' w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian

namespace TauCeti.IsOrthogonalDecomposition

variable {T : Type w} {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w'} C]
  {A : T → Type u₂} [∀ t, Category.{v₂} (A t)] {F : ∀ t, A t ⥤ C}
  (h : IsOrthogonalDecomposition F)
include h

/-- **The `Ext` groups between objects from different factors of an orthogonal decomposition
vanish**, in every degree. -/
theorem ext_eq_zero {s t : T} (hst : s ≠ t) {X : A s} {Y : A t} {n : ℕ}
    (x : Ext ((F s).obj X) ((F t).obj Y) n) : x = 0 := by
  -- the projection to the components in `A s` is `1` on `F s X` and `0` on `F t Y`
  have hX : (h.projection s).app ((F s).obj X) = (1 : ℤ) • 𝟙 _ := by simp
  have hY : (h.projection s).app ((F t).obj Y) = (0 : ℤ) • 𝟙 _ := by
    rw [h.projection_app_of_ne hst.symm, zero_smul]
  have := (h.projection s).subsingleton_ext_of_isUnit_sub hX hY (by simp) n
  exact Subsingleton.elim x 0

/-- **The `Ext` groups of a factor of an orthogonal decomposition are those of the whole
category**: a functor `G : B ⥤ C` that identifies an abelian category `B` with the factor `A t`, by
an equivalence `E : B ⥤ A t` and an isomorphism `E ⋙ F t ≅ G`, is bijective on `Ext` groups. The
exactness of `G` is assumed only to state this; it holds by
`TauCeti.IsOrthogonalDecomposition.isLeftAdjoint_of_iso` and
`TauCeti.IsOrthogonalDecomposition.isRightAdjoint_of_iso`. -/
theorem mapExtAddHom_bijective {B : Type u₃} [Category.{v₃} B] [Abelian B] [HasExt.{w''} B] {t : T}
    {E : B ⥤ A t} [E.IsEquivalence] {G : B ⥤ C} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : E ⋙ F t ≅ G) (X Y : B) (n : ℕ) :
    Function.Bijective (G.mapExtAddHom X Y n) := by
  have := h.full t
  have := h.faithful t
  have : G.Full := .of_iso e
  have : G.Faithful := .of_iso e
  have := (h.componentAdjunction t).isLeftAdjoint
  have : PreservesFiniteColimits (h.component t ⋙ E.inv) := inferInstance
  exact ((E.adjunction.comp (h.adjunctionComponent t)).ofNatIsoLeft
    e).mapExt_bijective_of_isIso_unit_app X Y n

end TauCeti.IsOrthogonalDecomposition
