/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# Adjuncts of morphisms of line bundles

On an integral total space, a map from a pulled-back line bundle to a line bundle
is injective exactly when its direct-image adjunct is nonzero.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X T : Scheme.{u}} [IsIntegral X]

/-- On an integral total space a morphism of pulled-back and target lines is monic
exactly when its direct-image adjunct is nonzero. -/
theorem mono_iff_homEquiv_pullbackPushforwardAdjunction_ne_zero
    (N : InvertibleSheaf T) (q : X ⟶ T) (B : InvertibleSheaf X)
    (a : (Scheme.Modules.pullback q).obj N.obj ⟶ B.obj) :
    Mono a ↔ (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ a ≠ 0 := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction q
  have hzero : adj.homEquiv _ _ a = 0 ↔ a = 0 := (adj.homAddEquiv _ _).map_eq_zero_iff
  constructor
  · intro hm h
    have := SheafOfModules.isInvertible_pullback q N.obj
    exact Scheme.Modules.not_isZero_of_isInvertible _
      (IsZero.of_mono_eq_zero a (hzero.mp h))
  · intro h
    let A := (pullback q).obj N
    let e : A.obj ≅ (Scheme.Modules.pullback q).obj N.obj := eqToIso (pullback_obj_obj q N)
    have := A.mono_of_ne_zero B (φ := e.hom ≫ a)
      (fun hz ↦ h (hzero.mpr ((comp_eq_zero_iff_of_epi e.hom).mp hz)))
    simpa only [Iso.inv_hom_id_assoc] using mono_comp e.inv (e.hom ≫ a)

/-- Monicity of the direct-image adjunct suffices for monicity of the original
morphism of line bundles. -/
theorem mono_of_mono_homEquiv_pullbackPushforwardAdjunction
    (N : InvertibleSheaf T) (q : X ⟶ T) (B : InvertibleSheaf X)
    (a : (Scheme.Modules.pullback q).obj N.obj ⟶ B.obj)
    [Mono ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _ a)] : Mono a := by
  have : Nonempty T := IsIntegral.nonempty (X := X) |>.map q
  apply (mono_iff_homEquiv_pullbackPushforwardAdjunction_ne_zero N q B a).mpr
  intro h
  exact Scheme.Modules.not_isZero_of_isInvertible N.obj (IsZero.of_mono_eq_zero _ h)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
