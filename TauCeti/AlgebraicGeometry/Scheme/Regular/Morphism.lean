/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

/-!
# Regular morphisms of schemes

`TauCeti.AlgebraicGeometry.IsRegularMorphism` uses `Excellence.RegularAlgebraMap` on
the section maps of compatible affine opens. The theorem
`TauCeti.AlgebraicGeometry.isRegularMorphism_iff_forall_affineOpens` bundles the
affineness conditions using `Scheme.affineOpens`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- A scheme morphism is regular if for each affine open `U` of the target and affine open
`V` of the source contained in `f ⁻¹ᵁ U`, the section map from `Γ(Y, U)` to `Γ(X, V)`
is regular. This is the affine criterion of Stacks, Lemma 37.21.2 (07R8), and imposes
no finite-presentation hypothesis. -/
class IsRegularMorphism (f : X ⟶ Y) : Prop where
  /-- The section map on a compatible pair of affine opens is a regular ring map. -/
  regularAlgebraMap_appLE {U : Y.Opens} (hU : IsAffineOpen U)
      {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
      @Excellence.RegularAlgebraMap Γ(Y, U) Γ(X, V) _ _ (f.appLE U V e).hom.toAlgebra

/-- A morphism `f` is regular exactly when all section maps on compatible pairs of
bundled affine opens are regular. -/
theorem isRegularMorphism_iff_forall_affineOpens (f : X ⟶ Y) :
    IsRegularMorphism f ↔
      ∀ (U : Y.affineOpens) (V : X.affineOpens) (e : V.val ≤ f ⁻¹ᵁ U.val),
        @Excellence.RegularAlgebraMap Γ(Y, U) Γ(X, V) _ _ (f.appLE U V e).hom.toAlgebra := by
  constructor
  · intro h U V e
    exact h.regularAlgebraMap_appLE U.property V.property e
  · intro h
    exact ⟨fun {U} hU {V} hV e ↦ h ⟨U, hU⟩ ⟨V, hV⟩ e⟩

end TauCeti.AlgebraicGeometry
