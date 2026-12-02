/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.DualNumber
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

/-!
# Regular morphisms of schemes

`TauCeti.AlgebraicGeometry.IsRegularMorphism` uses `Excellence.RegularAlgebraMap` on
the section maps of compatible affine opens. The theorem
`TauCeti.AlgebraicGeometry.isRegularMorphism_iff_forall_affineOpens` bundles the
affineness conditions using `Scheme.affineOpens`. The instance
`TauCeti.AlgebraicGeometry.IsRegularMorphism.of_smooth` applies to smooth morphisms,
including identities. The comparison with a fibrewise definition and the affine-cover
criterion are not established here.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- A scheme morphism is regular if for each affine open `U` of the target and affine open
`V` of the source contained in `f ⁻¹ᵁ U`, the section map from `Γ(Y, U)` to `Γ(X, V)`
is regular. This definition imposes no finite-presentation hypothesis. -/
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

/-- A smooth morphism satisfies the affine-section definition of regularity: its
maps on compatible pairs of affine opens are smooth ring maps. -/
instance (priority := low) IsRegularMorphism.of_smooth (f : X ⟶ Y) [Smooth f] :
    IsRegularMorphism f where
  regularAlgebraMap_appLE {_} hU {_} hV e := by
    let := (f.smooth_appLE hU hV e).toAlgebra
    infer_instance

/-- The identity satisfies the affine-section definition, even for nested affine opens
whose restriction map is not a localization. -/
example (X : Scheme.{u}) : IsRegularMorphism (𝟙 X) := inferInstance

/-- The structure morphism of the dual numbers over a field does not satisfy the
affine-section definition: its source has nonreduced global sections. -/
example (k : Type u) [Field k] :
    ¬ IsRegularMorphism (Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))) := by
  let X := Spec (CommRingCat.of (TrivSqZeroExt k k))
  let Y := Spec (CommRingCat.of k)
  let f : X ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))
  intro h
  let : Field Γ(Y, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.isField
      (Field.toIsField k)).toField
  have e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := le_rfl
  let := (f.appLE ⊤ ⊤ e).hom.toAlgebra
  have hreg : Excellence.RegularAlgebraMap Γ(Y, ⊤) Γ(X, ⊤) :=
    h.regularAlgebraMap_appLE (isAffineOpen_top Y) (isAffineOpen_top X) e
  have hgeo := (Excellence.regularAlgebraMap_iff_geometricallyRegular _ _).mp hreg
  have : IsRegularRing Γ(X, ⊤) := hgeo.isRegularRing _
  let iso := (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).commRingCatIsoToRingEquiv
  have : IsReduced (TrivSqZeroExt k k) := isReduced_of_injective iso.symm iso.symm.injective
  simpa using congrArg TrivSqZeroExt.snd (TrivSqZeroExt.isNilpotent_inr (R := k) (1 : k)).eq_zero

end TauCeti.AlgebraicGeometry
