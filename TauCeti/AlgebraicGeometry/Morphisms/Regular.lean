/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

/-!
# Regularity on affine sections of scheme morphisms

`TauCeti.AlgebraicGeometry.AffineSectionsRegular` requires `RingHom.RegularAlgebraMap`
on the section maps of compatible affine opens. The theorem
`TauCeti.AlgebraicGeometry.AffineSectionsRegular.iff_affineLocally` connects this condition
to Mathlib’s `affineLocally`. Smooth morphisms satisfy the condition, and morphisms
satisfying it are flat. The comparison with fibrewise regularity is not established here.

## References

* The Stacks Project, Definition 37.21.1 (Tag 07R7), Lemma 37.21.2 (Tag 07R8),
  and Lemma 37.21.3 (Tag 07R9).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- The affine-section condition for regularity: for each affine open `U` of the target
and affine open `V` of the source contained in `f ⁻¹ᵁ U`, the section map
from `Γ(Y, U)` to `Γ(X, V)` is regular. This is the affine condition in
Stacks Project, Tag 07R8, not the fibrewise definition in Tag 07R7.
No finite-presentation hypothesis is imposed. -/
class AffineSectionsRegular (f : X ⟶ Y) : Prop where
  /-- The section map on a compatible pair of affine opens is a regular ring map. -/
  regularAlgebraMap_appLE {U : Y.Opens} (hU : IsAffineOpen U)
      {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
      (f.appLE U V e).hom.RegularAlgebraMap

/-- Regularity of all compatible affine section maps is the specialization of
`affineLocally` to `RingHom.RegularAlgebraMap`. -/
theorem AffineSectionsRegular.iff_affineLocally (f : X ⟶ Y) :
    AffineSectionsRegular f ↔ affineLocally RingHom.RegularAlgebraMap f := by
  rw [affineLocally_iff_forall_isAffineOpen]
  exact ⟨fun h ↦ h.regularAlgebraMap_appLE, fun h ↦ ⟨h⟩⟩

/-- A smooth morphism has regular affine section maps because these maps are smooth
(see Stacks Project, Tag 07R9). -/
instance (priority := low) AffineSectionsRegular.of_smooth (f : X ⟶ Y) [Smooth f] :
    AffineSectionsRegular f where
  regularAlgebraMap_appLE {_} hU {_} hV e := by
    rw [RingHom.regularAlgebraMap_iff]
    let := (f.smooth_appLE hU hV e).toAlgebra
    infer_instance

/-- A morphism with regular affine section maps is flat. -/
instance (priority := low) AffineSectionsRegular.flat (f : X ⟶ Y) [AffineSectionsRegular f] :
    Flat f := by
  have hle : affineLocally RingHom.RegularAlgebraMap ≤ affineLocally RingHom.Flat :=
    affineLocally_le fun {_ _ _ _ φ} h ↦ by
      let := φ.toAlgebra
      rw [← φ.algebraMap_toAlgebra, RingHom.regularAlgebraMap_algebraMap_iff] at h
      exact h.flat
  rw [HasRingHomProperty.eq_affineLocally @Flat]
  exact hle _ ((AffineSectionsRegular.iff_affineLocally f).mp inferInstance)

/-- The identity satisfies the affine-section condition, even for nested affine opens
whose restriction map is not a localization. -/
example (X : Scheme.{u}) : AffineSectionsRegular (𝟙 X) := inferInstance

/-- The structure morphism of the dual numbers over a field does not satisfy the
affine-section condition: its source has nonreduced global sections. -/
example (k : Type u) [Field k] :
    ¬ AffineSectionsRegular (Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))) := by
  let X := Spec (CommRingCat.of (TrivSqZeroExt k k))
  let Y := Spec (CommRingCat.of k)
  let f : X ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))
  intro h
  let : Field Γ(Y, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.isField
      (Field.toIsField k)).toField
  have e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := by
    simpa only [f.preimage_top] using (le_top : (⊤ : X.Opens) ≤ ⊤)
  let := (f.appLE ⊤ ⊤ e).hom.toAlgebra
  have hreg : Excellence.RegularAlgebraMap Γ(Y, ⊤) Γ(X, ⊤) :=
    (RingHom.regularAlgebraMap_iff _).mp
      (h.regularAlgebraMap_appLE (isAffineOpen_top Y) (isAffineOpen_top X) e)
  have hgeo := (Excellence.regularAlgebraMap_iff_geometricallyRegular _ _).mp hreg
  have : IsRegularRing Γ(X, ⊤) := hgeo.isRegularRing _
  let iso := (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).commRingCatIsoToRingEquiv
  have : IsReduced (TrivSqZeroExt k k) := isReduced_of_injective iso.symm iso.symm.injective
  exact DualNumber.not_isReduced (R := k) inferInstance

end TauCeti.AlgebraicGeometry
