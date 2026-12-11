/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Restriction

/-!
# Sections of an ideal sheaf along an open immersion

The section ring isomorphism for an open immersion identifies the ideal sections over an open
in the source with the ideal sections over its image. This extends the affine-open formula
`Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion` to arbitrary opens.

Adapted from [jizhi-de-jichi's formalization](https://github.com/TauCetiProject/TauCeti/pull/46534).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A section on the image of an open immersion lies in the ideal if and only if its pullback
lies in the pulled-back ideal. -/
@[simp]
theorem appIso_hom_mem_sections_comap_iff {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] {U : X.Opens} (s : Γ(Y, f ''ᵁ U)) :
    (f.appIso U).hom s ∈ (I.comap f).sections U ↔ s ∈ I.sections (f ''ᵁ U) := by
  simpa only [Iso.hom_inv_id_apply] using I.mem_sections_comap_iff f U ((f.appIso U).hom s)

/-- Pulling back an ideal sheaf along an open immersion identifies its sections on an open
with the original ideal sections on the image open. -/
theorem sections_comap_of_isOpenImmersion {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] (U : X.Opens) :
    (I.comap f).sections U = (I.sections (f ''ᵁ U)).map (f.appIso U).hom.hom := by
  rw [← Iso.commRingCatIsoToRingEquiv_toRingHom, Ideal.map_comap_of_equiv]
  ext t
  exact I.mem_sections_comap_iff f U t

end AlgebraicGeometry.Scheme.IdealSheafData
