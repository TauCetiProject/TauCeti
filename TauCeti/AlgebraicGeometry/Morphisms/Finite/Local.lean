/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Scheme.Opens

import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal

/-!
# Zariski locality of finite morphisms

Finite morphisms are local on the target. The cover restriction theorem is kept with the
finite-morphism infrastructure so it can be used by geometric limit arguments and other
consumers independently of any particular descent presentation. A morphism finite over an open
`U` is finite over every smaller open, and over an affine open `V` over which it is finite, the
map `Γ(Y, V) → Γ(X, f⁻¹ V)` is finite. This is the form in which finiteness over a neighbourhood
of a point enters local computations on rings of sections.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism finite over every member of an open cover is finite over the covered open. -/
theorem isFinite_morphismRestrict_of_cover
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    {B : Type*} (U : B → Y.Opens)
    (hcover : V ≤ ⨆ b, U b) (hfin : ∀ b, IsFinite (f ∣_ U b)) :
    IsFinite (f ∣_ V) := by
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite)
    (fun b ↦ V.ι ⁻¹ᵁ U b)
  · apply top_unique
    intro x _
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover x.property)
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨b, ?_⟩
    -- Membership in the preimage open is membership of the original point.
    change x.val ∈ U b
    exact hb
  · intro b
    apply (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
      (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U b))).mpr
    have H := IsZariskiLocalAtTarget.restrict (P := @IsFinite) (hfin b)
      ((U b).ι ⁻¹ᵁ V)
    have H' := (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
      (morphismRestrictRestrict f (U b) ((U b).ι ⁻¹ᵁ V))).mp H
    have he : (U b).ι ''ᵁ ((U b).ι ⁻¹ᵁ V) = V.ι ''ᵁ (V.ι ⁻¹ᵁ U b) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, inf_comm]
    rw [he] at H'
    exact H'

/-- A morphism finite over an open is finite over every smaller open. -/
theorem isFinite_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens}
    (hVU : V ≤ U) [IsFinite (f ∣_ U)] : IsFinite (f ∣_ V) :=
  f.isFinite_morphismRestrict_of_cover V (fun _ : Unit ↦ U) (le_iSup_of_le () hVU)
    fun _ ↦ inferInstance

/-- If `f` is finite over an affine open `V`, then `Γ(Y, V) → Γ(X, f⁻¹ V)` is finite. -/
theorem finite_app_of_isFinite_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) {V : Y.Opens}
    (hV : IsAffineOpen V) [IsFinite (f ∣_ V)] : (f.app V).hom.Finite := by
  have : IsAffine V := hV
  have h := (f ∣_ V).finite_appTop
  rw [appTop, morphismRestrict_app'] at h
  rw [← appLE_eq_app]
  -- The sections of `f ∣_ V` over the whole of `V` are those of `f` over `V`, up to the
  -- identifications `V.ι ''ᵁ ⊤ = V` and `(f⁻¹ V).ι ''ᵁ (f ∣_ V)⁻¹ ⊤ = f⁻¹ V`.
  exact (appLE_congr _ _ (Scheme.Opens.ι_image_top V)
    ((image_morphismRestrict_preimage f V ⊤).trans (by rw [Scheme.Opens.ι_image_top]))
    (fun g ↦ g.hom.Finite)).mp h

end AlgebraicGeometry.Scheme.Hom
