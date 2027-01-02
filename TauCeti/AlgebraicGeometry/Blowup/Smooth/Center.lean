/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Smooth
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular.Stalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Regular
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Smooth blowups over a perfect field

The blowup of a smooth scheme over a perfect field along a smooth closed subscheme is
smooth. On the exceptional divisor this follows from its Cartier property and from
local regular sequences generating the center. Away from the center the blowup is an
isomorphism.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f]

private theorem isRegularLocalRing_stalk_blowup_of_notMem_support
    (f : X ⟶ Spec (.of k)) [Smooth f] (P : X.IdealSheafData) {z : P.blowup}
    (hz : P.blowupToBase z ∉ P.support) :
    IsRegularLocalRing (P.blowup.presheaf.stalk z) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsRegularLocalRing (X.presheaf.stalk (P.blowupToBase z)) :=
    isRegularLocalRing_stalk_of_smooth f _
  have : IsIso (P.blowupToBase.stalkMap z) := P.blowupToBase.isIso_stalkMap_of_mem_isoLocus
    ((P.blowupToBase.le_isoLocus_iff (U := P.support.compl)).mpr inferInstance hz)
  exact IsRegularLocalRing.of_ringEquiv
    (asIso (P.blowupToBase.stalkMap z)).commRingCatIsoToRingEquiv

private theorem smooth_blowupToBase_comp_of_isRegularLocalRing_stalk_of_mem_support
    [PerfectField k] (f : X ⟶ Spec (.of k)) [Smooth f] (P : X.IdealSheafData)
    (hreg : ∀ z : P.blowup, P.blowupToBase z ∈ P.support →
      IsRegularLocalRing (P.blowup.presheaf.stalk z)) :
    Smooth (P.blowupToBase ≫ f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : ∀ z : P.blowup, IsRegularLocalRing (P.blowup.presheaf.stalk z) := fun z ↦ by
    by_cases hz : P.blowupToBase z ∈ P.support
    · exact hreg z hz
    · exact isRegularLocalRing_stalk_blowup_of_notMem_support f P hz
  exact (P.blowupToBase ≫ f).smooth_of_isRegularLocalRing_stalk

/-- Blowing up a smooth scheme over a perfect field along a smooth regular center gives
a smooth scheme. The smoothness assertion needs no choice of relative dimensions. -/
private theorem smooth_blowupToBase_comp_of_isLocallyRegular [PerfectField k] (P : X.IdealSheafData)
    [Smooth (P.subschemeι ≫ f)] {c : ℕ} (hP : P.IsLocallyRegular c) :
    Smooth (P.blowupToBase ≫ f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let π := P.blowupToBase
  let E := P.comap π
  let p := subschemeMap E P π (P.le_map_comap π)
  have : SmoothOfRelativeDimension (c - 1) p :=
    P.smoothOfRelativeDimension_subschemeMap_exceptional hP
  have : Smooth p := SmoothOfRelativeDimension.smooth (c - 1) p
  have he : Smooth (E.subschemeι ≫ π ≫ f) := by
    rw [← subschemeMap_subschemeι_assoc E P π (P.le_map_comap π)]
    exact inferInstanceAs (Smooth (p ≫ P.subschemeι ≫ f))
  have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian π
  refine smooth_blowupToBase_comp_of_isRegularLocalRing_stalk_of_mem_support f P fun z hz ↦ ?_
  have hEz : z ∈ E.support := by
    rw [show E.support = P.support.preimage π.continuous from P.support_comap π]
    exact hz
  exact P.isEffectiveCartier_comap_blowupToBase.isRegularLocalRing_stalk_of_mem_support
    (fun y ↦ isRegularLocalRing_stalk_of_smooth (E.subschemeι ≫ π ≫ f) y) hEz

/-- The blowup of a smooth scheme along a smooth closed subscheme is smooth over
a perfect field, with no hypothesis of constant codimension for the center. -/
theorem smooth_blowupToBase_comp_of_smooth_subscheme [PerfectField k] (P : X.IdealSheafData)
    [Smooth (P.subschemeι ≫ f)] : Smooth (P.blowupToBase ≫ f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine smooth_blowupToBase_comp_of_isRegularLocalRing_stalk_of_mem_support f P fun z hz ↦ ?_
  have := isRegularLocalRing_stalk_of_smooth f (P.blowupToBase z)
  have := P.isRegularLocalRing_quotient_stalkIdeal_of_smooth f hz
  obtain ⟨rs, hrs, hr⟩ := Ideal.exists_isRegular_ofList_eq_of_isRegularLocalRing_quotient
    (P.stalkIdeal (P.blowupToBase z))
  obtain ⟨U, hU, us, _, hu, hspan⟩ :=
    P.exists_isRegular_ofList_eq_ideal_of_stalkIdeal hz hr hrs
  have hU₀ : IsAffineOpen U.val := U.property
  let g := hU₀.fromSpec
  let C := P.comap g
  let b := P.blowupMap g
  have hb : z ∈ b.opensRange := by
    -- Use the description of the chart's image above the affine open.
    change z ∈ (P.blowupMap g).opensRange
    rw [P.opensRange_blowupMap g, hU₀.opensRange_fromSpec]
    exact hU
  obtain ⟨w, rfl⟩ := hb
  have hC : C.IsLocallyRegular us.length :=
    P.isLocallyRegular_comap_fromSpec_of_ideal_eq_ofList hU₀ hu hspan
  -- Smoothness on the affine chart gives regularity at the original blowup point.
  let p := subschemeMap C P g (P.le_map_comap g)
  have : IsOpenImmersion p :=
    MorphismProperty.of_isPullback (P.isPullback_comap_subschemeι g) inferInstance
  have : Smooth (g ≫ f) := inferInstance
  have : Smooth (C.subschemeι ≫ g ≫ f) := by
    rw [← subschemeMap_subschemeι_assoc C P g (P.le_map_comap g)]
    exact inferInstanceAs (Smooth (p ≫ P.subschemeι ≫ f))
  have hs : Smooth (C.blowupToBase ≫ g ≫ f) :=
    C.smooth_blowupToBase_comp_of_isLocallyRegular (g ≫ f) hC
  have : IsRegularLocalRing (C.blowup.presheaf.stalk w) :=
    isRegularLocalRing_stalk_of_smooth (C.blowupToBase ≫ g ≫ f) w
  exact IsRegularLocalRing.of_ringEquiv (asIso (b.stalkMap w)).symm.commRingCatIsoToRingEquiv

end AlgebraicGeometry.Scheme.IdealSheafData
