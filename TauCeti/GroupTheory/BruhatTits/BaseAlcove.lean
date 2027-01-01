/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.Facet

/-!
# Base alcoves and depth-zero root groups

A base alcove is an alcove with a chosen point. For finitely many roots, the depth-zero
root groups entering the Iwahori subgroup are independent of this choice. They determine
the entire facet, and reverse inclusion of these families detects its faces. This also
works for nonreduced systems because each filtration jump gives an affine wall after
positive rescaling when there are finitely many roots.

See Bruhat–Tits, *Groupes réductifs sur un corps local I*, §§6.2 and 6.4.
-/

public section

namespace TauCeti.BruhatTits

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} {G : Type*} [Group G] {D : RootDatum P G} {φ : Valuation D}

/-- An alcove with a chosen point. Its facet is determined by the point, including
in apartments with central directions where the closed alcove may have no vertices. -/
@[ext]
structure BaseAlcove (φ : Valuation D) where
  /-- The chosen point of the alcove. -/
  point : Apartment φ
  /-- No wall contains the chosen point. -/
  isAlcove : point.facet.IsAlcove

namespace BaseAlcove

/-- The closed alcove, including the carriers of all faces in the facet order. -/
def closure (C : BaseAlcove φ) : Set (Apartment φ) :=
  {x | x.facet ≤ C.point.facet}

@[simp]
theorem mem_closure_iff {C : BaseAlcove φ} {x : Apartment φ} :
    x ∈ C.closure ↔ x.facet ≤ C.point.facet :=
  Iff.rfl

/-- A point lies in the closed alcove exactly when the segment from it to the
chosen point, excluding its initial endpoint, stays in the alcove carrier. -/
theorem mem_closure_iff_forall_lineMap_mem {C : BaseAlcove φ} {x : Apartment φ} :
    x ∈ C.closure ↔ ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      AffineMap.lineMap x C.point t ∈ C.point.facet.carrier :=
  mem_closure_iff.trans
    ⟨fun h _ ↦ Facet.lineMap_mem_carrier_of_le h (Facet.mem_carrier_facet x)
      (Facet.mem_carrier_facet C.point),
      Facet.le_of_forall_lineMap_mem (Facet.mem_carrier_facet x)⟩

variable [Finite ι]

/-- The closed alcove is precisely where all of its depth-zero groups persist. -/
theorem mem_closure_iff_filtration_le {C : BaseAlcove φ} {x : Apartment φ} :
    x ∈ C.closure ↔ ∀ i, C.point.val.filtration i 0 ≤ x.val.filtration i 0 :=
  mem_closure_iff.trans Apartment.facet_le_iff_filtration_ge

/-- Throughout the alcove carrier, the depth-zero root groups agree with the strict
depth-zero groups at the chosen point. -/
theorem filtration_eq_filtrationGT (C : BaseAlcove φ) {x : Apartment φ}
    (hx : x ∈ C.point.facet.carrier) (i : ι) :
    x.val.filtration i 0 = C.point.val.filtrationGT i 0 :=
  (Apartment.facet_eq_facet_iff_filtration_eq.mp (Facet.mem_carrier.mp hx) i).trans
    (Apartment.isAlcove_facet_iff_filtration_eq_filtrationGT.mp C.isAlcove i)

end BaseAlcove

/-- Every point of a discrete apartment with finitely many roots is in a closed alcove. -/
theorem exists_baseAlcove [Finite ι] (hφ : φ.IsDiscrete) (x : Apartment φ) :
    ∃ C : BaseAlcove φ, x ∈ C.closure := by
  obtain ⟨F, hF, hx⟩ := Facet.exists_isAlcove_le hφ x.facet
  obtain ⟨y, rfl⟩ := Apartment.facet_surjective F
  exact ⟨⟨y, hF⟩, BaseAlcove.mem_closure_iff.mpr hx⟩

end TauCeti.BruhatTits
