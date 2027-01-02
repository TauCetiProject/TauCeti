/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Local equality of ideal sheaves on a blowup

Equality can be checked on the blowups of local spectra at points of the center and on
the complement of the exceptional divisor.
-/

public section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- Two ideals on a blowup agree if their pullbacks to the blowup of the spectrum of the local
ring at each point of the center agree, and they agree on the exceptional complement. -/
theorem eq_of_comap_blowupMap_fromSpecStalk_of_comap_exceptionalCompl
    (I : X.IdealSheafData) {D F : I.blowup.IdealSheafData}
    (hlocal : ∀ p ∈ I.support, D.comap (I.blowupMap (X.fromSpecStalk p)) =
      F.comap (I.blowupMap (X.fromSpecStalk p)))
    (hoff : let W : I.blowup.Opens := (I.comap I.blowupToBase).support.compl
      D.comap W.ι = F.comap W.ι) : D = F := by
  have h (R : Type u) [CommRing R] [IsLocalRing R] (q : Spec (.of R) ⟶ I.blowup) :
      D.comap q = F.comap q := by
    let π := I.blowupToBase
    let p := (q ≫ π) (closedPoint R)
    by_cases hp : p ∈ I.support
    · obtain ⟨φ, hφ⟩ := Scheme.exists_eq_SpecMap_comp_fromSpecStalk (q ≫ π)
        (rfl : (q ≫ π) (closedPoint R) = p)
      let sq := I.isPullback_blowupMap_of_flat (X.fromSpecStalk p)
      rw [← sq.lift_snd (Spec.map φ) q hφ.symm, comap_comp, comap_comp, hlocal p hp]
    · let W : I.blowup.Opens := (I.comap π).support.compl
      have hw : (closedPoint R : Spec (.of R)) ∈ q ⁻¹ᵁ W := by
        dsimp only [W]
        rw [compl_support_comap, ← Scheme.Hom.comp_preimage]
        exact (Scheme.Hom.mem_preimage (q ≫ π) (x := (closedPoint R : Spec (.of R)))).mpr hp
      have hrange : Set.range q ⊆ Set.range W.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        exact (IsLocalRing.specializes_closedPoint z).mem_open (q ⁻¹ᵁ W).isOpen hw
      rw [← IsOpenImmersion.lift_fac W.ι q hrange, comap_comp, comap_comp, hoff]
  exact le_antisymm (le_of_comap_Spec_isLocalRing fun R _ _ q ↦ (h R q).le)
    (le_of_comap_Spec_isLocalRing fun R _ _ q ↦ (h R q).ge)

end AlgebraicGeometry.Scheme.IdealSheafData
