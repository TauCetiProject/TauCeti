/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Quotient
public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.SupportedOn

/-!
# Restriction of the Balmer spectrum

For a subset `U` of the Balmer spectrum, kill the objects supported outside `U`.
The spectrum of this Verdier quotient recovers precisely `U` if and only if its
complement is the support of a class of objects. In a braided category this means
the complement is Thomason. In particular, for a quasi-compact open `U`, the witness
is `classSupp_supportedOn` applied to the open complement in the inverse topology.

This treats the Verdier quotient step of the restriction construction before idempotent
completion.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra
  of endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Construction 6.1 and Remark 6.2.
* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), Definition 5.12.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits ObjectProperty Pretriangulated Set Topology

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [MonoidalCategory C]
  [MonoidalCategory D] (U : Set (Spc C)) (L : C ⥤ D)
  [L.IsLocalization (supportedOn Uᶜ).trW] [L.Monoidal] [L.CommShift ℤ] [L.IsTriangulated]

omit [IsTriangulated C] in
/-- The complement of a quasi-compact open is the support of a class of objects. -/
theorem exists_classSupp_eq_compl_of_isOpen_of_isCompact [BraidedCategory C]
    (hU : IsOpen U) (hc : IsCompact U) : ∃ J : ObjectProperty C, classSupp J = Uᶜ :=
  ⟨_, classSupp_supportedOn (isOpen_inverseTopology_of_isClosed hU.isClosed_compl
    (by simpa only [compl_compl] using hc))⟩

/-- Killing objects supported outside `U` recovers exactly `U` on spectra precisely when
every point outside `U` is detected by some object supported outside `U`. -/
theorem range_comap_supportedOn_compl_iff :
    range (comap L) = U ↔ ∃ J : ObjectProperty C, classSupp J = Uᶜ := by
  have h : range (comap L) = (classSupp (supportedOn Uᶜ))ᶜ := by
    rw [range_comap_of_isLocalization (supportedOn Uᶜ) L]
    ext P
    simp only [mem_ofPred_eq, mem_compl_iff, mem_classSupp_iff_not_le, not_not]
  rw [h, compl_eq_comm, ← gc_classSupp_supportedOn.exists_eq_l]
  exact exists_congr fun _ ↦ eq_comm

/-- The spectrum of the quotient by objects supported outside `U`, identified with `U`.
This is the quotient step of Balmer (2010), Remark 6.2.
It restricts the codomain of `TauCeti.Spc.homeomorphOfIsLocalization`.
For a quasi-compact open in a braided category one can take the class of all objects
supported on the complement. -/
noncomputable def homeomorphOfSupportedOnCompl
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) : Spc D ≃ₜ U :=
  (homeomorphOfIsLocalization (supportedOn Uᶜ) L).trans
    (Homeomorph.setCongr ((range_comap_of_isLocalization (supportedOn Uᶜ) L).symm.trans
      ((range_comap_supportedOn_compl_iff U L).2 hU)))

@[simp]
lemma coe_homeomorphOfSupportedOnCompl_apply
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) (P : Spc D) :
    (homeomorphOfSupportedOnCompl U L hU P : Spc C) = comap L P :=
  coe_homeomorphOfIsLocalization_apply (supportedOn Uᶜ) L P

/-- The prime over a point of `U` contains a localized object exactly when the
original prime contains the object. -/
@[simp]
lemma homeomorphOfSupportedOnCompl_symm_apply_asIdeal_obj
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) (P : U) (X : C) :
    ((homeomorphOfSupportedOnCompl U L hU).symm P).asIdeal (L.obj X) ↔ P.val.asIdeal X := by
  obtain ⟨Q, rfl⟩ := (homeomorphOfSupportedOnCompl U L hU).surjective P
  simp

/-- The support of a localized object is the restriction of its original support to `U`. -/
theorem image_comap_supp_of_supportedOn_compl
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) (X : C) :
    comap L '' supp (L.obj X) = supp X ∩ U := by
  rw [image_comap_supp, (range_comap_supportedOn_compl_iff U L).2 hU]

/-- Under the restriction homeomorphism, the support of a localized object is the
preimage of its original support along the inclusion of the open subset. -/
theorem image_homeomorphOfSupportedOnCompl_supp
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) (X : C) :
    homeomorphOfSupportedOnCompl U L hU '' supp (L.obj X) = Subtype.val ⁻¹' supp X := by
  ext P
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage, mem_preimage, mem_supp_iff,
    mem_supp_iff, homeomorphOfSupportedOnCompl_symm_apply_asIdeal_obj]

end TauCeti.Spc
