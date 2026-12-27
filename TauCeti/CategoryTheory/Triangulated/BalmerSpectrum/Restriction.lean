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

This treats the Verdier quotient step of Balmer and Favi, *Generalized tensor
idempotents and the telescope conjecture*, Definition 5.12, before idempotent completion.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits ObjectProperty Pretriangulated Set

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [MonoidalCategory C]
  [MonoidalCategory D] (U : Set (Spc C)) (L : C ⥤ D)
  [L.IsLocalization (supportedOn Uᶜ).trW] [L.Monoidal] [L.CommShift ℤ] [L.IsTriangulated]

/-- Killing objects supported outside `U` recovers exactly `U` on spectra precisely when
every point outside `U` is detected by some object supported outside `U`. -/
theorem range_comap_supportedOn_compl_iff :
    range (comap L) = U ↔ ∃ J : ObjectProperty C, classSupp J = Uᶜ := by
  have h : range (comap L) = (classSupp (supportedOn Uᶜ))ᶜ := by
    rw [range_comap_of_isLocalization (supportedOn Uᶜ) L]
    ext P
    simp only [mem_ofPred_eq, mem_compl_iff, mem_classSupp_iff_not_le, not_not]
  rw [h, compl_eq_comm, eq_comm]
  refine ⟨fun e ↦ ⟨_, e⟩, ?_⟩
  rintro ⟨J, hJ⟩
  rw [← hJ, gc_classSupp_supportedOn.l_u_l_eq_l]

/-- The spectrum of the quotient by objects supported outside `U`, identified with `U`.
For a quasi-compact open in a braided category one can take the class of all objects
supported on the complement. -/
noncomputable def homeomorphOfSupportedOnCompl
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) : Spc D ≃ₜ U :=
  have := Localization.essSurj L (supportedOn Uᶜ).trW
  (isEmbedding_comap L).toHomeomorph.trans
    (Homeomorph.setCongr ((range_comap_supportedOn_compl_iff U L).2 hU))

@[simp]
lemma coe_homeomorphOfSupportedOnCompl_apply
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) (P : Spc D) :
    (homeomorphOfSupportedOnCompl U L hU P : Spc C) = comap L P := (rfl)

/-- The support of a localized object is the restriction of its original support to `U`. -/
theorem image_comap_supp_of_supportedOn_compl
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) (X : C) :
    comap L '' supp (L.obj X) = supp X ∩ U := by
  rw [← preimage_comap_supp, image_preimage_eq_inter_range,
    (range_comap_supportedOn_compl_iff U L).2 hU]

end TauCeti.Spc
