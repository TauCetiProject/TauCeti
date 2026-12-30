/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Dense
public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Quotient
public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.SupportedOn
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Quotient
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.CategoryTheory.Monoidal.Shift
import TauCeti.CategoryTheory.ObjectProperty.Map

/-!
# Restriction of the Balmer spectrum

For a subset `U` of the Balmer spectrum, kill the objects supported outside `U`.
The spectrum of this Verdier quotient recovers precisely `U` if and only if its
complement is the support of a class of objects. In a braided category this means
the complement is Thomason. In particular, for a quasi-compact open `U`, the witness
is `classSupp_supportedOn` applied to the open complement in the inverse topology.

The restriction `C(U)` of a tensor triangulated category `C` to `U` is the idempotent completion of
this Verdier quotient. Idempotent completion does not change the spectrum, so the spectrum of `C(U)`
is `U` under the same condition.

## Main declarations

* `TauCeti.Spc.homeomorphOfSupportedOnCompl`: the spectrum of the Verdier quotient is `U`;
* `TauCeti.Spc.Restriction` and `TauCeti.Spc.restrictionFunctor`: the category `C(U)` and the
  functor from `C` to it, with `TauCeti.Spc.restrictionFunctorIso` for its description as a
  composite;
* `TauCeti.Spc.commShiftIso_tensorLeft_hom_app_μ_restrictionFunctor` and
  `TauCeti.Spc.commShiftIso_tensorRight_hom_app_μ_restrictionFunctor`: compatibility of the
  tensorator of this functor with the shifts;
* `TauCeti.Spc.kernel_restrictionFunctor`: the kernel of this functor consists of the objects
  supported outside `U`;
* `TauCeti.Spc.homeomorphRestriction`: the spectrum of `C(U)` is `U`;
* `TauCeti.Spc.image_homeomorphRestriction_supp`: its effect on supports.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra
  of endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Construction 6.1 and Remark 6.2.
* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), Definition 5.12.
-/

public section

namespace TauCeti.Spc

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated Set Topology

section Quotient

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
preimage of its original support along the inclusion of `U`. -/
theorem image_homeomorphOfSupportedOnCompl_supp
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) (X : C) :
    homeomorphOfSupportedOnCompl U L hU '' supp (L.obj X) = Subtype.val ⁻¹' supp X := by
  ext P
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage, mem_preimage, mem_supp_iff,
    mem_supp_iff, homeomorphOfSupportedOnCompl_symm_apply_asIdeal_obj]

end Quotient

section Restriction

open Idempotents

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C] [BraidedCategory C] [(curriedTensor C).CommShift₂Int]
  [∀ X : C, (tensorLeft X).IsTriangulated] (U : Set (Spc C))

/-- The restriction `C(U)` of a tensor triangulated category `C` to a subset `U` of its Balmer
spectrum (Balmer 2010, Construction 6.1): the idempotent completion of the Verdier quotient of `C`
by the objects supported outside `U`. -/
abbrev Restriction : Type _ := Karoubi (supportedOn Uᶜ).TensorQuotient

/-- The functor from `C` to its restriction `C(U)`: the quotient functor, followed by the embedding
in the idempotent completion. It is a braided monoidal triangle functor. -/
noncomputable def restrictionFunctor : C ⥤ Restriction U :=
  (supportedOn Uᶜ).tensorQuotientFunctor ⋙ toKaroubi _

noncomputable instance : (restrictionFunctor U).Braided :=
  inferInstanceAs ((supportedOn Uᶜ).tensorQuotientFunctor ⋙ toKaroubi _).Braided

noncomputable instance : (restrictionFunctor U).CommShift ℤ :=
  inferInstanceAs (((supportedOn Uᶜ).tensorQuotientFunctor ⋙ toKaroubi _).CommShift ℤ)

instance : (restrictionFunctor U).IsTriangulated :=
  inferInstanceAs ((supportedOn Uᶜ).tensorQuotientFunctor ⋙ toKaroubi _).IsTriangulated

/-- The functor to the restriction `C(U)` is the quotient functor, followed by the embedding in the
idempotent completion. This isomorphism is monoidal and commutes with the shifts. -/
noncomputable def restrictionFunctorIso :
    restrictionFunctor U ≅ (supportedOn Uᶜ).tensorQuotientFunctor ⋙ toKaroubi _ :=
  Iso.refl _

instance : NatTrans.IsMonoidal (restrictionFunctorIso U).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (𝟙 ((supportedOn Uᶜ).tensorQuotientFunctor ⋙ toKaroubi _)))

instance : NatTrans.CommShift (restrictionFunctorIso U).hom ℤ :=
  inferInstanceAs
    (NatTrans.CommShift (𝟙 ((supportedOn Uᶜ).tensorQuotientFunctor ⋙ toKaroubi _)) ℤ)

/-- The tensorator of the functor to the restriction `C(U)` commutes with shifts in the second
variable. -/
@[reassoc]
lemma commShiftIso_tensorLeft_hom_app_μ_restrictionFunctor (X Y : C) (n : ℤ) :
    (restrictionFunctor U).obj X ◁ ((restrictionFunctor U).commShiftIso n).hom.app Y ≫
        ((tensorLeft ((restrictionFunctor U).obj X)).commShiftIso n).hom.app _ ≫
          (Functor.LaxMonoidal.μ (restrictionFunctor U) X Y)⟦n⟧' =
      Functor.LaxMonoidal.μ (restrictionFunctor U) X (Y⟦n⟧) ≫
        (restrictionFunctor U).map (((tensorLeft X).commShiftIso n).hom.app Y) ≫
          ((restrictionFunctor U).commShiftIso n).hom.app (X ⊗ Y) :=
  -- The structures on `restrictionFunctor U` are by definition those of the composite.
  commShiftIso_tensorLeft_hom_app_μ_comp _ _
    (commShiftIso_tensorLeft_hom_app_μ_tensorQuotientFunctor _ X Y n)
    (commShiftIso_tensorLeft_hom_app_μ_toKaroubi _ _ n)

/-- The tensorator of the functor to the restriction `C(U)` commutes with shifts in the first
variable. -/
@[reassoc]
lemma commShiftIso_tensorRight_hom_app_μ_restrictionFunctor (X Y : C) (n : ℤ) :
    ((restrictionFunctor U).commShiftIso n).hom.app X ▷ (restrictionFunctor U).obj Y ≫
        ((tensorRight ((restrictionFunctor U).obj Y)).commShiftIso n).hom.app _ ≫
          (Functor.LaxMonoidal.μ (restrictionFunctor U) X Y)⟦n⟧' =
      Functor.LaxMonoidal.μ (restrictionFunctor U) (X⟦n⟧) Y ≫
        (restrictionFunctor U).map (((tensorRight Y).commShiftIso n).hom.app X) ≫
          ((restrictionFunctor U).commShiftIso n).hom.app (X ⊗ Y) :=
  -- The structures on `restrictionFunctor U` are by definition those of the composite.
  commShiftIso_tensorRight_hom_app_μ_comp _ _
    (commShiftIso_tensorRight_hom_app_μ_tensorQuotientFunctor _ X Y n)
    (commShiftIso_tensorRight_hom_app_μ_toKaroubi _ _ n)

/-- The objects that vanish on `U` are those supported outside `U`. -/
@[simp]
theorem kernel_restrictionFunctor : (restrictionFunctor U).kernel = supportedOn Uᶜ := by
  ext X
  simpa [((restrictionFunctorIso U).app X).isZero_iff, (toKaroubi _).isZero_obj_iff] using
    congr_fun (kernel_tensorQuotientFunctor (supportedOn Uᶜ)) X

/-- **The spectrum of the restriction to `U` is `U`** (Balmer 2010, Remark 6.2), if the complement
of `U` is the support of a class of objects. For a quasi-compact open `U` this holds by
`TauCeti.Spc.exists_classSupp_eq_compl_of_isOpen_of_isCompact`. -/
noncomputable def homeomorphRestriction (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) :
    Spc (Restriction U) ≃ₜ U :=
  (homeomorphKaroubi _).trans
    (homeomorphOfSupportedOnCompl U (supportedOn Uᶜ).tensorQuotientFunctor hU)

@[simp]
lemma coe_homeomorphRestriction_apply (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ)
    (P : Spc (Restriction U)) :
    (homeomorphRestriction U hU P : Spc C) = comap (restrictionFunctor U) P := by
  simp [homeomorphRestriction, comap_congr (restrictionFunctorIso U), comap_comp]

/-- The prime of `C(U)` over a point `P` of `U` consists of the retracts of the restrictions of the
objects of `P`. -/
lemma homeomorphRestriction_symm_apply_asIdeal (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ)
    (P : U) : ((homeomorphRestriction U hU).symm P).asIdeal =
      (P.val.asIdeal.map (restrictionFunctor U)).retractClosure := by
  let q := (supportedOn Uᶜ).tensorQuotientFunctor
  have := Localization.essSurj q (supportedOn Uᶜ).trW
  have h : ((homeomorphOfSupportedOnCompl U q hU).symm P).asIdeal = P.val.asIdeal.map q := by
    obtain ⟨Q, rfl⟩ := (homeomorphOfSupportedOnCompl U q hU).surjective P
    rw [Homeomorph.symm_apply_apply, coe_homeomorphOfSupportedOnCompl_apply, comap_asIdeal,
      map_inverseImage, q.essSurj_iff_essImage_eq_top.1 this, inf_top_eq]
  rw [map_congr _ fun X _ ↦ ⟨(restrictionFunctorIso U).app X⟩, ObjectProperty.map_comp, ← h,
    ← homeomorphKaroubi_symm_apply_asIdeal, homeomorphRestriction, Homeomorph.symm_trans_apply]

/-- The prime of `C(U)` over a point `P` of `U` contains the restriction of an object exactly when
`P` contains the object. -/
@[simp]
lemma homeomorphRestriction_symm_apply_asIdeal_obj
    (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) (P : U) (X : C) :
    ((homeomorphRestriction U hU).symm P).asIdeal ((restrictionFunctor U).obj X) ↔
      P.val.asIdeal X := by
  obtain ⟨Q, rfl⟩ := (homeomorphRestriction U hU).surjective P
  simp

/-- Under the homeomorphism of `Spc C(U)` with `U`, the support of the restriction of an object is
the preimage of its original support along the inclusion of `U`. -/
theorem image_homeomorphRestriction_supp (hU : ∃ J : ObjectProperty C, classSupp J = Uᶜ) (X : C) :
    homeomorphRestriction U hU '' supp ((restrictionFunctor U).obj X) =
      Subtype.val ⁻¹' supp X := by
  ext P
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage, mem_preimage, mem_supp_iff,
    mem_supp_iff, homeomorphRestriction_symm_apply_asIdeal_obj]

/-- The map of spectra given by the restriction to `U` has image `U` precisely when the complement
of `U` is the support of a class of objects. -/
theorem range_comap_restrictionFunctor_iff :
    range (comap (restrictionFunctor U)) = U ↔ ∃ J : ObjectProperty C, classSupp J = Uᶜ := by
  rw [comap_congr (restrictionFunctorIso U), comap_comp, ← coe_homeomorphKaroubi,
    (homeomorphKaroubi _).surjective.range_comp, range_comap_supportedOn_compl_iff]

end Restriction

end TauCeti.Spc
