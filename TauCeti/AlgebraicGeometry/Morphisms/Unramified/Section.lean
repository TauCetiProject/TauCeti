/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Images of sections of unramified morphisms

A section of an unramified morphism is an open immersion. For a separated unramified
morphism, taking its image identifies sections with clopen subschemes mapping isomorphically
to the base (`AlgebraicGeometry.Scheme.Hom.splitEpiEquivClopensWithIsoToBase`). The inverse
sends such a subscheme to the inverse of its structure map followed by its inclusion.

Let `f : X ⟶ Y` be an unramified morphism with preconnected fibres. Every section
`s : Y ⟶ X` of `f` is an isomorphism
(`TauCeti.AlgebraicGeometry.isIso_of_comp_eq_id_of_unramified`), and hence so is `f`. Indeed `s`
is an open immersion, since `s ≫ f = 𝟙 Y` is one and open immersions cancel against unramified
morphisms on the right. The fibres of `f` are discrete, since `f` is locally quasi-finite, and
preconnected, so each of them is the single point it shares with the image of `s`; thus `s` is
surjective.

## References

* The Stacks Project, [Tag 024T](https://stacks.math.columbia.edu/tag/024T).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry TopologicalSpace

variable {X S : Scheme.{u}}

private def clopenSectionImage (s : S ⟶ X) [IsOpenImmersion s] [IsClosedImmersion s] :
    Clopens X :=
  ⟨s.opensRange, by rw [Scheme.Hom.coe_opensRange]; exact s.isClosedMap.isClosed_range,
    s.opensRange.isOpen⟩

private theorem clopenSectionImage_toOpens (s : S ⟶ X) [IsOpenImmersion s]
    [IsClosedImmersion s] : (clopenSectionImage s).toOpens = s.opensRange :=
  (rfl)

private theorem coe_clopenSectionImage (s : S ⟶ X) [IsOpenImmersion s] [IsClosedImmersion s] :
    (clopenSectionImage s : Set X) = Set.range s :=
  Scheme.Hom.coe_opensRange s

/-- Sections of a separated unramified morphism correspond to the open and closed
subschemes of its source that map isomorphically to its target. -/
noncomputable def splitEpiEquivClopensWithIsoToBase (f : X ⟶ S) [Unramified f] [IsSeparated f] :
    SplitEpi f ≃ {U : Clopens X // IsIso (Scheme.Opens.ι U.toOpens ≫ f)} where
  toFun s := by
    have := s.section_.isOpenImmersion_of_comp_eq_id s.id
    have := s.section_.isClosedImmersion_of_comp_eq_id s.id
    refine ⟨clopenSectionImage s.section_, ?_⟩
    rw [clopenSectionImage_toOpens, s.section_.isIso_opensRange_ι_comp_iff, s.id]
    infer_instance
  invFun U :=
    have := U.property
    ⟨inv (Scheme.Opens.ι U.val.toOpens ≫ f) ≫ Scheme.Opens.ι U.val.toOpens, by simp⟩
  left_inv s := by
    have := s.section_.isOpenImmersion_of_comp_eq_id s.id
    have : IsIso (s.section_.opensRange.ι ≫ f) :=
      (s.section_.isIso_opensRange_ι_comp_iff f).2 (s.id ▸ inferInstance)
    have hinv : inv (s.section_.opensRange.ι ≫ f) = s.section_.isoOpensRange.hom :=
      IsIso.inv_eq_of_inv_hom_id (by simp)
    have h (V : X.Opens) (hV : V = s.section_.opensRange) [IsIso (V.ι ≫ f)] :
        inv (V.ι ≫ f) ≫ V.ι = s.section_ := by
      subst V
      rw [hinv, s.section_.isoOpensRange_hom_ι]
    have := s.section_.isClosedImmersion_of_comp_eq_id s.id
    apply SplitEpi.ext
    exact @h _ (clopenSectionImage_toOpens _) (by
      rw [clopenSectionImage_toOpens]
      infer_instance)
  right_inv U := by
    have := U.property
    apply Subtype.ext
    apply SetLike.coe_injective
    let i := Scheme.Opens.ι U.val.toOpens
    have hcomp : ⇑(inv (i ≫ f) ≫ i) = i ∘ inv (i ≫ f) :=
      funext (Scheme.Hom.comp_apply _ _)
    dsimp only
    rw [coe_clopenSectionImage, hcomp]
    exact ((inv (i ≫ f)).surjective.range_comp i).trans (Scheme.Opens.range_ι _)

/-- The underlying set of the clopen subscheme attached to a section is its image. -/
@[simp]
theorem coe_splitEpiEquivClopensWithIsoToBase_apply (f : X ⟶ S) [Unramified f] [IsSeparated f]
    (s : SplitEpi f) : ((f.splitEpiEquivClopensWithIsoToBase s).val : Set X) =
      Set.range s.section_ := by
  have := s.section_.isOpenImmersion_of_comp_eq_id s.id
  have := s.section_.isClosedImmersion_of_comp_eq_id s.id
  exact coe_clopenSectionImage _

/-- Recover the section by inverting the structure map on the clopen subscheme. -/
@[simp]
theorem splitEpiEquivClopensWithIsoToBase_symm_apply_section_ (f : X ⟶ S)
    [Unramified f] [IsSeparated f]
    (U : {U : Clopens X // IsIso (Scheme.Opens.ι U.toOpens ≫ f)}) :
    letI := U.property
    (f.splitEpiEquivClopensWithIsoToBase.symm U).section_ =
      inv (Scheme.Opens.ι U.val.toOpens ≫ f) ≫ Scheme.Opens.ι U.val.toOpens :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

/-- A section of an unramified morphism with preconnected fibres is an isomorphism. -/
theorem isIso_of_comp_eq_id_of_unramified {X Y : Scheme.{u}} (f : X ⟶ Y) [Unramified f]
    (hf : ∀ y : Y, _root_.IsPreconnected (f ⁻¹' {y})) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    IsIso s := by
  have := s.isOpenImmersion_of_comp_eq_id hs
  refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨this, ⟨fun x ↦ ?_⟩⟩
  -- The fibre through `x` is discrete and preconnected, so it is the point `s (f x)`.
  have hsub : (f ⁻¹' {f x}).Subsingleton :=
    (hf _).isDiscrete_iff_subsingleton.mp (f.isDiscrete_preimage_singleton _)
  refine ⟨f x, hsub ?_ (Set.mem_preimage.2 (Set.mem_singleton _))⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← Scheme.Hom.comp_apply, hs]
  simp

end TauCeti.AlgebraicGeometry
