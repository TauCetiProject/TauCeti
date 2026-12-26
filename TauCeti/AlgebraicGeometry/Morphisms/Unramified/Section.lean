/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Images of sections of unramified morphisms

A section of an unramified morphism is an open immersion. For a separated unramified
morphism, taking its image identifies sections with clopen subschemes mapping isomorphically
to the base (`AlgebraicGeometry.Scheme.Hom.splitEpiEquivClopensWithIsoToBase`). The inverse
sends such a subscheme to the inverse of its structure map followed by its inclusion.

Let `f : X ⟶ Y` be an unramified morphism with preconnected fibres. Every section
`s : Y ⟶ X` of `f` is an isomorphism
(`AlgebraicGeometry.Scheme.Hom.isIso_of_comp_eq_id_of_unramified`), and hence so is `f`. Indeed `s`
is an open immersion, since `s ≫ f = 𝟙 Y` is one and open immersions cancel against unramified
morphisms on the right. The fibres of `f` are discrete, since `f` is locally quasi-finite, and
preconnected, so each of them is the single point it shares with the image of `s`; thus `s` is
surjective.

For an unramified morphism, a family of sections exhibits the source as a coproduct
exactly when each point is covered once
(`AlgebraicGeometry.Scheme.Hom.isIso_sigmaDesc_iff_existsUnique_section`). Over a one-point
base this amounts to a bijection on points
(`AlgebraicGeometry.Scheme.Hom.isIso_sigmaDesc_iff_bijective_of_subsingleton`).

## References

* The Stacks Project, [Tag 024T](https://stacks.math.columbia.edu/tag/024T).

-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry TopologicalSpace

variable {X S : Scheme.{u}}

private noncomputable def sectionOfClopen (f : X ⟶ S)
    (U : {U : Clopens X // IsIso (Scheme.Opens.ι U.toOpens ≫ f)}) : SplitEpi f :=
  have := U.property
  ⟨inv (Scheme.Opens.ι U.val.toOpens ≫ f) ≫ Scheme.Opens.ι U.val.toOpens, by simp⟩

private theorem sectionOfClopen_section_ (f : X ⟶ S)
    (U : {U : Clopens X // IsIso (Scheme.Opens.ι U.toOpens ≫ f)}) :
    letI := U.property
    (sectionOfClopen f U).section_ =
      inv (Scheme.Opens.ι U.val.toOpens ≫ f) ≫ Scheme.Opens.ι U.val.toOpens :=
  (rfl)

/-- Sections of a separated unramified morphism correspond to the open and closed
subschemes of its source that map isomorphically to its target. -/
noncomputable def splitEpiEquivClopensWithIsoToBase (f : X ⟶ S) [Unramified f] [IsSeparated f] :
    SplitEpi f ≃ {U : Clopens X // IsIso (Scheme.Opens.ι U.toOpens ≫ f)} where
  toFun s := by
    have := s.section_.isOpenImmersion_of_comp_eq_id s.id
    have := s.section_.isClosedImmersion_of_comp_eq_id s.id
    refine ⟨s.section_.clopensRange, ?_⟩
    rw [clopensRange_toOpens, s.section_.isIso_opensRange_ι_comp_iff, s.id]
    infer_instance
  invFun := sectionOfClopen f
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
    rw [sectionOfClopen_section_]
    exact @h _ (clopensRange_toOpens _) (by
      rw [clopensRange_toOpens]
      infer_instance)
  right_inv U := by
    have := U.property
    apply Subtype.ext
    apply Clopens.ext
    rw [coe_clopensRange, sectionOfClopen_section_]
    let i := Scheme.Opens.ι U.val.toOpens
    have hcomp : ⇑(inv (i ≫ f) ≫ i) = i ∘ inv (i ≫ f) :=
      funext (Scheme.Hom.comp_apply _ _)
    rw [hcomp, (inv (i ≫ f)).surjective.range_comp i, Scheme.Opens.range_ι]
    exact Clopens.coe_toOpens _

/-- The underlying set of the clopen subscheme attached to a section is its image. -/
@[simp]
theorem coe_splitEpiEquivClopensWithIsoToBase_apply (f : X ⟶ S) [Unramified f] [IsSeparated f]
    (s : SplitEpi f) : ((f.splitEpiEquivClopensWithIsoToBase s).val : Set X) =
      Set.range s.section_ := by
  have := s.section_.isOpenImmersion_of_comp_eq_id s.id
  have := s.section_.isClosedImmersion_of_comp_eq_id s.id
  exact coe_clopensRange _

/-- A point belongs to the clopen subscheme attached to a section exactly when it is in its
image. -/
@[simp]
theorem mem_splitEpiEquivClopensWithIsoToBase_apply (f : X ⟶ S) [Unramified f] [IsSeparated f]
    (s : SplitEpi f) {x : X} :
    x ∈ (f.splitEpiEquivClopensWithIsoToBase s).val ↔ x ∈ Set.range s.section_ := by
  rw [← SetLike.mem_coe, coe_splitEpiEquivClopensWithIsoToBase_apply]

/-- Recover the section by inverting the structure map on the clopen subscheme. -/
theorem splitEpiEquivClopensWithIsoToBase_symm_apply_section_ (f : X ⟶ S)
    [Unramified f] [IsSeparated f]
    (U : {U : Clopens X // IsIso (Scheme.Opens.ι U.toOpens ≫ f)}) :
    letI := U.property
    (f.splitEpiEquivClopensWithIsoToBase.symm U).section_ =
      inv (Scheme.Opens.ι U.val.toOpens ≫ f) ≫ Scheme.Opens.ι U.val.toOpens :=
  sectionOfClopen_section_ f U

/-- The section recovered from a clopen subscheme has that subscheme as its image. -/
@[simp]
theorem range_splitEpiEquivClopensWithIsoToBase_symm_apply_section_ (f : X ⟶ S)
    [Unramified f] [IsSeparated f]
    (U : {U : Clopens X // IsIso (Scheme.Opens.ι U.toOpens ≫ f)}) :
    Set.range (f.splitEpiEquivClopensWithIsoToBase.symm U).section_ = U.val := by
  rw [← coe_splitEpiEquivClopensWithIsoToBase_apply, Equiv.apply_symm_apply]

/-- A section equals the one recovered from a clopen subscheme exactly when its image is that
subscheme. -/
theorem eq_splitEpiEquivClopensWithIsoToBase_symm_iff (f : X ⟶ S) [Unramified f] [IsSeparated f]
    (s : SplitEpi f) (U : {U : Clopens X // IsIso (Scheme.Opens.ι U.toOpens ≫ f)}) :
    s = f.splitEpiEquivClopensWithIsoToBase.symm U ↔ Set.range s.section_ = U.val := by
  rw [Equiv.eq_symm_apply, Subtype.ext_iff, ← SetLike.coe_injective.eq_iff,
    coe_splitEpiEquivClopensWithIsoToBase_apply]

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

open CategoryTheory.Limits

variable {ι : Type*} [Small.{u} ι]

/-- A family of sections of an unramified morphism exhibits its source as a disjoint
union of copies of the base exactly when each point lies on a unique section. -/
theorem isIso_sigmaDesc_iff_existsUnique_section (f : X ⟶ S) [Unramified f]
    (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _) :
    IsIso (Sigma.desc s) ↔ ∀ x : X, ∃! i, s i (f x) = x := by
  have hf (i : ι) (t : S) : f (s i t) = t :=
    TauCeti.AlgebraicGeometry.section_apply (hs i) t
  have hi (i : ι) (t : S) : Sigma.desc s (Sigma.ι (fun _ ↦ S) i t) = s i t := by
    rw [← comp_apply, Sigma.ι_comp_desc]
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := (Sigma.desc s).surjective x
    obtain ⟨i, t, rfl⟩ : ∃ (i : ι) (t : S), Sigma.ι (fun _ : ι ↦ S) i t = y :=
      (sigmaOpenCover (fun _ : ι ↦ S)).exists_eq y
    rw [hi, hf]
    refine ⟨i, rfl, fun j hj ↦ ?_⟩
    change s j t = s i t at hj
    rw [← hi j, ← hi i, (Sigma.desc s).isOpenEmbedding.injective.eq_iff,
      sigmaι_eq_iff] at hj
    exact congrArg Sigma.fst hj
  · intro h
    have : ∀ i, IsOpenImmersion (s i) := fun i ↦ (s i).isOpenImmersion_of_comp_eq_id (hs i)
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨isOpenImmersion_sigmaDesc _ _ ?_, ⟨fun x ↦ ?_⟩⟩
    · intro i j hij
      apply Set.disjoint_left.mpr
      rintro x ⟨t, ht⟩ ⟨u, hu⟩
      exact hij ((h x).unique (by rw [← ht, hf]) (by rw [← hu, hf]))
    · obtain ⟨i, hx⟩ := (h x).exists
      exact ⟨Sigma.ι (fun _ ↦ S) i (f x), (hi i _).trans hx⟩

/-- Over a one-point base, a family of sections splits an unramified morphism exactly
when the corresponding points label the source bijectively. -/
theorem isIso_sigmaDesc_iff_bijective_of_subsingleton [Subsingleton S]
    (f : X ⟶ S) [Unramified f] (s : ι → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _) (t : S) :
    IsIso (Sigma.desc s) ↔ Function.Bijective (fun i ↦ s i t) := by
  rw [f.isIso_sigmaDesc_iff_existsUnique_section s hs, Function.bijective_iff_existsUnique]
  exact forall_congr' fun x ↦ by rw [Subsingleton.elim (f x) t]

end AlgebraicGeometry.Scheme.Hom
