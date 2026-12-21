/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.Ring.Shrink
import Mathlib.CategoryTheory.Adjunction.Limits
import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars

/-!
# Colimits in the category of commutative algebras

When the base ring `R` is `v`-small, the equivalence with commutative algebras over `Shrink.{v} R`
gives all `v`-small colimits in `CommAlgCat.{v} R` (`CommAlgCat.hasColimits_of_small`). For any
colimit cocone in `CommAlgCat.{v} R`, without any smallness or filteredness assumption on the
diagram or base ring, the legs generate the colimit algebra
(`CommAlgCat.adjoin_range_ι_eq_top_of_isColimit`), so algebra homomorphisms out of the colimit
into a target in any universe are determined legwise (`CommAlgCat.algHom_ext_of_isColimit`).

## Main declarations

* `CommAlgCat.hasColimits_of_small`: `CommAlgCat.{v} R` has `v`-small colimits whenever
  `[Small.{v} R]`.
* `CommAlgCat.adjoin_range_ι_eq_top_of_isColimit`: the legs of a colimit cocone generate its apex.
* `CommAlgCat.algHom_ext_of_isColimit`: algebra maps out of a colimit cocone apex into any
  universe agree when they agree on every leg.
-/

public section

open CategoryTheory Limits

universe t u v w w'

namespace CommAlgCat

/-- Commutative `R`-algebras in `Type v` have all `v`-small colimits whenever `R` is `v`-small. -/
noncomputable instance hasColimits_of_small {R : Type u} [CommRing R] [Small.{v} R] :
    HasColimits (CommAlgCat.{v} R) :=
  Adjunction.has_colimits_of_equivalence
    (restrictScalarsEquivalenceOfRingEquiv.{v} (Shrink.ringEquiv.{v} R)).functor

/-- The legs of any colimit cocone in `CommAlgCat` generate the colimit algebra. -/
theorem adjoin_range_ι_eq_top_of_isColimit {R : Type u} [CommRing R]
    {J : Type w} [Category.{w'} J] {F : J ⥤ CommAlgCat.{v} R} {c : Cocone F}
    (hc : IsColimit c) :
    Algebra.adjoin R (A := c.pt)
      (Set.range fun p : Σ j, F.obj j => (c.ι.app p.1).hom p.2) = ⊤ := by
  set S := Algebra.adjoin R (A := c.pt)
    (Set.range fun p : Σ j, F.obj j => (c.ι.app p.1).hom p.2)
  -- The legs factor through `S`, giving a cocone with apex `S` whose descent is a section of the
  -- inclusion `S ⟶ c.pt`.
  let subCocone : Cocone F :=
    { pt := CommAlgCat.of R S
      ι :=
        { app j := CommAlgCat.ofHom
            (((c.ι.app j).hom : F.obj j →ₐ[R] c.pt).codRestrict S
              fun element ↦ Algebra.subset_adjoin ⟨⟨j, element⟩, rfl⟩)
          naturality {j k} f := by
            ext element
            apply Subtype.ext
            have hleg := congrArg (fun m ↦ m.hom element) (c.w f)
            simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
              CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, AlgHom.comp_apply,
              AlgHom.coe_codRestrict] using hleg } }
  have hsection : CommAlgCat.ofHom (S.val.comp (hc.desc subCocone).hom) = 𝟙 c.pt := by
    refine hc.hom_ext fun j ↦ ?_
    ext element
    have hfac := congrArg (fun m ↦ m.hom element) (hc.fac subCocone j)
    simpa only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, CommAlgCat.hom_id, AlgHom.comp_apply,
      AlgHom.id_apply, AlgHom.coe_codRestrict, Subalgebra.coe_val, subCocone] using
      congrArg Subtype.val hfac
  refine top_unique fun element _ ↦ ?_
  have h : (((hc.desc subCocone).hom element : S) : c.pt) = element := by
    have := congrArg CommAlgCat.Hom.hom hsection
    simp only [CommAlgCat.hom_ofHom, CommAlgCat.hom_id] at this
    exact DFunLike.congr_fun this element
  rw [← h]
  exact ((hc.desc subCocone).hom element).property

/-- Algebra maps out of the apex of any colimit cocone in `CommAlgCat` into a target in any
universe agree when they agree on each leg. -/
theorem algHom_ext_of_isColimit {R : Type u} [CommRing R]
    {J : Type w} [Category.{w'} J] {F : J ⥤ CommAlgCat.{v} R} {c : Cocone F}
    (hc : IsColimit c) {Target : Type t} [Semiring Target] [Algebra R Target]
    {first second : c.pt →ₐ[R] Target}
    (hequal : ∀ j, first.comp (c.ι.app j).hom = second.comp (c.ι.app j).hom) :
    first = second :=
  AlgHom.ext_of_adjoin_eq_top (adjoin_range_ι_eq_top_of_isColimit hc) <| by
    rintro _ ⟨⟨j, value⟩, rfl⟩
    exact DFunLike.congr_fun (hequal j) value

end CommAlgCat
