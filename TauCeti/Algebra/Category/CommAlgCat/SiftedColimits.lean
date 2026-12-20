/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.Creates
public import TauCeti.Algebra.Category.AlgCat.SiftedColimits
public import TauCeti.Algebra.Category.CommAlgCat.Basic

import TauCeti.CategoryTheory.Limits.Sifted

/-!
# Sifted colimits of commutative algebras are computed on underlying modules

Let `J` be a category such that each two objects have maps to a common object. A colimit of shape
`J` of commutative algebras, taken in the category of all algebras, is commutative: it is generated
by the images of the stages, and two elements of these images commute, because they come from one
common stage. So the forgetful functor from commutative algebras to algebras creates colimits of
shape `J`. This applies to sifted categories and to the category of two parallel arrows.

If `J` is sifted and modules have colimits of shape `J`, for example if `J` is small, then the
forgetful functor from algebras to modules preserves these colimits too. So the underlying module
of a sifted colimit of commutative algebras is the colimit of the underlying modules. A nonempty
category with binary coproducts is sifted.

## Main results

* `CommAlgCat.forget₂AlgCatCreatesColimitsOfShapeOfCoconeObjs`: if each two objects of `J` have
  maps to a common object, then the forgetful functor from commutative algebras to algebras creates
  colimits of shape `J`. The instance `CommAlgCat.forget₂AlgCatCreatesColimitsOfShape` is the case
  of a category that is sifted or empty.
* `CommAlgCat.preservesColimitsOfShape_forget₂AlgCat_comp_forget₂ModuleCat`: for a sifted category
  `J` such that modules have colimits of shape `J`, the forgetful functor from commutative algebras
  to modules preserves colimits of shape `J`.

## References

* J. Adámek, J. Rosický and E. M. Vitale, *Algebraic Theories*, Cambridge Tracts in Mathematics
  184 (2011), Chapter 2.
-/

public section

open CategoryTheory Limits

universe v u

namespace CommAlgCat

variable {k : Type u} [CommRing k] {J : Type*} [Category* J]

section

variable {F : J ⥤ CommAlgCat.{v} k} {c : Cocone (F ⋙ forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k))}

/-- A subalgebra that contains the images of all stages is the whole colimit. -/
private lemma mem_of_isColimit (hc : IsColimit c) (S : Subalgebra k c.pt)
    (hS : ∀ (i : J) (x : F.obj i), (c.ι.app i).hom x ∈ S) (a : c.pt) : a ∈ S := by
  let s : Cocone (F ⋙ forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)) :=
    { pt := AlgCat.of k S
      ι := { app i := AlgCat.ofHom ((c.ι.app i).hom.codRestrict S (hS i))
             naturality i j u := by
              ext x
              exact Subtype.ext congr($(c.w u) x) } }
  have e : hc.desc s ≫ AlgCat.ofHom S.val = 𝟙 c.pt := hc.hom_ext fun i ↦ by
    rw [hc.fac_assoc, Category.comp_id]
    apply AlgCat.hom_ext
    simp only [s, AlgCat.hom_comp, AlgCat.hom_ofHom, AlgHom.val_comp_codRestrict]
  have ha : ((hc.desc s).hom a : c.pt) = a := congr($e a)
  exact ha ▸ ((hc.desc s).hom a).property

/-- A colimit of commutative algebras in the category of algebras is commutative, if each two
objects of the index category have maps to a common object. -/
private lemma mul_comm_of_isColimit (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True)
    (hc : IsColimit c) (a b : c.pt) : a * b = b * a := by
  -- The image of one stage commutes with the image of each other stage, so with everything.
  have h (i : J) (x : F.obj i) (b : c.pt) : b ∈ Subalgebra.centralizer k {(c.ι.app i).hom x} := by
    refine mem_of_isColimit hc _ (fun j y ↦ ?_) b
    obtain ⟨t, u, v, -⟩ := hJ i j
    have hx : (c.ι.app t).hom (F.map u x) = (c.ι.app i).hom x := congr($(c.w u) x)
    have hy : (c.ι.app t).hom (F.map v y) = (c.ι.app j).hom y := congr($(c.w v) y)
    refine (Subalgebra.mem_centralizer_iff k).mpr fun g hg ↦ ?_
    rw [Set.mem_singleton_iff.mp hg, ← hx, ← hy]
    -- The ring of the stage `t` is the one of the commutative algebra `F t`.
    exact ((map_mul (c.ι.app t).hom _ _).symm.trans (congrArg _
      (mul_comm (G := F.obj t) _ _))).trans (map_mul (c.ι.app t).hom _ _)
  have ha := mem_of_isColimit hc (Subalgebra.centralizer k {b}) (fun i x ↦ by
    simpa [Subalgebra.mem_centralizer_iff, eq_comm] using h i x b) a
  simpa [Subalgebra.mem_centralizer_iff, eq_comm] using ha

/-- (Implementation): the commutative ring structure on the colimit in the category of algebras. -/
private abbrev colimitCommRing (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True)
    (hc : IsColimit c) : CommRing c.pt :=
  { (inferInstance : Ring c.pt) with mul_comm := mul_comm_of_isColimit hJ hc }

/-- The cocone of algebras lifted to `CommAlgCat k`. -/
private def liftedCocone (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True)
    (hc : IsColimit c) : Cocone F where
  pt :=
    letI := colimitCommRing hJ hc
    CommAlgCat.of k c.pt
  ι.app i :=
    letI := colimitCommRing hJ hc
    CommAlgCat.ofHom (c.ι.app i).hom
  ι.naturality i j u := by
    ext x
    exact congr($(c.w u) x)

/-- The lifted cocone is colimiting. -/
private def isColimitLiftedCocone (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True)
    (hc : IsColimit c) : IsColimit (liftedCocone hJ hc) where
  desc s :=
    letI := colimitCommRing hJ hc
    CommAlgCat.ofHom (hc.desc (Functor.mapCocone _ s)).hom
  fac s i := by
    ext x
    exact congr($(hc.fac (Functor.mapCocone _ s) i) x)
  uniq s m hm := by
    ext a
    have h := hc.uniq (Functor.mapCocone _ s) ((forget₂ _ _).map m) fun i ↦ by
      ext x
      exact congr($(hm i) x)
    exact congr($h a)

end

/-- Suppose that each two objects of `J` have maps to a common object. Then the forgetful functor
from commutative `k`-algebras to `k`-algebras creates colimits of shape `J`. This covers
coequalizers. -/
@[implicit_reducible]
noncomputable def forget₂AlgCatCreatesColimitsOfShapeOfCoconeObjs
    (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True) :
    CreatesColimitsOfShape J (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)) where
  CreatesColimit := createsColimitOfReflectsIso fun _ hc ↦
    -- The lifted cocone is mapped back to the cocone of algebras itself.
    ⟨⟨liftedCocone hJ hc, Iso.refl _⟩, isColimitLiftedCocone hJ hc⟩

/-- For a category `J` that is sifted or empty, the forgetful functor from commutative `k`-algebras
to `k`-algebras creates colimits of shape `J`. -/
noncomputable instance forget₂AlgCatCreatesColimitsOfShape [IsSiftedOrEmpty J] :
    CreatesColimitsOfShape J (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)) :=
  forget₂AlgCatCreatesColimitsOfShapeOfCoconeObjs IsSiftedOrEmpty.cocone_objs

/-- **Sifted colimits of commutative algebras are computed on underlying modules.** For a sifted
category `J` such that modules have colimits of shape `J`, the forgetful functor from commutative
`k`-algebras to `k`-modules preserves colimits of shape `J`. -/
theorem preservesColimitsOfShape_forget₂AlgCat_comp_forget₂ModuleCat [IsSifted J]
    [HasColimitsOfShape J (ModuleCat.{v} k)] :
    PreservesColimitsOfShape J
      (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k) ⋙ forget₂ (AlgCat.{v} k) (ModuleCat.{v} k)) :=
  inferInstance

end CommAlgCat
