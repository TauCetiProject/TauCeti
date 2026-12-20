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

import TauCeti.Algebra.Category.AlgCat.Colimits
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

The algebras are treated in `TauCeti.Algebra.Category.AlgCat.SiftedColimits`, after the model of the
file `Mathlib.Algebra.Category.AlgCat.FilteredColimits` by Christian Merten. The step to commutative
algebras uses that the forgetful functor to algebras is fully faithful.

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

/-- A colimit of commutative algebras in the category of algebras is commutative, if each two
objects of the index category have maps to a common object. -/
private lemma mul_comm_of_isColimit (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True)
    (hc : IsColimit c) (a b : c.pt) : a * b = b * a := by
  have gen (S : Subalgebra k c.pt) (hS : ∀ (i : J) (x : F.obj i), (c.ι.app i).hom x ∈ S)
      (b : c.pt) : b ∈ S := by
    have h : ⨆ i, (AlgCat.Hom.hom (B := c.pt) (c.ι.app i)).range ≤ S := iSup_le fun i ↦ by
      rintro _ ⟨x, rfl⟩
      exact hS i x
    exact h (hc.iSup_algHom_range_eq_top.ge Algebra.mem_top)
  -- The image of one stage commutes with the image of each other stage, so with everything.
  have h (i : J) (x : F.obj i) (b : c.pt) : b ∈ Subalgebra.centralizer k {(c.ι.app i).hom x} := by
    refine gen _ (fun j y ↦ ?_) b
    obtain ⟨t, u, v, -⟩ := hJ i j
    have hx : (c.ι.app t).hom (F.map u x) = (c.ι.app i).hom x := congr($(c.w u) x)
    have hy : (c.ι.app t).hom (F.map v y) = (c.ι.app j).hom y := congr($(c.w v) y)
    refine (Subalgebra.mem_centralizer_iff k).mpr fun g hg ↦ ?_
    rw [Set.mem_singleton_iff.mp hg, ← hx, ← hy]
    -- The ring of the stage `t` is the one of the commutative algebra `F t`.
    exact ((map_mul (c.ι.app t).hom _ _).symm.trans (congrArg _
      (mul_comm (G := F.obj t) _ _))).trans (map_mul (c.ι.app t).hom _ _)
  have ha := gen (Subalgebra.centralizer k {b}) (fun i x ↦ by
    simpa [Subalgebra.mem_centralizer_iff, eq_comm] using h i x b) a
  simpa [Subalgebra.mem_centralizer_iff, eq_comm] using ha

/-- (Implementation): the commutative ring structure on the colimit in the category of algebras. -/
private abbrev colimitCommRing (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True)
    (hc : IsColimit c) : CommRing c.pt :=
  { (inferInstance : Ring c.pt) with mul_comm := mul_comm_of_isColimit hJ hc }

end

/-- Suppose that each two objects of `J` have maps to a common object. Then the forgetful functor
from commutative `k`-algebras to `k`-algebras creates colimits of shape `J`. This covers
coequalizers. -/
@[implicit_reducible]
noncomputable def forget₂AlgCatCreatesColimitsOfShapeOfCoconeObjs
    (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True) :
    CreatesColimitsOfShape J (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)) where
  CreatesColimit :=
    { lifts := fun c hc ↦
        -- The functor is fully faithful, and the vertex is a commutative algebra.
        letI := colimitCommRing hJ hc
        (createsColimitOfFullyFaithfulOfIso' hc (CommAlgCat.of k c.pt) (Iso.refl _)).lifts c hc }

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
