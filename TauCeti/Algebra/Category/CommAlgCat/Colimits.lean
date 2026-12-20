/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Creates
public import TauCeti.Algebra.Category.CommAlgCat.Basic

import TauCeti.Algebra.Category.AlgCat.Colimits

/-!
# Colimits of commutative algebras in algebras

Let `J` be a category such that each two objects have maps to a common object. A colimit of shape
`J` of commutative algebras, taken in the category of all algebras, is commutative: it is generated
by the images of the stages, and two elements of these images commute, because they come from one
common stage. So the forgetful functor from commutative algebras to algebras creates colimits of
shape `J`. This applies to sifted categories and to the category of two parallel arrows.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.CommAlgCat

variable {k : Type u} [CommRing k] {J : Type*} [Category* J]

section

variable {F : J ⥤ CommAlgCat.{v} k} {c : Cocone (F ⋙ forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k))}

/-- A colimit of commutative algebras in the category of algebras is commutative, if each two
objects of the index category have maps to a common object. -/
private lemma mul_comm_of_isColimit (hJ : ∀ i j : J, ∃ (t : J) (_ : i ⟶ t) (_ : j ⟶ t), True)
    (hc : IsColimit c) (a b : c.pt) : a * b = b * a := by
  let S (i : J) : Subalgebra k c.pt := (AlgCat.Hom.hom (B := c.pt) (c.ι.app i)).range
  have htop : Algebra.adjoin k (⋃ i, (S i : Set c.pt)) = ⊤ := by
    simpa only [Algebra.adjoin_iUnion, Algebra.adjoin_eq] using hc.iSup_algHom_range_eq_top
  -- Elements of two images commute, because they come from one common stage.
  have : IsMulCommutative (Algebra.adjoin k (⋃ i, (S i : Set c.pt))) := by
    refine Algebra.isMulCommutative_adjoin k fun a ha b hb _ ↦ ?_
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.1 hb
    obtain ⟨t, u, v, -⟩ := hJ i j
    have hx : (c.ι.app t).hom (F.map u x) = (c.ι.app i).hom x := c.w_apply u x
    have hy : (c.ι.app t).hom (F.map v y) = (c.ι.app j).hom y := c.w_apply v y
    have h : Commute (M := F.obj t) (F.map u x) (F.map v y) := Commute.all _ _
    exact hx ▸ hy ▸ h.map (c.ι.app t).hom
  exact setLike_mul_comm (htop ▸ Algebra.mem_top) (htop ▸ Algebra.mem_top)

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

end TauCeti.CommAlgCat
