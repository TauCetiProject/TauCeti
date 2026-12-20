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

import TauCeti.Algebra.Category.ModuleCat.SiftedColimits

/-!
# Sifted colimits of commutative algebras are computed on underlying modules

A sifted colimit of commutative algebras, taken in the category of all algebras, is commutative:
two elements come from one common stage, and they commute there. Hence the forgetful functor from
commutative algebras to algebras creates sifted colimits. The forgetful functor from algebras to
modules creates them too, so the underlying module of a sifted colimit of commutative algebras is
the colimit of the underlying modules. In particular this holds for a nonempty category with binary
coproducts.

## Main results

* `CommAlgCat.forget₂AlgCatCreatesColimitsOfShape`: the forgetful functor from commutative algebras
  to algebras creates sifted colimits.
* `CommAlgCat.preservesColimitsOfShape_forget₂AlgCat_comp_forget₂ModuleCat`: for a sifted
  category `J`, the forgetful functor from commutative algebras to modules preserves colimits of
  shape `J`.

## References

* J. Adámek, J. Rosický and E. M. Vitale, *Algebraic Theories*, Cambridge Tracts in Mathematics
  184 (2011), Chapter 2.
-/

public section

open CategoryTheory Limits

universe v u

namespace CommAlgCat

variable {k : Type u} [CommRing k] {J : Type*} [Category* J] [IsSifted J]
  [HasColimitsOfShape J (ModuleCat.{v} k)]

section

variable {F : J ⥤ CommAlgCat.{v} k} {c : Cocone (F ⋙ forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k))}

/-- A sifted colimit of commutative algebras in the category of algebras is commutative. -/
private lemma mul_comm_of_isColimit (hc : IsColimit c) (a b : c.pt) : a * b = b * a := by
  obtain ⟨i, x, y, rfl, rfl⟩ := ModuleCat.exists_ι_apply_eq_pair_of_isSifted
    (isColimitOfPreserves (forget₂ (AlgCat.{v} k) (ModuleCat.{v} k)) hc) a b
  have hxy := mul_comm (G := F.obj i) x y
  exact (map_mul (M := F.obj i) (c.ι.app i).hom x y).symm.trans
    ((congrArg (c.ι.app i).hom hxy).trans (map_mul (M := F.obj i) (c.ι.app i).hom y x))

/-- (Implementation): the commutative ring structure on the colimit in the category of algebras. -/
private abbrev commRingOfIsSifted (hc : IsColimit c) : CommRing c.pt :=
  { (inferInstance : Ring c.pt) with mul_comm := mul_comm_of_isColimit hc }

/-- The cocone of algebras lifted to `CommAlgCat k`. -/
private def coconeOfIsSifted (hc : IsColimit c) : Cocone F where
  pt :=
    letI := commRingOfIsSifted hc
    CommAlgCat.of k c.pt
  ι.app i :=
    letI := commRingOfIsSifted hc
    CommAlgCat.ofHom (c.ι.app i).hom
  ι.naturality i j u := by
    ext x
    exact congr($(c.w u) x)

/-- The lifted cocone is colimiting. -/
private def isColimitCoconeOfIsSifted (hc : IsColimit c) : IsColimit (coconeOfIsSifted hc) where
  desc s :=
    letI := commRingOfIsSifted hc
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

private instance reflectsIsomorphisms_forget₂AlgCat :
    (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)).ReflectsIsomorphisms :=
  ⟨fun {X Y} f _ ↦
    -- The inverse in `AlgCat` is an algebra homomorphism between the same rings.
    let e : X ≃ₐ[k] Y :=
      Iso.toAlgEquiv (asIso ((forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)).map f))
    (CommAlgCat.isoMk e).isIso_hom⟩

/-- The forgetful functor from commutative algebras to algebras creates sifted colimits. -/
@[no_expose] noncomputable instance forget₂AlgCatCreatesColimitsOfShape :
    CreatesColimitsOfShape J (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)) where
  CreatesColimit := createsColimitOfReflectsIso fun _ hc ↦
    -- The lifted cocone is mapped back to the cocone of algebras itself.
    ⟨⟨coconeOfIsSifted hc, Iso.refl _⟩, isColimitCoconeOfIsSifted hc⟩

/-- **Sifted colimits of commutative algebras are computed on underlying modules.** For a sifted
category `J` such that modules have colimits of shape `J`, the forgetful functor from commutative
`k`-algebras to `k`-modules preserves colimits of shape `J`. -/
instance preservesColimitsOfShape_forget₂AlgCat_comp_forget₂ModuleCat :
    PreservesColimitsOfShape J
      (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k) ⋙ forget₂ (AlgCat.{v} k) (ModuleCat.{v} k)) :=
  inferInstance

end CommAlgCat
