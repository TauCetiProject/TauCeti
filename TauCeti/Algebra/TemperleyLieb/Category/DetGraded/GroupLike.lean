/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine
public import TauCeti.Algebra.TemperleyLieb.Category.DetGraded.OfLines

/-!
# Lines of a group-like element for the determinant-graded Temperley–Lieb category

Let `f : C ⟶ D` be a map from a Hopf algebra to a bialgebra, and `d` a group-like element of `C`
with `f d = 1`. Then corestriction along `f` sends the lines of the powers `d ^ a` to the unit
object (`TauCeti.TLDetCat.Lines.ofGroupLike`). In the main example `f` is the restriction of
functions from `GL₂` to `SL₂` and `d` is the determinant.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.TLDetCat

universe u v w

open FGComoduleCat

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w} [Semiring C] [HopfAlgebra R C]
  [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D) {d : GroupLike R C}

private theorem apply_zpow (h : f.mapGroupLike d = 1) (a : ℤ) :
    f.toCoalgHom (d ^ a : GroupLike R C) = (1 : GroupLike R D) := by
  -- The group-like elements of `D` are only a monoid, but the kernel is a subgroup.
  have ha : f.mapGroupLike (d ^ a) = 1 :=
    MonoidHom.mem_ker.mp (zpow_mem (MonoidHom.mem_ker.mpr h) a)
  exact (f.val_mapGroupLike _).symm.trans (congrArg GroupLike.val ha)

/-- The identification of the restricted line with the unit object is the identity on elements. -/
private theorem corestrictLineIso_trans_lineOneIso_hom_apply {c : GroupLike R C}
    (h : f.toCoalgHom c = (1 : GroupLike R D)) (r : R) :
    (f.toCoalgHom.corestrictLineIso h ≪≫ GroupLike.lineOneIso).hom r = r :=
  (GroupLike.lineOneIso_hom_apply (C := D) _).trans <|
    CoalgHom.corestrictLineIso_hom_apply _ h _

/-- The lines of the powers of a group-like element `d` with `f d = 1`, which corestriction along
`f` sends to the unit object. The definition is exposed so that its object in degree `a` is the line
of `d ^ a` by definition. -/
@[expose]
noncomputable def Lines.ofGroupLike (h : f.mapGroupLike d = 1) :
    Lines (corestrict.{u, v, w, u} f.toCoalgHom) where
  obj a := (d ^ a).line
  iso a := f.toCoalgHom.corestrictLineIso (h := 1) (by exact apply_zpow f h a) ≪≫
    GroupLike.lineOneIso
  one := GroupLike.lineOneIso.symm ≪≫ GroupLike.lineCongr (zpow_zero d).symm
  mul a b := (d ^ a).lineTensorIso (d ^ b) ≪≫ GroupLike.lineCongr (zpow_add d a b).symm
  -- All the morphisms below are identities or the multiplication on the underlying modules.
  ε_comp_map_one := hom_ext_toLinearMap <| LinearMap.ext fun r => by
    exact (corestrictLineIso_trans_lineOneIso_hom_apply f (apply_zpow f h 0) _).trans <|
      (GroupLike.lineCongr_hom_apply (zpow_zero d).symm _).trans <|
        (GroupLike.lineOneIso_inv_apply (C := C) _).trans (corestrict_ε_apply f r)
  μ_comp_map_mul a b := hom_ext_toLinearMap <| TensorProduct.ext' fun r s => by
    refine (congrArg (fun t => (f.toCoalgHom.corestrictLineIso (apply_zpow f h (a + b)) ≪≫
      GroupLike.lineOneIso).hom
      ((GroupLike.lineCongr (zpow_add d a b).symm).hom
        (((d ^ a).lineTensorIso (d ^ b)).hom t)))
        (corestrict_μ_apply f (d ^ a).line (d ^ b).line r s)).trans ?_
    refine ((corestrictLineIso_trans_lineOneIso_hom_apply f (apply_zpow f h (a + b)) _).trans <|
      (GroupLike.lineCongr_hom_apply (zpow_add d a b).symm _).trans <|
        GroupLike.lineTensorIso_hom_tmul (d ^ a) (d ^ b) r s).trans ?_
    refine ((congrArg (λ_ (𝟙_ (FGComoduleCat R D))).hom (tensorHom_tmul _ _ r s)).trans <|
      (leftUnitor_hom_apply _ _).trans ?_).symm
    exact congrArg₂ (· * ·)
      (corestrictLineIso_trans_lineOneIso_hom_apply f (apply_zpow f h a) r)
      (corestrictLineIso_trans_lineOneIso_hom_apply f (apply_zpow f h b) s)

@[simp]
theorem Lines.ofGroupLike_obj (h : f.mapGroupLike d = 1) (a : ℤ) :
    (Lines.ofGroupLike f h).obj a = (d ^ a).line := (rfl)

@[simp]
theorem Lines.ofGroupLike_one (h : f.mapGroupLike d = 1) :
    (Lines.ofGroupLike f h).one =
      GroupLike.lineOneIso.symm ≪≫ GroupLike.lineCongr (zpow_zero d).symm := (rfl)

@[simp]
theorem Lines.ofGroupLike_mul (h : f.mapGroupLike d = 1) (a b : ℤ) :
    (Lines.ofGroupLike f h).mul a b =
      (d ^ a).lineTensorIso (d ^ b) ≪≫ GroupLike.lineCongr (zpow_add d a b).symm := (rfl)

-- The element lemmas below are not `@[simp]`: as for `corestrict_ε_apply` and the lemmas beside it
-- in `Corestrict/StrongMonoidal.lean`, `simp` rewrites the carrier type of the corestriction first.

/-- The identification of the restricted lines with the unit object is the identity on elements. -/
theorem Lines.ofGroupLike_iso_hom_apply (h : f.mapGroupLike d = 1) (a : ℤ) (r : R) :
    ((Lines.ofGroupLike f h).iso a).hom r = r :=
  corestrictLineIso_trans_lineOneIso_hom_apply f (apply_zpow f h a) r

/-- The identification of the unit object with the restricted lines is the identity on elements. -/
theorem Lines.ofGroupLike_iso_inv_apply (h : f.mapGroupLike d = 1) (a : ℤ) (r : R) :
    ((Lines.ofGroupLike f h).iso a).inv r = r :=
  -- The identification is a composite of isomorphisms that are the identity of `R`.
  (CoalgHom.corestrictLineIso_inv_apply _ (apply_zpow f h a) _).trans <|
    GroupLike.lineOneIso_inv_apply (C := D) r

end TauCeti.TLDetCat
