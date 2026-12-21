/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Cokernels of homomorphisms of commutative groups

An exact pair of homomorphisms gives a cofork on the first map and the trivial homomorphism.
If the second homomorphism is surjective, this cofork is colimiting: every map trivial on the
image descends uniquely through the second homomorphism.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.CommGrpCat

variable {A B C : _root_.CommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}

/-- The composite of two homomorphisms is trivial when the image of the first is contained in the
kernel of the second. -/
theorem comp_eq_one_of_range_le_ker (h : f.hom.range ≤ g.hom.ker) : f ≫ g = 1 := by
  apply _root_.CommGrpCat.hom_ext
  rw [_root_.CommGrpCat.hom_comp, (MonoidHom.range_le_ker_iff f.hom g.hom).mp h]
  ext x
  exact (_root_.CommGrpCat.one_apply A C x).symm

/-- If the image of the first homomorphism lies in the kernel of the second, the second
homomorphism satisfies the cofork equation for the first and the trivial homomorphism. -/
theorem comp_eq_one_comp_of_range_le_ker (h : f.hom.range ≤ g.hom.ker) :
    f ≫ g = 1 ≫ g :=
  (comp_eq_one_of_range_le_ker h).trans (one_comp g).symm

/-- In commutative groups, a surjective homomorphism with kernel equal to the image of
`f` is the coequalizer of `f` and the trivial homomorphism. -/
noncomputable def isColimitCoforkOfRangeEqKer (f : A ⟶ B) (g : B ⟶ C)
    (h : f.hom.range = g.hom.ker) (hs : Function.Surjective g) :
    IsColimit (Cofork.ofπ g (f := f) (g := 1) (comp_eq_one_comp_of_range_le_ker h.le)) := by
  letI : Epi g := (_root_.CommGrpCat.epi_iff_surjective g).mpr hs
  refine Cofork.IsColimit.mk' _ fun s ↦ ?_
  have hk : g.hom.ker ≤ s.π.hom.ker := by
    rw [← h, MonoidHom.range_le_ker_iff]
    rw [← _root_.CommGrpCat.hom_comp, s.condition, one_comp]
    ext x
    exact _root_.CommGrpCat.one_apply A _ x
  let desc := _root_.CommGrpCat.ofHom (g.hom.liftOfSurjective hs ⟨s.π.hom, hk⟩)
  have hdesc : g ≫ desc = s.π := by
    apply _root_.CommGrpCat.hom_ext
    rw [_root_.CommGrpCat.hom_comp, _root_.CommGrpCat.hom_ofHom]
    exact g.hom.liftOfRightInverse_comp _ _ ⟨s.π.hom, hk⟩
  exact ⟨desc, hdesc, fun hm ↦ (cancel_epi g).mp (hm.trans hdesc.symm)⟩

end TauCeti.CommGrpCat
