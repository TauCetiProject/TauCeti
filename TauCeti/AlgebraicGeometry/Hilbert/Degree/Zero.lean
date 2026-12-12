/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Basic
import TauCeti.CategoryTheory.Yoneda

/-!
# Degree-zero Hilbert families

A finite locally free closed family of degree zero is empty. The degree-zero Hilbert
functor is therefore represented by the base scheme, with the empty universal family.

## References

* [The Stacks Project, Hilbert scheme of points](https://stacks.math.columbia.edu/tag/0B9A).
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry.Hilbert

open _root_.AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The ideal of any degree-zero Hilbert family is the unit ideal. -/
@[simp]
theorem hilbertFunctor_zero_obj_val_eq_top {T : (Over S)ᵒᵖ} (I : (hilbertFunctor f 0).obj T) :
    I.val = ⊤ :=
  Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_zero_iff.mp
    ((mem_hilbertSubfunctor_obj_iff f 0).mp I.property)

/-- The empty family is the unique degree-zero Hilbert family over each test scheme. -/
noncomputable instance (T : (Over S)ᵒᵖ) : Unique ((hilbertFunctor f 0).obj T) where
  default := ⟨⊤, (mem_hilbertSubfunctor_obj_iff f 0).mpr
    (Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_zero_iff.mpr rfl)⟩
  uniq I := Subtype.ext (hilbertFunctor_zero_obj_val_eq_top f I)

/-- The identity of the base represents the degree-zero Hilbert functor. -/
noncomputable def degreeZeroRepresentableBy :
    (hilbertFunctor f 0).RepresentableBy (Over.mk (𝟙 S)) :=
  Functor.RepresentableBy.ofIsTerminal (hilbertFunctor f 0) Over.mkIdTerminal

/-- The structure map of any representative of the degree-zero Hilbert functor is an
isomorphism. -/
theorem isIso_hom_of_representableBy_zero {g : X ⟶ S}
    {H : Over S} (e : (hilbertFunctor g 0).RepresentableBy H) : IsIso H.hom := by
  let i := (e.uniqueUpToIso (degreeZeroRepresentableBy g)).hom
  have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget S).map i))
  have hcomp : i.left ≫ 𝟙 S = H.hom := by simpa only [Over.mk_hom] using Over.w i
  have hi : i.left = H.hom := (Category.comp_id i.left).symm.trans hcomp
  rw [← hi]
  infer_instance

/-- The degree-zero Hilbert functor is representable. -/
instance instIsRepresentableDegreeZero : (hilbertFunctor f 0).IsRepresentable :=
  degreeZeroRepresentableBy f |>.isRepresentable

end TauCeti.AlgebraicGeometry.Hilbert
