/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Basic
import Mathlib.AlgebraicGeometry.Limits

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

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A closed family has degree zero exactly when its defining ideal sheaf is the unit ideal. -/
theorem isFiniteLocallyFreeOfDegree_zero_iff {X S : Scheme.{u}} {I : X.IdealSheafData}
    {f : X ⟶ S} : I.IsFiniteLocallyFreeOfDegree f 0 ↔ I = ⊤ := by
  have hEmpty : I = ⊤ ↔ IsEmpty I.subscheme := by
    rw [← I.subschemeι.ker_eq_top_iff_isEmpty, I.ker_subschemeι]
  constructor
  · intro h
    have := h.isFinite
    have := h.flat
    refine hEmpty.mpr ⟨fun x ↦ ?_⟩
    exact ((I.subschemeι ≫ f).finrank_eq_zero_iff_notMem_range _).mp (h.finrank _) ⟨x, rfl⟩
  · intro h
    have := hEmpty.mp h
    refine isFiniteLocallyFreeOfDegree_iff.mpr ⟨inferInstance, inferInstance, funext fun s ↦ ?_⟩
    apply ((I.subschemeι ≫ f).finrank_eq_zero_iff_notMem_range s).mpr
    rintro ⟨x, _⟩
    exact isEmptyElim x

end AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.Hilbert

open _root_.AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The ideal of any degree-zero Hilbert family is the unit ideal. -/
@[simp]
theorem degreeZero_val {T : (Over S)ᵒᵖ} (I : (hilbertFunctor f 0).obj T) :
    I.val = ⊤ :=
  Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_zero_iff.mp
    ((mem_hilbertSubfunctor_obj_iff f 0).mp I.property)

/-- The empty family is the unique degree-zero Hilbert family over each test scheme. -/
noncomputable instance (T : (Over S)ᵒᵖ) : Unique ((hilbertFunctor f 0).obj T) where
  default := ⟨⊤, (mem_hilbertSubfunctor_obj_iff f 0).mpr
    (Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_zero_iff.mpr rfl)⟩
  uniq I := Subtype.ext (degreeZero_val f I)

/-- The identity of the base represents the degree-zero Hilbert functor. -/
noncomputable def degreeZeroRepresentableBy :
    (hilbertFunctor f 0).RepresentableBy (Over.mk (𝟙 S)) :=
  { homEquiv := Equiv.ofBijective (fun _ ↦ default)
      ⟨fun _ _ _ ↦ Over.mkIdTerminal.hom_ext _ _,
        fun I ↦ ⟨Over.mkIdTerminal.from _, Subsingleton.elim _ I⟩⟩
    homEquiv_comp _ _ := Subsingleton.elim _ _ }

/-- The degree-zero Hilbert functor is representable. -/
instance instIsRepresentableDegreeZero : (hilbertFunctor f 0).IsRepresentable :=
  degreeZeroRepresentableBy f |>.isRepresentable

end TauCeti.AlgebraicGeometry.Hilbert
