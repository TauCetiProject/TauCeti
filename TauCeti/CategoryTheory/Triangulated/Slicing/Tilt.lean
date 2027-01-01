/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.TorsionPair
public import TauCeti.CategoryTheory.Triangulated.TStructure.Tilt.Basic

/-!
# Tilting the hearts of a slicing

Let `s` be a slicing of a triangulated category `C`, and let `a ≤ b ≤ a + 1` be real numbers.
Cutting the phases of the objects of the heart `P((a, a + 1])` of `s.tStructure a` at `b` gives the
torsion pair `(P((b, a + 1]), P((a, b]))` (`TauCeti.Slicing.torsionPair_heart_tStructure`). The
Happel–Reiten–Smalø tilt of `s.tStructure a` along this torsion pair, which is the shift
`((s.tStructure a).tilt _).shift (-1)` of the tilt in Juteau's convention, is the t-structure
`s.tStructure b`. So the tilted heart is `P((b, b + 1])`: rotating the phases of a slicing by less
than one is the same as tilting its heart.

## Main results

* `TauCeti.Slicing.tilt_tStructure`: the tilt of `s.tStructure a` along the torsion pair cut out by
  `b` is `(s.tStructure b).shift 1`.
* `TauCeti.Slicing.shift_neg_one_tilt_tStructure`: the Happel–Reiten–Smalø tilt of
  `s.tStructure a` along the torsion pair cut out by `b` is `s.tStructure b`.
* `TauCeti.Slicing.heart_shift_neg_one_tilt_tStructure`: the tilted heart is `P((b, b + 1])`.

## References

* Dieter Happel, Idun Reiten and Sverre O. Smalø, *Tilting in abelian categories and quasitilted
  algebras*, Mem. Amer. Math. Soc. 120 (1996), no. 575, Chapter I, §2.
* Daniel Huybrechts, *Introduction to stability conditions*, in *Moduli Spaces*, LMS Lecture Note
  Series 411 (2014), §1.4.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Pretriangulated Triangulated TStructure Set

variable {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (s : Slicing C) {a b : ℝ}

/-- Let `a ≤ b ≤ a + 1`. The tilt of the t-structure `s.tStructure a` along the torsion pair
`(P((b, a + 1]), P((a, b]))` of its heart is the shift by one of `s.tStructure b`. -/
theorem tilt_tStructure (hab : a ≤ b) (hba : b ≤ a + 1) :
    (s.tStructure a).tilt (s.torsionPair_heart_tStructure a b) = (s.tStructure b).shift 1 := by
  refine tilt_eq_shift_one _ ?_ ?_ (fun X hX ↦ ?_) fun X hX ↦ ?_
  · simpa using s.interval_mono (Ioi_subset_Ioi hab)
  · simpa using s.interval_mono (Iic_subset_Iic.2 hba)
  · -- An object of the heart `P((a, a + 1])` with phases above `b` has phases in `(b, a + 1]`.
    have hX' : s.interval (Ioc a (a + 1) ∩ Ioi b) X.obj := by
      rw [s.interval_inter]
      exact ⟨s.interval_Ioc_obj X, by simpa using hX⟩
    have hI : Ioc a (a + 1) ∩ Ioi b ⊆ Ioc b (a + 1) := fun x hx ↦ ⟨hx.2, hx.1.2⟩
    exact s.interval_mono hI _ hX'
  · -- An object of the heart `P((a, a + 1])` with phases at most `b` has phases in `(a, b]`.
    have hX' : s.interval (Ioc a (a + 1) ∩ Iic b) X.obj := by
      rw [s.interval_inter]
      exact ⟨s.interval_Ioc_obj X, by simpa using hX⟩
    have hI : Ioc a (a + 1) ∩ Iic b ⊆ Ioc a b := fun x hx ↦ ⟨hx.1.1, hx.2⟩
    exact s.interval_mono hI _ hX'

/-- **Tilting the heart of a slicing.** Let `a ≤ b ≤ a + 1`. The Happel–Reiten–Smalø tilt of the
t-structure `s.tStructure a` along the torsion pair `(P((b, a + 1]), P((a, b]))` of its heart is
the t-structure `s.tStructure b`. -/
theorem shift_neg_one_tilt_tStructure (hab : a ≤ b) (hba : b ≤ a + 1) :
    ((s.tStructure a).tilt (s.torsionPair_heart_tStructure a b)).shift (-1) = s.tStructure b := by
  rw [s.tilt_tStructure hab hba, TStructure.shift_shift, add_neg_cancel, TStructure.shift_zero]

/-- **The tilted heart of a slicing.** Let `a ≤ b ≤ a + 1`. The heart of the Happel–Reiten–Smalø
tilt of `s.tStructure a` along the torsion pair `(P((b, a + 1]), P((a, b]))` of its heart is
`P((b, b + 1])`. -/
theorem heart_shift_neg_one_tilt_tStructure (hab : a ≤ b) (hba : b ≤ a + 1) :
    (((s.tStructure a).tilt (s.torsionPair_heart_tStructure a b)).shift (-1)).heart =
      s.interval (Ioc b (b + 1)) := by
  rw [s.shift_neg_one_tilt_tStructure hab hba, heart_tStructure]

end TauCeti.Slicing
