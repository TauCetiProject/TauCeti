/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.TorsionPair
public import TauCeti.CategoryTheory.Triangulated.Slicing.TStructure
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Basic

/-!
# The torsion pairs of a slicing in its hearts

Let `s` be a slicing of a triangulated category `C`, let `a` be a real number and let
`A = P((a, a + 1])` be the abelian heart of the t-structure `s.tStructure a`. Cutting the phases of
the objects of `A` at a real number `b` gives a torsion pair `(P((b, a + 1]), P((a, b]))` in `A`:
there is no nonzero morphism from an object with phases above `b` to one with phases at most `b`,
and the truncation triangle of an object of `A` at `b` has its three vertices in `A`, so it is a
short exact sequence of `A`, its torsion sequence. When `b ≤ a` the torsion pair is (all objects,
zero objects), and when `a + 1 ≤ b` it is (zero objects, all objects).

For `a ≤ b ≤ a + 1`, this is the torsion pair along which the heart `P((a, a + 1])` tilts to
`P((b, b + 1])`, the heart of `s.tStructure b`; the tilt itself is not constructed in this file.
On the side of the slicing, the objects of `P((b, b + 1])` are exactly the extensions of objects
of `P((b, a + 1])`, the torsion class, by objects of `P((a + 1, b + 1])`. The latter are the shifts
`F⟦1⟧` of the objects `F` of `P((a, b])`, the torsion-free class
(`TauCeti.Slicing.interval_shift_iff`). In the other direction, the torsion pair of
`P((b, b + 1])` cut at `a + 1` is `(P((a + 1, b + 1]), P((b, a + 1]))`: this is the first result
for `b` and `a + 1` in place of `a` and `b`.

## Main results

* `TauCeti.Slicing.torsionPair_heart_tStructure`: the torsion pair `(P((b, a + 1]), P((a, b]))` of
  the heart `P((a, a + 1])` of `s.tStructure a`, for every real `b`.
* `TauCeti.Slicing.interval_Ioc_eq_extensionProduct`: for `a ≤ b ≤ a + 1`, the objects of
  `P((b, b + 1])` are the extensions of objects of `P((b, a + 1])` by objects of
  `P((a + 1, b + 1])`.

## References

* Daniel Huybrechts, *Introduction to stability conditions*, in *Moduli Spaces*, LMS Lecture Note
  Series 411 (2014), Definition 1.10 and §1.4.
* Dieter Happel, Idun Reiten and Sverre O. Smalø, *Tilting in abelian categories and quasitilted
  algebras*, Mem. Amer. Math. Soc. 120 (1996), no. 575, Chapter I, §2.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Pretriangulated Triangulated ObjectProperty Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (s : Slicing C) (a b : ℝ)

/-- **The torsion pair of a phase in a heart.** In the abelian heart `P((a, a + 1])` of
`s.tStructure a`, the objects with phases in `(b, a + 1]` and those with phases in `(a, b]` form a
torsion pair, for every real `b`. The torsion sequence of an object is its truncation triangle at
the phase `b`. -/
theorem torsionPair_heart_tStructure :
    Abelian.TorsionPair ((s.interval (Ioc b (a + 1))).inverseImage (s.tStructure a).heart.ι)
      ((s.interval (Ioc a b)).inverseImage (s.tStructure a).heart.ι) := by
  let t := s.tStructure a
  let := t.hasHeartFullSubcategory
  refine Abelian.TorsionPair.of_le_rightOrthogonal (fun Y hY X f hX ↦ ?_) fun X ↦ ?_
  · -- Phases above `b` map to zero into phases at most `b`.
    refine t.heart.ι.map_injective ?_
    rw [Functor.map_zero]
    exact s.hom_eq_zero_of_interval (I := Ioc b (a + 1)) (J := Ioc a b)
      (fun x hx y hy ↦ hy.2.trans_lt hx.1) hX hY _
  · -- Cut the phases of `X` at `b`: the two parts again have phases in `(a, a + 1]`.
    have hX := s.interval_Ioc_obj X
    rw [s.interval_eq_extensionProduct _ (IsUpperSet.Ioi b)] at hX
    obtain ⟨A, B, i, p, δ, hT, hA, hB⟩ := hX
    have hA' : t.heart A := by
      rw [heart_tStructure]
      exact s.interval_mono inter_subset_left _ hA
    have hB' : t.heart B := by
      rw [heart_tStructure]
      exact s.interval_mono inter_subset_left _ hB
    have hAT : Ioc a (a + 1) ∩ Ioi b ⊆ Ioc b (a + 1) := fun x hx ↦ ⟨hx.2, hx.1.2⟩
    have hBF : Ioc a (a + 1) ∩ (Ioi b)ᶜ ⊆ Ioc a b := fun x hx ↦ ⟨hx.1.1, not_lt.1 hx.2⟩
    refine ⟨⟨A, hA'⟩, ⟨B, hB'⟩, ObjectProperty.homMk i, ObjectProperty.homMk p,
      t.heart.ι.map_injective (by simpa using comp_distTriang_mor_zero₁₂ _ hT), ?_,
      s.interval_mono hAT _ hA, s.interval_mono hBF _ hB⟩
    -- For the heart structure `hasHeartFullSubcategory`, `ιHeart` is `heart.ι` by definition.
    exact (t.shortExact_iff_exists_distTriang _).2 ⟨δ, hT⟩

/-- For `a ≤ b ≤ a + 1`, an object has phases in `(b, b + 1]` exactly when it is an extension of
an object with phases in `(b, a + 1]` by an object with phases in `(a + 1, b + 1]`: it sits in a
distinguished triangle `F' ⟶ E ⟶ T ⟶ F'⟦1⟧` with `F'` in `P((a + 1, b + 1])` and `T` in
`P((b, a + 1])`. The objects of `P((a + 1, b + 1])` are the shifts `F⟦1⟧` of the objects `F` of
`P((a, b])` (`TauCeti.Slicing.interval_shift_iff`). -/
theorem interval_Ioc_eq_extensionProduct (hab : a ≤ b) (hba : b ≤ a + 1) :
    s.interval (Ioc b (b + 1)) =
      extensionProduct (s.interval (Ioc (a + 1) (b + 1))) (s.interval (Ioc b (a + 1))) := by
  rw [s.interval_eq_extensionProduct _ (IsUpperSet.Ioi (a + 1)), compl_Ioi,
    Ioc_inter_Ioi, Ioc_inter_Iic, max_eq_right hba, min_eq_right (by linarith)]

end TauCeti.Slicing
