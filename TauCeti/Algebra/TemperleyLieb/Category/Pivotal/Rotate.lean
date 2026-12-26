/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Symmetry
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
public import TauCeti.Combinatorics.PlanarMatching.Pivotal
import TauCeti.CategoryTheory.Monoidal.Rigid.Sewing

/-!
# The pivotal rotation of the linear Temperley–Lieb category rotates planar matchings

In a pivotal category, `TauCeti.pivotalRotate` turns a morphism `𝟙_ C ⟶ X ⊗ Y` into a morphism
`𝟙_ C ⟶ Y ⊗ X`, by bending the strand `X` around the bottom of the diagram from the left end of
the top boundary to its right end. For the linear Temperley–Lieb category `TauCeti.TLCat R δ` this
file identifies it with the rotation `TauCeti.TLCat.rotateHom` of the boundary points, and fixes
the direction.

A diagram `0 → k + n` has all its points on the top. The counterclockwise numbering counts them
from right to left, so the `k` leftmost strands are the points `n, …, n + k - 1`. Bending them
around to the right end gives them the numbers `0, …, k - 1` and shifts the other points from `i`
to `i + k`. So the pivotal rotation past `k` strands adds `k` to every position modulo `k + n`: it
is the `k`-th power of the rotation `a ↦ a + 1`, not of its inverse. For `k = 1` it is
`TauCeti.TLCat.rotateHom` itself, up to the transport along `1 + n = n + 1`.

## Main results

* `TauCeti.TLCat.pivotalRotate_diagBasis`: the pivotal rotation past `k` strands sends the basis
  morphism of a matching to that of the matching rotated `k` times.
* `TauCeti.TLCat.pivotalRotate_eq_rotateHom_iterate`, `TauCeti.TLCat.pivotalRotate_eq_rotateHom`:
  the pivotal rotation past `k` strands is the `k`-fold iterate of `TauCeti.TLCat.rotateHom`, and
  past one strand it is `TauCeti.TLCat.rotateHom`.

On positions, `TauCeti.PlanarMatching.rotate_pow_apply_val_apply` says that the arc `{a, b}` moves
to `{a + k, b + k}` modulo the number `k + n` of points.

## Implementation notes

By Frobenius reciprocity every `f : 𝟙_ ⟶ X ⊗ Y` is `η_ X X ≫ X ◁ h` for some `h : X ⟶ Y`, and its
pivotal rotation is then `η_ X X ≫ h ▷ X`. On diagrams the first composite drags the bottom points
of `h` up past the bottom-left corner, which rotates the labels back by `X.as` steps, and the
second drags them up past the bottom-right corner, which relabels no point.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §5.1
  for the strict pivotal structure, with the half-turn of Definition 2.1.6 as dual.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R}

/-- The pivotal rotation of a morphism bent up on the left is the morphism bent up on the
right. -/
theorem pivotalRotate_coevaluation_comp_whiskerLeft {X Y : TLCat R δ} (h : X ⟶ Y) :
    pivotalRotate (η_ X X ≫ X ◁ h) = η_ X X ≫ h ▷ X := by
  -- Both steps use that `Xᘁ` is `X` by definition (`TauCeti.TLCat.rightDual_eq`): `h` is taken as a
  -- morphism out of `Xᘁ`, and `η_ X X` is matched with `η_ X Xᘁ`.
  refine (pivotalRotate_comp_whiskerLeft (η_ X Xᘁ) h).trans ?_
  rw [pivotalRotate_coevaluation, pivotalExactPairing_coevaluation_eq]

/-- The pivotal rotation of a morphism bent up on the right is the morphism bent up on the
left. -/
theorem pivotalRotate_coevaluation_comp_whiskerRight {X Y : TLCat R δ} (h : X ⟶ Y) :
    pivotalRotate (η_ X X ≫ h ▷ X) = η_ X X ≫ X ◁ h := by
  -- As above, `Xᘁ` is `X` by definition: `η_ X X` is matched with `η_ X Xᘁ`, and the final `rfl`
  -- identifies whiskering by `Xᘁ` with whiskering by `X`.
  refine (pivotalRotate_comp_whiskerRight (η_ X Xᘁ) h).trans ?_
  rw [pivotalRotate_coevaluation, pivotalExactPairing_coevaluation_eq]
  rfl

/-- Bending up on the right rather than on the left is an iterated rotation. -/
private theorem coevaluation_comp_whiskerRight_eq {X Y : TLCat R δ} (h : X ⟶ Y) :
    η_ X X ≫ h ▷ X =
      (rotateHom 0 (X.as + Y.as))^[X.as] (η_ X X ≫ X ◁ h) ≫
        eqToHom (TLCat.ext (Nat.add_comm X.as Y.as) : X ⊗ Y = Y ⊗ X) := by
  -- With the objects written `of a` and `of b`, the basis case matches the diagram lemma.
  obtain ⟨a⟩ := X
  obtain ⟨b⟩ := Y
  -- The iterated rotation, as a linear map.
  let L : (𝟙_ (TLCat R δ) ⟶ of a ⊗ of b) →ₗ[R] (𝟙_ (TLCat R δ) ⟶ of a ⊗ of b) :=
    (rotateHom 0 (a + b)).toLinearMap ^ a
  have hL (g : 𝟙_ (TLCat R δ) ⟶ of a ⊗ of b) : L g = (rotateHom 0 (a + b))^[a] g :=
    pow_apply_eq_iterate _ _ _
  refine Eq.trans ?_ (congrArg (· ≫ _) (hL _))
  induction h using hom_induction with
  | zero => simp only [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero,
      Limits.comp_zero, Limits.zero_comp, map_zero]
  | add f g hf hg => simp only [MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, Preadditive.add_comp, map_add,
      hf, hg]
  | smul r f hf => simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp, map_smul, hf]
  | basis x =>
    let H : TLDiagCat.of a ⟶ TLDiagCat.of b := TLDiagCat.Hom.mk ⟨x, 0⟩
    have hH := congrArg (linearize R δ).map (TLDiagCat.coevaluation_comp_whiskerRight_eq H)
    have hr := rotateHom_iterate_linearize_map (R := R) (δ := δ) 0 (a + b) a
      (η_ (TLDiagCat.of a) (TLDiagCat.of a) ≫ TLDiagCat.of a ◁ H)
    simp only [Functor.map_comp, linearize_map_whiskerLeft, linearize_map_whiskerRight,
      linearize_map_coevaluation, eqToHom_map] at hH hr
    rw [diagBasis_eq_linearize_map]
    exact hH.trans (congrArg (· ≫ _) (hr.symm.trans (hL _).symm))

/-- **The pivotal rotation is the rotation of the boundary points.** Bending the `k` leftmost
strands of `f : 𝟙_ ⟶ of k ⊗ of n` around to the right end is `k` steps of the rotation
`TauCeti.TLCat.rotateHom`, which adds `1` to the counterclockwise number of every boundary point,
followed by the transport along `k + n = n + k`. -/
theorem pivotalRotate_eq_rotateHom_iterate (k n : ℕ) (f : 𝟙_ (TLCat R δ) ⟶ of k ⊗ of n) :
    pivotalRotate f = (rotateHom 0 (k + n))^[k] f ≫
      eqToHom (TLCat.ext (Nat.add_comm k n) : (of k ⊗ of n : TLCat R δ) = of n ⊗ of k) := by
  -- By Frobenius reciprocity `f` is a morphism `of k ⟶ of n` bent up on the left.
  obtain ⟨h, rfl⟩ := ExactPairing.exists_eq_coevaluation_comp_whiskerLeft (X := of k) f
  rw [pivotalRotate_coevaluation_comp_whiskerLeft]
  exact coevaluation_comp_whiskerRight_eq h

/-- The pivotal rotation past a single strand is one rotation of the boundary points. -/
theorem pivotalRotate_eq_rotateHom (n : ℕ) (f : 𝟙_ (TLCat R δ) ⟶ of 1 ⊗ of n) :
    pivotalRotate f = rotateHom 0 (1 + n) f ≫
      eqToHom (TLCat.ext (Nat.add_comm 1 n) : (of 1 ⊗ of n : TLCat R δ) = of n ⊗ of 1) :=
  pivotalRotate_eq_rotateHom_iterate 1 n f

/-- **The pivotal rotation on the diagram basis**: past `k` strands, it sends the basis morphism of
a matching `x` to that of `x` rotated `k` times, `{a, b} ↦ {a + k, b + k}` modulo `k + n`. -/
theorem pivotalRotate_diagBasis (k n : ℕ) (x : PlanarMatching (0 + (k + n))) :
    pivotalRotate (diagBasis (of 0 : TLCat R δ) (of k ⊗ of n) x) =
      diagBasis (of 0) (of n ⊗ of k)
        (PlanarMatching.cast (congrArg (0 + ·) (Nat.add_comm k n))
          ((PlanarMatching.rotate (0 + (k + n)) ^ k) x)) := by
  refine (pivotalRotate_eq_rotateHom_iterate k n _).trans ?_
  refine (congrArg (· ≫ _) (rotateHom_iterate_diagBasis 0 (k + n) k x)).trans ?_
  exact diagBasis_comp_eqToHom _ _

open Equiv in
/-- The direction of the pivotal rotation past one strand, on six points: it takes the matching with
arcs `{0, 1}`, `{2, 5}`, `{3, 4}` to the one with arcs `{1, 2}`, `{3, 0}`, `{4, 5}`. The inverse
rotation would give the arcs `{0, 5}`, `{1, 4}`, `{2, 3}`. -/
example (x : PlanarMatching 6) (hx : x.val.val = swap 0 1 * swap 2 5 * swap 3 4) :
    ∃ y : PlanarMatching 6, y.val.val = swap 1 2 * swap 0 3 * swap 4 5 ∧
      pivotalRotate (diagBasis (of 0 : TLCat R δ) (of 1 ⊗ of 5) (x.cast (by simp))) =
        diagBasis (of 0) (of 5 ⊗ of 1) (y.cast (by simp)) := by
  refine ⟨PlanarMatching.rotate 6 x, ?_, ?_⟩
  · rw [PlanarMatching.coe_rotate_apply, PerfectMatching.congr_val, hx]
    decide
  · refine (pivotalRotate_diagBasis 1 5 _).trans (congrArg _ ?_)
    rw [← PlanarMatching.cast_rotate_pow, PlanarMatching.cast_cast, pow_one]

end TLCat

end TauCeti
