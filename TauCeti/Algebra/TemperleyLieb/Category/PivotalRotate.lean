/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal
public import TauCeti.Algebra.TemperleyLieb.Category.Symmetry
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
import all TauCeti.Combinatorics.PlanarMatching.Pivotal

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
* `TauCeti.TLCat.pivotalRotate_eq_rotateHom_iterate`, `TauCeti.TLCat.pivotalRotate_one`: the
  pivotal rotation past `k` strands is the `k`-fold iterate of `TauCeti.TLCat.rotateHom`, and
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

namespace TLDiagCat

/-- Bending the bottom points of `h` up on the right, rather than on the left, rotates the
resulting diagram by `X.as` steps. -/
private theorem coevaluation_comp_whiskerRight_eq {X Y : TLDiagCat} (h : X ⟶ Y) :
    η_ X X ≫ h ▷ X =
      (Hom.mk ((TLDiagram.rotate 0 (X.as + Y.as) ^ X.as) (η_ X X ≫ X ◁ h).diagram) :
        𝟙_ TLDiagCat ⟶ X ⊗ Y) ≫ eqToHom (TLDiagCat.ext (Nat.add_comm X.as Y.as)) := by
  apply hom_ext
  rw [diagram_comp _ (eqToHom _), diagram_eqToHom]
  refine Eq.trans ?_ (TLDiagram.comp_cast_id _ _).symm
  rw [diagram_coevaluation_comp_whiskerRight, diagram_coevaluation_comp_whiskerLeft]
  ext : 1
  · simp [← PlanarMatching.cast_rotate_pow]
  · simp

end TLDiagCat

namespace TLCat

variable {R : Type u} [CommRing R] {δ : R}

/-- The pivotal rotation of a morphism bent up on the left is the morphism bent up on the
right. -/
theorem pivotalRotate_coevaluation_comp_whiskerLeft {X Y : TLCat R δ} (h : X ⟶ Y) :
    pivotalRotate (η_ X X ≫ X ◁ h) = η_ X X ≫ h ▷ X := by
  refine (pivotalRotate_comp_whiskerLeft (η_ X Xᘁ) h).trans ?_
  rw [pivotalRotate_coevaluation, pivotalExactPairing_coevaluation_eq]

/-- Bending up on the right rather than on the left is an iterated rotation. -/
private theorem coevaluation_comp_whiskerRight_eq {X Y : TLCat R δ} (h : X ⟶ Y) :
    η_ X X ≫ h ▷ X =
      (rotateHom 0 (X.as + Y.as))^[X.as] (η_ X X ≫ X ◁ h) ≫
        eqToHom (TLCat.ext (Nat.add_comm X.as Y.as) : X ⊗ Y = Y ⊗ X) := by
  -- The iterated rotation, as a linear map.
  let L : (𝟙_ (TLCat R δ) ⟶ X ⊗ Y) →ₗ[R] (𝟙_ (TLCat R δ) ⟶ X ⊗ Y) :=
    (rotateHom 0 (X.as + Y.as)).toLinearMap ^ X.as
  have hL (g : 𝟙_ (TLCat R δ) ⟶ X ⊗ Y) : L g = (rotateHom 0 (X.as + Y.as))^[X.as] g :=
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
    let H : TLDiagCat.of X.as ⟶ TLDiagCat.of Y.as := TLDiagCat.Hom.mk ⟨x, 0⟩
    have hH := congrArg (linearize R δ).map (TLDiagCat.coevaluation_comp_whiskerRight_eq H)
    have hr := rotateHom_iterate_linearize_map (R := R) (δ := δ) 0 (X.as + Y.as) X.as
      (η_ (TLDiagCat.of X.as) (TLDiagCat.of X.as) ≫ TLDiagCat.of X.as ◁ H)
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
  obtain ⟨h, rfl⟩ : ∃ h : (of k : TLCat R δ) ⟶ of n, f = η_ (of k) (of k) ≫ of k ◁ h := by
    let h := (ρ_ (of k : TLCat R δ)).inv ≫ (tensorLeftHomEquiv _ (of k) (of k) _).symm f
    refine ⟨h, ?_⟩
    calc f = tensorLeftHomEquiv _ (of k) (of k) _ ((tensorLeftHomEquiv _ (of k) (of k) _).symm f) :=
          (Equiv.apply_symm_apply _ _).symm
      _ = η_ (of k) (of k) ≫ of k ◁ h := by
          simp only [h, tensorLeftHomEquiv, Equiv.coe_fn_mk]; monoidal
  rw [pivotalRotate_coevaluation_comp_whiskerLeft]
  exact coevaluation_comp_whiskerRight_eq h

/-- The pivotal rotation past a single strand is one rotation of the boundary points. -/
theorem pivotalRotate_one (n : ℕ) (f : 𝟙_ (TLCat R δ) ⟶ of 1 ⊗ of n) :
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
