/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Tilt
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Action

/-!
# Tilting a pre-stability condition

Let `σ` be a pre-stability condition on a triangulated category, with heart `A = P((0, 1])`, and let
`0 ≤ b ≤ 1`. The objects of `A` with phases in `(b, 1]` and those with phases in `(0, b]` form a
torsion pair of `A` (`TauCeti.Slicing.torsionPair_heart_tStructure`). The Happel–Reiten–Smalø tilt
of the t-structure of `σ` along this torsion pair is the t-structure of the rotated pre-stability
condition `b +ᵥ σ`, for the action of `ℂ`: the slicing of `b +ᵥ σ` is `φ ↦ P(φ + b)`, so its heart
is `P((b, b + 1])`.

## Main results

* `TauCeti.PreStabilityCondition.shift_neg_one_tilt_slicing_tStructure_zero`: the tilt of the
  t-structure of `σ` at the phase `b` is the t-structure of `b +ᵥ σ`.

## References

* Dieter Happel, Idun Reiten and Sverre O. Smalø, *Tilting in abelian categories and quasitilted
  algebras*, Mem. Amer. Math. Soc. 120 (1996), no. 575, Chapter I, §2.
* Daniel Huybrechts, *Introduction to stability conditions*, in *Moduli Spaces*, LMS Lecture Note
  Series 411 (2014), §1.4.
-/

public section

namespace TauCeti.PreStabilityCondition

open CategoryTheory Limits Pretriangulated Triangulated

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [EssentiallySmall.{w} C] {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- **Tilting a pre-stability condition.** Let `0 ≤ b ≤ 1`. The Happel–Reiten–Smalø tilt of the
t-structure of `σ`, whose heart is `P((0, 1])`, along the torsion pair `(P((b, 1]), P((0, b]))` of
its heart is the t-structure of the rotated pre-stability condition `b +ᵥ σ`, whose heart is
`P((b, b + 1])`. -/
theorem shift_neg_one_tilt_slicing_tStructure_zero (σ : PreStabilityCondition v) {b : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    ((σ.slicing.tStructure 0).tilt (σ.slicing.torsionPair_heart_tStructure 0 b)).shift (-1) =
      ((b : ℂ) +ᵥ σ).slicing.tStructure 0 := by
  refine (σ.slicing.shift_neg_one_tilt_tStructure hb₀ (by rwa [zero_add])).trans ?_
  rw [slicing_vadd, Slicing.tStructure_shift, Complex.ofReal_re, zero_add]

end TauCeti.PreStabilityCondition
