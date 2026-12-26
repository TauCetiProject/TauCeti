/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RightInvariantVectorField
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Commutation of left- and right-invariant vector fields

This file proves that left- and right-invariant vector fields on a Lie group commute. Over any
nontrivially normed field, multiplication `G × G → G` relates the horizontal lift of the
right-invariant field of `X` and the vertical lift of the left-invariant field of `Y` to these two
fields, and the lifts commute. So the derivatives of a function along a right-invariant and a
left-invariant field, which are its left and right differentiation, commute too.

## Main results

* `TauCeti.Lie.mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField`: the bracket of a
  right-invariant and a left-invariant vector field vanishes everywhere.
* `TauCeti.Lie.mlieBracket_mulInvariantVectorField_mulRightInvariantVectorField`: the same vanishing
  result with the bracket arguments reversed.
* `TauCeti.frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm`: left and right
  differentiation of vector-valued functions commute, `L_X (R_Y f) = R_Y (L_X f)`.
-/

public section

noncomputable section

namespace TauCeti

open _root_.Manifold VectorField
open scoped ContDiff _root_.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness 𝕜 3) G]

namespace Lie

/-- Right- and left-invariant vector fields commute everywhere. -/
@[simp]
theorem mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField
    (X Y : GroupLieAlgebra I G) :
    mlieBracket I (mulRightInvariantVectorField X) (mulInvariantVectorField Y) = 0 := by
  have : LieGroup I 1 G := LieGroup.of_le (I := I) (G := G) (m := 1) (n := minSmoothness 𝕜 3)
    ((show (1 : ℕ∞ω) ≤ 3 by norm_num).trans le_minSmoothness)
  have : IsManifold I (minSmoothness 𝕜 2) G :=
    .of_le (n := minSmoothness 𝕜 3) (minSmoothness_monotone (by norm_num))
  have hmul : ContMDiff (I.prod I) I (minSmoothness 𝕜 3) fun p : G × G ↦ p.1 * p.2 :=
    contMDiff_mul I _
  have hd (p : G × G) : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) p :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  funext g
  -- Multiplication relates the lifts `(X^R, 0)` and `(0, Y^L)`, which commute, to `X^R` and `Y^L`.
  have h := mfderiv_mlieBracket_of_eventually_related (y := ((1 : G), g))
    (V := Manifold.prodVectorField (mulRightInvariantVectorField X) 0)
    (W := Manifold.prodVectorField 0 (mulInvariantVectorField Y))
    (V' := mulRightInvariantVectorField X) (W' := mulInvariantVectorField Y)
    hmul.contMDiffAt (minSmoothness_monotone (by norm_num))
    (Manifold.mdifferentiableAt_prodVectorField
      (GroupLieAlgebra.mdifferentiableAt_mulRightInvariantVectorField X)
      ((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace I)).mdifferentiableAt one_ne_zero))
    (Manifold.mdifferentiableAt_prodVectorField
      ((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace I)).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_mulInvariantVectorField Y))
    (GroupLieAlgebra.mdifferentiableAt_mulRightInvariantVectorField X)
    (mdifferentiableAt_mulInvariantVectorField Y)
    (.of_forall fun p ↦ by
      refine (mfderiv_prod_eq_add_apply (hd p)).trans ?_
      simp [mfderiv_mul_right_mulRightInvariantVectorField])
    (.of_forall fun p ↦ by
      refine (mfderiv_prod_eq_add_apply (hd p)).trans ?_
      simp [mfderiv_mul_left_mulInvariantVectorField])
  rw [Manifold.mlieBracket_prodVectorField_horizontal_vertical
    (GroupLieAlgebra.mdifferentiableAt_mulRightInvariantVectorField X)
    (mdifferentiableAt_mulInvariantVectorField Y), map_zero, one_mul] at h
  exact h.symm

/-- Left- and right-invariant vector fields commute everywhere, with the bracket arguments in the
opposite order. -/
@[simp]
theorem mlieBracket_mulInvariantVectorField_mulRightInvariantVectorField
    (X Y : GroupLieAlgebra I G) :
    mlieBracket I (mulInvariantVectorField X) (mulRightInvariantVectorField Y) = 0 := by
  rw [mlieBracket_swap, mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField, neg_zero]

end Lie

/-- **Left and right differentiation commute**: `L_X (R_Y f) = R_Y (L_X f)` for a function `f` with
values in a normed space, where `L_X` is the derivative along the right-invariant vector field of
`X`, and `R_Y` the derivative along the left-invariant vector field of `Y`. -/
theorem frameDeriv_mulRightInvariantVectorField_mulInvariantVectorField_comm
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (X Y : GroupLieAlgebra I G) {f : G → F}
    (hf : ContMDiff I 𝓘(𝕜, F) (minSmoothness 𝕜 2) f) :
    frameDeriv I mulRightInvariantVectorField X (frameDeriv I mulInvariantVectorField Y f) =
      frameDeriv I mulInvariantVectorField Y (frameDeriv I mulRightInvariantVectorField X f) := by
  funext g
  have h := mvfderiv_mlieBracket (hf.contMDiffAt (x := g)) le_rfl
    (GroupLieAlgebra.mdifferentiableAt_mulRightInvariantVectorField X)
    (mdifferentiableAt_mulInvariantVectorField Y)
  rw [Lie.mlieBracket_mulRightInvariantVectorField_mulInvariantVectorField, Pi.zero_apply,
    map_zero] at h
  rw [frameDeriv_apply _ X, frameDeriv_apply _ Y,
    funext (frameDeriv_apply mulInvariantVectorField Y f),
    funext (frameDeriv_apply mulRightInvariantVectorField X f)]
  exact sub_eq_zero.1 h.symm

end TauCeti
