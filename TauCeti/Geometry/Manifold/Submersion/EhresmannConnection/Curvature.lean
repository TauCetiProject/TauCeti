/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.VectorField
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Curvature of an Ehresmann connection

The curvature of a horizontal splitting is the defect of its horizontal lift in preserving
Lie brackets: `K(X, Y) = [hX, hY] - h[X, Y]`. It is a vertical vector field, alternating and
linear over functions on the base. Thus it measures precisely the vertical obstruction to
bracket closure of lifted fields. No completeness or symplectic structure is involved.

This file proves verticality, the vertical-projection formula, tensoriality, and the
characterization of zero curvature on a pair of fields by horizontality of their bracket.
The regularity assumptions for the latter results are pointwise; regularity of horizontal
lifts comes from `IsEhresmannConnection.contMDiffAt_horizontalLiftField`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.3 (horizontal splittings and their curvature).
-/

public section

noncomputable section

open Filter VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti.IsEhresmannConnection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {n : ℕ∞ω} {π : P → B} {D : Π x : P, Submodule 𝕜 (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n π D)

/-- The curvature of a horizontal splitting, with sign convention
`K(X, Y) = [hX, hY] - h[X, Y]`. For differentiable fields and a sufficiently regular projection
and splitting, its values lie in the vertical tangent space. -/
def curvature (X Y : Π b : B, TangentSpace J b) (x : P) : TangentSpace I x :=
  mlieBracket I (hD.horizontalLiftField X) (hD.horizontalLiftField Y) x -
    hD.horizontalLiftField (mlieBracket J X Y) x

/-- Curvature evaluated at a point is the difference of the lifted brackets. -/
theorem curvature_apply (X Y : Π b : B, TangentSpace J b) (x : P) :
    hD.curvature X Y x =
      mlieBracket I (hD.horizontalLiftField X) (hD.horizontalLiftField Y) x -
        hD.horizontalLiftField (mlieBracket J X Y) x :=
  (rfl)

/-- Curvature is alternating. -/
@[simp]
theorem curvature_self (X : Π b : B, TangentSpace J b) : hD.curvature X X = 0 := by
  ext x
  simp [curvature]

/-- Curvature vanishes when its first field is zero. -/
@[simp]
theorem curvature_zero_left (X : Π b : B, TangentSpace J b) : hD.curvature 0 X = 0 := by
  ext x
  simp [curvature]

/-- Curvature vanishes when its second field is zero. -/
@[simp]
theorem curvature_zero_right (X : Π b : B, TangentSpace J b) : hD.curvature X 0 = 0 := by
  ext x
  simp [curvature]

/-- Curvature is skew-symmetric. -/
theorem curvature_swap (X Y : Π b : B, TangentSpace J b) :
    hD.curvature X Y = -hD.curvature Y X := by
  ext x
  simp only [curvature_apply, mlieBracket_swap (V := hD.horizontalLiftField X),
    mlieBracket_swap (V := X), horizontalLiftField_neg, Pi.neg_apply]
  abel

section Tensoriality

variable [CompleteSpace 𝕜] [CompleteSpace E] [CompleteSpace F]
  [IsManifold I 2 P] [IsManifold J 2 B]
  {x : P} {X Y Z : Π b : B, TangentSpace J b}
  (hπ : ContMDiffAt I J 2 π x) (hn : 1 ≤ n)

include hπ hn

/-- Curvature is additive in its first argument. -/
theorem curvature_add_left (hX : CMDiffAt 1 (T% X) (π x))
    (hZ : CMDiffAt 1 (T% Z) (π x)) :
    hD.curvature (X + Z) Y x = hD.curvature X Y x + hD.curvature Z Y x := by
  have : IsManifold J 1 B := .of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hhX := (hD.of_le hn).contMDiffAt_horizontalLiftField hπ (by norm_num) hX
  have hhZ := (hD.of_le hn).contMDiffAt_horizontalLiftField hπ (by norm_num) hZ
  rw [hD.horizontalLiftField_of_le hn X] at hhX
  rw [hD.horizontalLiftField_of_le hn Z] at hhZ
  simp only [curvature_apply, horizontalLiftField_add,
    mlieBracket_add_left (hhX.mdifferentiableAt one_ne_zero) (hhZ.mdifferentiableAt one_ne_zero),
    mlieBracket_add_left (hX.mdifferentiableAt one_ne_zero)
      (hZ.mdifferentiableAt one_ne_zero), horizontalLiftField_apply,
    map_add, Submodule.coe_add]
  abel

/-- Curvature is additive in its second argument. -/
theorem curvature_add_right (hY : CMDiffAt 1 (T% Y) (π x))
    (hZ : CMDiffAt 1 (T% Z) (π x)) :
    hD.curvature X (Y + Z) x = hD.curvature X Y x + hD.curvature X Z x := by
  rw [congrFun (hD.curvature_swap X (Y + Z)) x, Pi.neg_apply,
    hD.curvature_add_left hπ hn hY hZ]
  rw [hD.curvature_swap Y X, hD.curvature_swap Z X]
  simp only [Pi.neg_apply, neg_neg, neg_add]

/-- Multiplying the first field by a function on the base multiplies the curvature by its
pullback. The derivative terms in the two Lie brackets cancel. -/
theorem curvature_smul_left {g : B → 𝕜} (hg : MDifferentiableAt J 𝓘(𝕜) g (π x))
    (hX : CMDiffAt 1 (T% X) (π x)) :
    hD.curvature (g • X) Y x = g (π x) • hD.curvature X Y x := by
  have : IsManifold J 1 B := .of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hhX := (hD.of_le hn).contMDiffAt_horizontalLiftField hπ (by norm_num) hX
  rw [hD.horizontalLiftField_of_le hn X] at hhX
  rw [curvature_apply, horizontalLiftField_smul,
    mlieBracket_smul_left (hg.comp x (hD.mdifferentiable x))
      (hhX.mdifferentiableAt one_ne_zero),
    hD.horizontalLiftField_apply (mlieBracket J (g • X) Y) x,
    mlieBracket_smul_left hg (hX.mdifferentiableAt one_ne_zero),
    mvfderiv_comp_apply x hg (hD.mdifferentiable x), hD.mfderiv_horizontalLiftField]
  simp only [curvature_apply, horizontalLiftField_apply, Function.comp_apply, map_add, map_smul,
    Submodule.coe_add, Submodule.coe_smul, smul_sub]
  abel

/-- Multiplying the second field by a function on the base multiplies the curvature by its
pullback. -/
theorem curvature_smul_right {g : B → 𝕜} (hg : MDifferentiableAt J 𝓘(𝕜) g (π x))
    (hY : CMDiffAt 1 (T% Y) (π x)) :
    hD.curvature X (g • Y) x = g (π x) • hD.curvature X Y x := by
  rw [congrFun (hD.curvature_swap X (g • Y)) x, Pi.neg_apply,
    hD.curvature_smul_left hπ hn hg hY]
  rw [hD.curvature_swap Y X]
  simp

end Tensoriality

section Verticality

variable [CompleteSpace 𝕜] [CompleteSpace E] [CompleteSpace F]
  [IsManifold I (minSmoothness 𝕜 2) P] [IsManifold J (minSmoothness 𝕜 2) B]
  {x : P} {X Y : Π b : B, TangentSpace J b}
  (hπ : ContMDiffAt I J (minSmoothness 𝕜 2) π x) (hn : 1 ≤ n)
  (hX : CMDiffAt 1 (T% X) (π x)) (hY : CMDiffAt 1 (T% Y) (π x))

include hπ hn hX hY

/-- Curvature projects to zero in the tangent space of the base. -/
@[simp]
theorem mfderiv_curvature : mfderiv I J π x (hD.curvature X Y x) = 0 := by
  have : IsManifold J 1 B := .of_le
    ((by norm_num : (1 : ℕ∞ω) ≤ 2).trans (le_minSmoothness (𝕜 := 𝕜)))
  have hhX := (hD.of_le hn).contMDiffAt_horizontalLiftField
    (hπ.of_le le_minSmoothness) (by norm_num) hX
  have hhY := (hD.of_le hn).contMDiffAt_horizontalLiftField
    (hπ.of_le le_minSmoothness) (by norm_num) hY
  rw [hD.horizontalLiftField_of_le hn X] at hhX
  rw [hD.horizontalLiftField_of_le hn Y] at hhY
  rw [curvature_apply, map_sub,
    mfderiv_mlieBracket_of_eventually_related hπ le_rfl
      (hhX.mdifferentiableAt one_ne_zero) (hhY.mdifferentiableAt one_ne_zero)
      (hX.mdifferentiableAt one_ne_zero)
      (hY.mdifferentiableAt one_ne_zero)
      (Eventually.of_forall (hD.mfderiv_horizontalLiftField X))
      (Eventually.of_forall (hD.mfderiv_horizontalLiftField Y)),
    hD.mfderiv_horizontalLiftField, sub_self]

/-- The curvature of an Ehresmann connection is vertical. -/
theorem curvature_mem_ker : hD.curvature X Y x ∈ (mfderiv I J π x).ker :=
  LinearMap.mem_ker.2 (hD.mfderiv_curvature hπ hn hX hY)

/-- Curvature is the vertical projection of the bracket of horizontal lifts. -/
theorem curvature_eq_projection_ker :
    hD.curvature X Y x =
      (mfderiv I J π x).ker.projection (D x) (hD.isCompl_ker x).symm
        (mlieBracket I (hD.horizontalLiftField X) (hD.horizontalLiftField Y) x) := by
  have hproj := hD.mfderiv_curvature hπ hn hX hY
  rw [curvature_apply, map_sub, hD.mfderiv_horizontalLiftField, sub_eq_zero] at hproj
  rw [hD.projection_ker_apply, hproj, curvature_apply, horizontalLiftField_apply]

/-- The curvature on two fields vanishes exactly when the bracket of their horizontal lifts is
horizontal. This is the bracket obstruction measured by curvature. -/
theorem curvature_eq_zero_iff_mlieBracket_mem :
    hD.curvature X Y x = 0 ↔
      mlieBracket I (hD.horizontalLiftField X) (hD.horizontalLiftField Y) x ∈ D x := by
  rw [hD.curvature_eq_projection_ker hπ hn hX hY]
  exact Submodule.projection_apply_eq_zero_iff (hD.isCompl_ker x).symm

end Verticality

end TauCeti.IsEhresmannConnection
