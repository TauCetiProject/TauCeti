/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.VectorField
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Curvature of an Ehresmann connection

The curvature of a horizontal splitting is the defect of its horizontal lift in preserving
Lie brackets: `K(X, Y) = [hX, hY] - h[X, Y]`. It is a vertical vector field, alternating and
linear over functions on the base. Thus it measures precisely the vertical obstruction to
bracket closure of lifted fields. Neither completeness of vector fields nor flatness of the
connection is assumed. The tensoriality and verticality results assume complete scalar and total
model spaces; the base model space is finite-dimensional for any Ehresmann connection, so its
completeness follows.

This file proves verticality, the vertical-projection formula, tensoriality (linearity over
functions on the base, and dependence only on the values of the fields at the projected point),
and the characterization of zero curvature on a pair of fields by horizontality of their
bracket. The regularity assumptions for the latter results are pointwise: the fields are
differentiable at the projected point.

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
`K(X, Y) = [hX, hY] - h[X, Y]`. For fields differentiable at the projected point and a
sufficiently regular projection and splitting, its values lie in the vertical tangent space. -/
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

section LiftRegularity

include hD in
/-- The model space of the base is finite-dimensional, being isomorphic to a horizontal space. -/
private theorem finiteDimensional_model (x : P) : FiniteDimensional 𝕜 F :=
  have := hD.finiteDimensional x
  (hD.horizontalLift x).symm.finiteDimensional

include hD in
/-- The model space of the base is complete. -/
private theorem completeSpace_model [CompleteSpace 𝕜] (x : P) : CompleteSpace F :=
  have := hD.finiteDimensional_model x
  FiniteDimensional.completeSpace 𝕜 F

/-- The horizontal lift of a field differentiable at `π x` is differentiable at `x`. -/
private theorem mdifferentiableAt_horizontalLiftField [CompleteSpace 𝕜] [IsManifold J 2 B] {x : P}
    {X : Π b : B, TangentSpace J b} (hπ : ContMDiffAt I J 2 π x) (hn : 1 ≤ n)
    (hX : MDiffAt (T% X) (π x)) : MDiffAt (T% (hD.horizontalLiftField X)) x := by
  have := hD.finiteDimensional_model x
  have : IsManifold J 1 B := .of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have : IsManifold J (1 + 1) B := by rw [one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle 1 F (TangentSpace J : B → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  -- Expand `X` near `π x` in the local frame induced by a trivialization `e`.
  set e := trivializationAt F (TangentSpace J) (π x)
  have hx : π x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (π x)
  let b := Module.Basis.ofVectorSpace 𝕜 F
  have hs (i) : CMDiffAt 1 (T% (hD.horizontalLiftField (e.localFrame b i))) x := by
    have := (hD.of_le hn).contMDiffAt_horizontalLiftField hπ (by norm_num)
      (contMDiffAt_localFrame_of_mem 1 e b i hx)
    rwa [hD.horizontalLiftField_of_le hn] at this
  have hc (i) : MDiffAt (LinearMap.piApply (e.localFrameCoeff J b i) X) (π x) :=
    mdifferentiableAt_localFrameCoeff b hx hX i
  have hsum : MDiffAt (T% (fun y ↦ ∑ i, LinearMap.piApply (e.localFrameCoeff J b i) X (π y) •
      hD.horizontalLiftField (e.localFrame b i) y)) x :=
    MDifferentiableAt.sum_section fun i _ ↦
      ((hc i).comp x (hD.mdifferentiable x)).smul_section ((hs i).mdifferentiableAt one_ne_zero)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hπ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
  simp only [horizontalLiftField_apply]
  rw [e.eq_sum_localFrameCoeff_smul (I := J) (s := X) (b := b) hy]
  simp [map_sum, map_smul]

end LiftRegularity

section Tensoriality

variable [CompleteSpace 𝕜] [CompleteSpace E]
  [IsManifold I 2 P] [IsManifold J 2 B]
  {x : P} {X Y Z : Π b : B, TangentSpace J b}
  (hπ : ContMDiffAt I J 2 π x) (hn : 1 ≤ n)

include hπ hn

/-- Curvature is additive in its first argument. -/
theorem curvature_add_left (hX : MDiffAt (T% X) (π x)) (hZ : MDiffAt (T% Z) (π x)) :
    hD.curvature (X + Z) Y x = hD.curvature X Y x + hD.curvature Z Y x := by
  have := hD.completeSpace_model x
  simp only [curvature_apply, horizontalLiftField_add,
    mlieBracket_add_left (hD.mdifferentiableAt_horizontalLiftField hπ hn hX)
      (hD.mdifferentiableAt_horizontalLiftField hπ hn hZ),
    mlieBracket_add_left hX hZ, horizontalLiftField_apply, map_add, Submodule.coe_add]
  abel

/-- Curvature is additive in its second argument. -/
theorem curvature_add_right (hY : MDiffAt (T% Y) (π x)) (hZ : MDiffAt (T% Z) (π x)) :
    hD.curvature X (Y + Z) x = hD.curvature X Y x + hD.curvature X Z x := by
  rw [congrFun (hD.curvature_swap X (Y + Z)) x, Pi.neg_apply,
    hD.curvature_add_left hπ hn hY hZ]
  rw [hD.curvature_swap Y X, hD.curvature_swap Z X]
  simp only [Pi.neg_apply, neg_neg, neg_add]

/-- Multiplying the first field by a function on the base multiplies the curvature by its
pullback. -/
theorem curvature_smul_left {g : B → 𝕜} (hg : MDifferentiableAt J 𝓘(𝕜) g (π x))
    (hX : MDiffAt (T% X) (π x)) :
    hD.curvature (g • X) Y x = g (π x) • hD.curvature X Y x := by
  have := hD.completeSpace_model x
  -- The derivative terms in the two Lie brackets cancel.
  rw [curvature_apply, horizontalLiftField_smul,
    mlieBracket_smul_left (hg.comp x (hD.mdifferentiable x))
      (hD.mdifferentiableAt_horizontalLiftField hπ hn hX),
    hD.horizontalLiftField_apply (mlieBracket J (g • X) Y) x,
    mlieBracket_smul_left hg hX,
    mvfderiv_comp_apply x hg (hD.mdifferentiable x), hD.mfderiv_horizontalLiftField]
  simp only [curvature_apply, horizontalLiftField_apply, Function.comp_apply, map_add, map_smul,
    Submodule.coe_add, Submodule.coe_smul, smul_sub]
  abel

/-- Multiplying the second field by a function on the base multiplies the curvature by its
pullback. -/
theorem curvature_smul_right {g : B → 𝕜} (hg : MDifferentiableAt J 𝓘(𝕜) g (π x))
    (hY : MDiffAt (T% Y) (π x)) :
    hD.curvature X (g • Y) x = g (π x) • hD.curvature X Y x := by
  rw [congrFun (hD.curvature_swap X (g • Y)) x, Pi.neg_apply,
    hD.curvature_smul_left hπ hn hg hY]
  rw [hD.curvature_swap Y X]
  simp

/-- Curvature is homogeneous in its first argument. -/
theorem curvature_const_smul_left (c : 𝕜) (hX : MDiffAt (T% X) (π x)) :
    hD.curvature (c • X) Y x = c • hD.curvature X Y x :=
  hD.curvature_smul_left hπ hn (g := fun _ ↦ c) mdifferentiableAt_const hX

/-- Curvature is homogeneous in its second argument. -/
theorem curvature_const_smul_right (c : 𝕜) (hY : MDiffAt (T% Y) (π x)) :
    hD.curvature X (c • Y) x = c • hD.curvature X Y x :=
  hD.curvature_smul_right hπ hn (g := fun _ ↦ c) mdifferentiableAt_const hY

/-- Negating the first field negates the curvature. -/
theorem curvature_neg_left (hX : MDiffAt (T% X) (π x)) :
    hD.curvature (-X) Y x = -hD.curvature X Y x := by
  rw [← neg_one_smul 𝕜 X, hD.curvature_const_smul_left hπ hn _ hX, neg_one_smul]

/-- Negating the second field negates the curvature. -/
theorem curvature_neg_right (hY : MDiffAt (T% Y) (π x)) :
    hD.curvature X (-Y) x = -hD.curvature X Y x := by
  rw [← neg_one_smul 𝕜 Y, hD.curvature_const_smul_right hπ hn _ hY, neg_one_smul]

/-- Curvature is subtractive in its first argument. -/
theorem curvature_sub_left (hX : MDiffAt (T% X) (π x)) (hZ : MDiffAt (T% Z) (π x)) :
    hD.curvature (X - Z) Y x = hD.curvature X Y x - hD.curvature Z Y x := by
  rw [sub_eq_add_neg, hD.curvature_add_left hπ hn hX (mdifferentiableAt_neg_section hZ),
    hD.curvature_neg_left hπ hn hZ, ← sub_eq_add_neg]

/-- Curvature is subtractive in its second argument. -/
theorem curvature_sub_right (hY : MDiffAt (T% Y) (π x)) (hZ : MDiffAt (T% Z) (π x)) :
    hD.curvature X (Y - Z) x = hD.curvature X Y x - hD.curvature X Z x := by
  rw [sub_eq_add_neg, hD.curvature_add_right hπ hn hY (mdifferentiableAt_neg_section hZ),
    hD.curvature_neg_right hπ hn hZ, ← sub_eq_add_neg]

variable (Y) in
/-- Curvature at `x` is tensorial at `π x` in its first argument. -/
theorem tensorialAt_curvature_left : TensorialAt J F (hD.curvature · Y x) (π x) where
  smul hg hX := hD.curvature_smul_left hπ hn hg hX
  add hX hZ := hD.curvature_add_left hπ hn hX hZ

variable (X) in
/-- Curvature at `x` is tensorial at `π x` in its second argument. -/
theorem tensorialAt_curvature_right : TensorialAt J F (hD.curvature X · x) (π x) where
  smul hg hY := hD.curvature_smul_right hπ hn hg hY
  add hY hZ := hD.curvature_add_right hπ hn hY hZ

/-- **Tensoriality of curvature.** Curvature at `x` depends only on the values of its fields at
`π x`. -/
theorem curvature_congr {X' Y' : Π b : B, TangentSpace J b}
    (hX : MDiffAt (T% X) (π x)) (hX' : MDiffAt (T% X') (π x))
    (hY : MDiffAt (T% Y) (π x)) (hY' : MDiffAt (T% Y') (π x))
    (hXX' : X (π x) = X' (π x)) (hYY' : Y (π x) = Y' (π x)) :
    hD.curvature X Y x = hD.curvature X' Y' x := by
  have := hD.finiteDimensional_model x
  have : IsManifold J (1 + 1) B := by rw [one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle 1 F (TangentSpace J : B → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact TensorialAt.pointwise₂ (fun _ _ ↦ hD.tensorialAt_curvature_left _ hπ hn)
    (fun _ _ ↦ hD.tensorialAt_curvature_right _ hπ hn) hX hX' hY hY' hXX' hYY'

end Tensoriality

section Verticality

variable [CompleteSpace 𝕜] [CompleteSpace E]
  [IsManifold I (minSmoothness 𝕜 2) P] [IsManifold J (minSmoothness 𝕜 2) B]
  {x : P} {X Y : Π b : B, TangentSpace J b}
  (hπ : ContMDiffAt I J (minSmoothness 𝕜 2) π x) (hn : 1 ≤ n)
  (hX : MDiffAt (T% X) (π x)) (hY : MDiffAt (T% Y) (π x))

include hπ hn hX hY

/-- Curvature projects to zero in the tangent space of the base. -/
@[simp]
theorem mfderiv_curvature : mfderiv I J π x (hD.curvature X Y x) = 0 := by
  have := hD.completeSpace_model x
  have : IsManifold J 2 B := .of_le (le_minSmoothness (𝕜 := 𝕜))
  have hπ₂ : ContMDiffAt I J 2 π x := hπ.of_le le_minSmoothness
  rw [curvature_apply, map_sub,
    mfderiv_mlieBracket_of_eventually_related hπ le_rfl
      (hD.mdifferentiableAt_horizontalLiftField hπ₂ hn hX)
      (hD.mdifferentiableAt_horizontalLiftField hπ₂ hn hY) hX hY
      (Eventually.of_forall (hD.mfderiv_horizontalLiftField X))
      (Eventually.of_forall (hD.mfderiv_horizontalLiftField Y)),
    hD.mfderiv_horizontalLiftField, sub_self]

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
