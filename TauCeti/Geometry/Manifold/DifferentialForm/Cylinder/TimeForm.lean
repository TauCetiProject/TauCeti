/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The one-form `F dt` on a cylinder

Let `M` be a manifold and `F` a function on the cylinder `M × [0, 1]`, with time coordinate `t`.
This file defines the one-form `F dt` (`TauCeti.smulTimeForm`), whose value on a tangent vector
is `F` times its time component. It is smooth when `F` is, it restricts to zero on every time
slice `M × {c}`, and its exterior derivative is `dF ∧ dt`. Since it vanishes on both ends of the
cylinder, the cochain-homotopy identity of the homotopy operator applies to it
(`TauCeti.homotopyOperator_mextDeriv_of_mpullback_eq_zero`); this is how the integral
`∫₀¹ F dt` of a Hamiltonian enters the flux of a Hamiltonian diffeotopy.

## Main definitions

* `TauCeti.smulTimeForm J F`: the one-form `F dt` on the cylinder `M × [0, 1]`.

## Main results

* `TauCeti.smulTimeForm_apply`: `(F dt)_p (v) = F p · dt(v)`.
* `TauCeti.smulTimeForm_apply_unitTime`: `(F dt)_p (∂ₜ) = F p`.
* `TauCeti.isSmoothForm_smulTimeForm`: `F dt` is smooth when `F` is.
* `TauCeti.mpullback_smulTimeForm_eq_zero`: `F dt` restricts to zero on every time slice.
* `TauCeti.mextDeriv_smulTimeForm_apply`: `d (F dt) = dF ∧ dt`.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {F : M × unitInterval → ℝ}

/-- The time coordinate `(x, t) ↦ t` of the cylinder, as a real function. -/
private def timeCoord : M × unitInterval → ℝ := fun p ↦ (p.2 : ℝ)

omit [IsManifold J ∞ M] in
private theorem contMDiff_timeCoord :
    ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (timeCoord : M × unitInterval → ℝ) :=
  contMDiff_subtypeVal_Icc.comp contMDiff_snd

omit [IsManifold J ∞ M] in
/-- The derivative of the time coordinate only sees the time component of a tangent vector. -/
private theorem mvfderiv_timeCoord (p : M × unitInterval)
    (v : TangentSpace (J.prod (𝓡∂ 1)) p) :
    mvfderiv (J.prod (𝓡∂ 1)) (timeCoord : M × unitInterval → ℝ) p v =
      mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) p.2 v.2 :=
  mvfderiv_comp_snd_apply Subtype.val p v

variable (J) in
/-- The one-form `F dt` on the cylinder `M × [0, 1]`, where `t` is the time coordinate. Its
contraction with the unit time vector `∂ₜ` is `F`, and it vanishes on spatial vectors. -/
def smulTimeForm (F : M × unitInterval → ℝ) :
    RoughForm (J.prod (𝓡∂ 1)) (M × unitInterval) ℝ 1 :=
  fun p ↦ F p • mextDeriv (RoughForm.ofFunction (J.prod (𝓡∂ 1)) timeCoord) p

private theorem isSmoothForm_mextDeriv_timeCoord :
    IsSmoothForm (J.prod (𝓡∂ 1)) ∞
      (mextDeriv (RoughForm.ofFunction (J.prod (𝓡∂ 1)) (timeCoord : M × unitInterval → ℝ))) :=
  isSmoothForm_mextDeriv (isSmoothForm_ofFunction_iff.2 contMDiff_timeCoord) (by simp)

omit [IsManifold J ∞ M] in
/-- The value of the one-form `F dt` on a tangent vector `v` of the cylinder is `F` times the time
component of `v`. -/
@[simp]
theorem smulTimeForm_apply (F : M × unitInterval → ℝ) (p : M × unitInterval)
    (v : Fin 1 → TangentSpace (J.prod (𝓡∂ 1)) p) :
    smulTimeForm J F p v = F p * mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) p.2 (v 0).2 := by
  rw [smulTimeForm, _root_.smul_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, mvfderiv_timeCoord, smul_eq_mul]

omit [IsManifold J ∞ M] in
/-- On the unit time vector `∂ₜ = (0, 1)` at a point `p` of the cylinder, the one-form `F dt` is
`F p`. -/
theorem smulTimeForm_apply_unitTime (F : M × unitInterval → ℝ) (p : M × unitInterval) :
    smulTimeForm J F p ![(((0 : E), (1 : TangentSpace (𝓡∂ 1) p.2)) :
      TangentSpace (J.prod (𝓡∂ 1)) p)] = F p := by
  rw [smulTimeForm_apply]
  -- The time component of the single vector `(0, 1)` of the family is `1`.
  exact (congrArg (F p * ·) (mfderiv_subtypeVal_Icc_one p.2)).trans (mul_one _)

/-- The one-form `F dt` is smooth when `F` is. -/
theorem isSmoothForm_smulTimeForm (hF : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F) :
    IsSmoothForm (J.prod (𝓡∂ 1)) ∞ (smulTimeForm J F) :=
  (isSmoothForm_mextDeriv_timeCoord (J := J) (M := M)).fun_smul hF

omit [IsManifold J ∞ M] in
/-- The one-form `F dt` restricts to zero on every time slice `M × {c}` of the cylinder. -/
@[simp]
theorem mpullback_smulTimeForm_eq_zero (F : M × unitInterval → ℝ) (c : unitInterval) :
    mpullback J (J.prod (𝓡∂ 1)) (fun x ↦ (x, c)) (smulTimeForm J F) = 0 := by
  funext x
  ext v
  rw [mpullback_apply, smulTimeForm, _root_.smul_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, mvfderiv_timeCoord, mfderiv_prod_left]
  exact (congrArg (F (x, c) • ·) (map_zero (mvfderiv (𝓡∂ 1)
    (Subtype.val : unitInterval → ℝ) c))).trans (mul_zero (F (x, c)))

/-- The exterior derivative of `F dt` is `dF ∧ dt`. -/
theorem mextDeriv_smulTimeForm_apply (hF : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ F)
    (p : M × unitInterval) (u w : TangentSpace (J.prod (𝓡∂ 1)) p) :
    mextDeriv (smulTimeForm J F) p ![u, w] =
      mvfderiv (J.prod (𝓡∂ 1)) F p u *
          mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) p.2 w.2 -
        mvfderiv (J.prod (𝓡∂ 1)) F p w *
          mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) p.2 u.2 := by
  unfold smulTimeForm
  rw [mextDeriv_fun_smul_apply (hF.mdifferentiableAt (by simp))
    (isSmoothForm_mextDeriv_timeCoord.contMDiff.mdifferentiableAt (by simp)),
    mextDeriv_mextDeriv_ofFunction (contMDiff_timeCoord.of_le (by simp))]
  simp only [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, mvfderiv_timeCoord, Pi.zero_apply, FunLike.coe_zero,
    mul_zero, add_zero]

end TauCeti
