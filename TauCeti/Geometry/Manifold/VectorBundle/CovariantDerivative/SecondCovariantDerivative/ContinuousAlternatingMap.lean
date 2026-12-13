/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The second covariant derivative of a two-form on three vector fields

Let `∇` be a smooth connection on the tangent bundle, inducing a connection on the bundle of
two-forms with values in a fixed space `F`. For a smooth two-form `φ` and vector fields `P`, `Q`,
`R`, the function `y ↦ (∇_{P y} φ)(Q y, R y)` is differentiable wherever the vector fields are
(`CovariantDerivative.mdifferentiableAt_continuousAlternatingMap_apply_apply`). Its derivative
along `a` is the second covariant derivative `∇²φ(a, P)(Q, R)` plus the three terms in which `a`
differentiates one of the vector fields
(`CovariantDerivative.mvfderiv_continuousAlternatingMap_apply_apply`). This is the form in which
an identity between the covariant derivatives of a two-form, holding at every point, is
differentiated once more.
-/

public noncomputable section

open Bundle FiberBundle Function
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞] {φ : TauCeti.RoughForm I M F 2}

/-- For a smooth two-form `φ` and vector fields `P`, `Q`, `R` differentiable at `x`, the function
`y ↦ (∇_{P y} φ)(Q y, R y)` is differentiable at `x`. -/
theorem mdifferentiableAt_continuousAlternatingMap_apply_apply
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)))
    {P Q R : Π y : M, TangentSpace I y} {x : M} (hP : MDiffAt (T% P) x)
    (hQ : MDiffAt (T% Q) x) (hR : MDiffAt (T% R) x) :
    MDifferentiableAt I 𝓘(ℝ, F)
      (fun y ↦ (covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (P y) ![Q y, R y] : F))
      x := by
  have hψ := (((contMDiff_continuousAlternatingMap covT (trivial F) hφ) x).mdifferentiableAt
    (by simp)).clm_bundle_apply hP
  have h := hψ.continuousAlternatingMap_bundle_apply (v := ![Q, R]) fun i ↦ by
    fin_cases i
    exacts [hQ, hR]
  simpa only [Matrix.vec2_apply_apply] using Trivial.mdifferentiableAt_section_iff.1 h

/-- **The derivative of a two-form's covariant derivative on three vector fields.** For smooth
vector fields `P`, `Q`, `R` and a smooth two-form `φ`, the derivative along `a` of the function
`y ↦ (∇_{P y} φ)(Q y, R y)` is the second covariant derivative `∇²φ(a, P)(Q, R)` plus the three
terms in which `a` differentiates one of the vector fields. -/
theorem mvfderiv_continuousAlternatingMap_apply_apply
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)))
    {P Q R : Π y : M, TangentSpace I y} (hP : CMDiff ∞ (T% P)) (hQ : CMDiff ∞ (T% Q))
    (hR : CMDiff ∞ (T% R)) (x : M) (a : TangentSpace I x) :
    mvfderiv I
        (fun y ↦ (covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (P y) ![Q y, R y] : F))
        x a =
      (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x a
          (P x) ![Q x, R x] +
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (covT P x a) ![Q x, R x] +
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (P x) ![covT Q x a, R x] +
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (P x) ![Q x, covT R x a] := by
  -- The flat connection of the trivial bundle differentiates functions (`trivial_apply`).
  suffices h : trivial F
      (fun y ↦ covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (P y) ![Q y, R y]) x a =
        (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x a
            (P x) ![Q x, R x] +
          covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (covT P x a) ![Q x, R x] +
          covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (P x) ![covT Q x a, R x] +
          covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (P x) ![Q x, covT R x a] by
    simpa only [trivial_apply] using h
  set cov := covT.continuousAlternatingMap (Fin 2) (trivial (I := I) F)
  -- The section `y ↦ ∇_{P y} φ` of the bundle of two-forms is smooth.
  have hψ := (contMDiff_continuousAlternatingMap covT (trivial F) hφ).clm_bundle_apply hP
  have hQR : ∀ i, MDiffAt (T% (![Q, R] i)) x := by
    intro i
    fin_cases i
    · exact (hQ x).mdifferentiableAt (by simp)
    · exact (hR x).mdifferentiableAt (by simp)
  have h := covariantDerivative_continuousAlternatingMap_apply covT (trivial F)
    ((hψ x).mdifferentiableAt (by simp)) hQR a
  simp only [Matrix.vec2_apply_apply] at h
  have hsec : cov (fun y ↦ cov φ y (P y)) x a =
      cov.secondCovariantDerivative covT φ x a (P x) + cov φ x (covT P x a) := by
    rw [secondCovariantDerivative_apply cov covT hφ x hP a]
    abel
  rw [h, hsec]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.update_vec2_zero, Matrix.update_vec2_one]
  rw [add_apply]
  abel

end CovariantDerivative
