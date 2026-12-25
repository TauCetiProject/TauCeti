/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.Evaluation
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# Components of the gauge differential

Evaluate smooth forms on smooth vector fields so their coefficients can themselves be
differentiated. In commuting directions, the two-form `d_A b` is the antisymmetrization
of the covariant derivatives of the coefficients of `b`. In an arbitrary direction the
connection terms cancel when differentiating an invariant pairing.
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff

namespace TauCeti.YangMills

open SmoothForm

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]

variable (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable (A : SmoothForm I M 𝔨 1)

/-- The adjoint covariant derivative in direction `X`, on coefficient functions. -/
def covDeriv : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ →ₗ[ℝ] C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ where
  toFun f := evalFields (gaugeCovariantDeriv β A (SmoothForm.ofFunction f)) ![X]
  map_add' f g := by
    have he : SmoothForm.ofFunction (f + g) =
        SmoothForm.ofFunction f + SmoothForm.ofFunction g := by
      ext x v
      simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    rw [he, map_add]
    ext x
    simp
  map_smul' c f := by
    have he : SmoothForm.ofFunction (c • f) = c • SmoothForm.ofFunction f := by
      ext x v
      simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    rw [he, map_smul]
    ext x
    simp

theorem covDeriv_def (f : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    covDeriv X β A f = evalFields (gaugeCovariantDeriv β A (SmoothForm.ofFunction f)) ![X] :=
  (rfl)

theorem covDeriv_apply (f : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) (x : M) :
    covDeriv X β A f x = mvfderiv I f x (X x) + β (A.val x ![X x]) (f x) := by
  rw [covDeriv_def, evalFields_one, gaugeCovariantDeriv_val, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, mextDeriv_ofFunction_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]

/-- In commuting directions the covariant exterior differential of a one-form is the
difference of the directional covariant derivatives of its components. -/
theorem evalFields_gaugeCovariantExtDeriv (h : ∀ x, mlieBracket I X Y x = 0)
    (b : SmoothForm I M 𝔨 1) :
    evalFields (gaugeCovariantExtDeriv β A b) ![X, Y] =
      covDeriv X β A (evalFields b ![Y]) - covDeriv Y β A (evalFields b ![X]) := by
  have he (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      ⇑(evalFields b ![Z]) = fun y ↦ b.val y ![Z y] := funext (evalFields_one Z b)
  ext x
  rw [evalFields_two, gaugeCovariantExtDeriv_val,
    SmoothForm.mextDeriv_apply_one (X.contMDiff.mdifferentiable (by simp) x)
      (Y.contMDiff.mdifferentiable (by simp) x), h,
    ContMDiffMap.coe_sub, Pi.sub_apply, covDeriv_apply, covDeriv_apply, he, he]
  rw [(b.val x).map_coord_zero 0 (Matrix.cons_val_zero _ _), sub_zero]
  abel

section Pair

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (B : 𝔨 →L[ℝ] 𝔨 →L[ℝ] W)

/-- Pointwise extension of the fibre pairing, bilinear over smooth scalar functions. -/
def pair : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
    C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; 𝓘(ℝ, W), W⟯ :=
  LinearMap.mk₂ _ (fun u v ↦ ⟨fun x ↦ B (u x) (v x),
    (B.contMDiff.comp u.contMDiff).clm_apply v.contMDiff⟩)
    (fun u v w ↦ by ext x; exact congrArg (· (w x)) (map_add B (u x) (v x)))
    (fun c u v ↦ by ext x; exact congrArg (· (v x)) (map_smul B (c x) (u x)))
    (fun u v w ↦ by ext x; exact map_add (B (u x)) (v x) (w x))
    (fun c u v ↦ by ext x; exact map_smul (B (u x)) (c x) (v x))

omit [IsManifold I ∞ M] in
@[simp]
theorem pair_apply (u v : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) (x : M) :
    pair B u v x = B (u x) (v x) :=
  (rfl)

end Pair

/-- In commuting directions the commutator of the covariant derivatives is the
adjoint action of the curvature. -/
theorem covDeriv_comm (h : ∀ x, mlieBracket I X Y x = 0)
    (hβ : ∀ u v, β u v = -β v u)
    (hJ : ∀ a u v, β a (β u v) = β (β a u) v + β u (β a v))
    (f : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    covDeriv X β A (covDeriv Y β A f) - covDeriv Y β A (covDeriv X β A f) =
      pair β (evalFields (gaugeCurvature β A) ![X, Y]) f := by
  rw [covDeriv_def Y β A f, covDeriv_def X β A f,
    ← evalFields_gaugeCovariantExtDeriv X Y β A h,
    gaugeCovariantExtDeriv_gaugeCovariantDeriv β hβ hJ]
  ext x
  rw [evalFields_two, SmoothForm.wedgeWith_apply_zero_right, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, pair_apply, evalFields_two]

/-- The product rule for an invariant pairing uses the covariant derivative on both factors.
Neither symmetry nor nondegeneracy is needed. -/
theorem deriv_pair (hκ : ∀ a u v, κ (β a u) v + κ u (β a v) = 0)
    (u v : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    vectorFieldDerivation X (pair κ u v) =
      pair κ (covDeriv X β A u) v + pair κ u (covDeriv X β A v) := by
  ext x
  have hu := u.contMDiff.mdifferentiable (by simp) x
  have hv := v.contMDiff.mdifferentiable (by simp) x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffMap.coe_add,
    Pi.add_apply, pair_apply, pair_apply, covDeriv_apply, covDeriv_apply,
    show ⇑(pair κ u v) = fun y ↦ (κ ∘ u) y (v y) from funext (pair_apply κ u v),
    mvfderiv_clm_apply (κ.mdifferentiableAt.comp x hu) hv,
    κ.mvfderiv_comp_apply hu, Function.comp_apply, map_add, add_apply, map_add]
  linear_combination -(hκ (A.val x ![X x]) (u x) (v x))

end TauCeti.YangMills
