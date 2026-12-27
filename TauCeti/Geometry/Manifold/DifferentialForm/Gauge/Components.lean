/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Bilinear
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.VectorField.Derivation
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

namespace ContMDiffSection

open TauCeti TauCeti.SmoothForm ContMDiffMap
open ContinuousLinearMap (pair pair_apply)

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]

section

variable [IsManifold I 2 M]
variable (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable (A : SmoothForm I M 𝔨 1)

/-- The adjoint covariant derivative in direction `X`, on coefficient functions. -/
def covDeriv : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ →ₗ[ℝ] C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯ where
  toFun f := evalFields (gaugeCovariantDeriv β A (SmoothForm.ofFunction f)) ![X]
  map_add' f g := by rw [ofFunction_add, map_add, evalFields_add]
  map_smul' c f := by rw [ofFunction_smul, map_smul, evalFields_smul, RingHom.id_apply]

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

/-- In commuting directions the commutator of the covariant derivatives is the
adjoint action of the curvature. -/
theorem covDeriv_covDeriv_sub_covDeriv_covDeriv (h : ∀ x, mlieBracket I X Y x = 0)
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

end

variable [IsManifold I ∞ M]
variable (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

variable (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) (κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ)
variable (A : SmoothForm I M 𝔨 1)

/-- The connection differentiates the scalar coefficient and acts on the section. -/
theorem covDeriv_smul (f : C^∞⟮I, M; ℝ⟯) (u : C^∞⟮I, M; 𝓘(ℝ, 𝔨), 𝔨⟯) :
    covDeriv X β A (f • u) = vectorFieldDerivation X f • u + f • covDeriv X β A u := by
  ext x
  rw [covDeriv_apply, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_smul',
    ContMDiffMap.coe_smul', ContMDiffMap.coe_smul', Pi.smul_apply', Pi.smul_apply',
    Pi.smul_apply', covDeriv_apply, map_smul,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    mvfderiv_smul (f.contMDiff.mdifferentiable (by simp) x)
      (u.contMDiff.mdifferentiable (by simp) x), add_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_add]
  abel

/-- The product rule for an invariant pairing uses the covariant derivative on both factors.
Neither symmetry nor nondegeneracy is needed. -/
theorem vectorFieldDerivation_pair (hκ : ∀ a u v, κ (β a u) v + κ u (β a v) = 0)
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

end ContMDiffSection
