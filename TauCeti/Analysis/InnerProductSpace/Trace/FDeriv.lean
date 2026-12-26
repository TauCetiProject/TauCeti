/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# The divergence of an operator field

On a finite-dimensional real inner product space `E`, the divergence of an operator field
`σ : E → E →L[ℝ] E` at `x` is the trace `TauCeti.traceL (fderiv ℝ σ x) = ∑ᵢ (∂_{eᵢ} σ)(x) eᵢ` of
its derivative, for any orthonormal basis `eᵢ` (`ContinuousLinearMap.traceL_apply_eq_sum`). In
coordinates it is the row divergence `(Div σ)ᵢ = ∑ⱼ ∂ⱼ σᵢⱼ`, as in the momentum equation of a
continuum, `Div σ + f = 0`.

`TauCeti.rowDivergence σ` is a name for this vector field. For `σ` differentiable at `x` it is the
sum `∑ⱼ ∂ⱼ (σ eⱼ)(x)` over the columns in any orthonormal basis (`TauCeti.rowDivergence_eq_sum`),
with components `∑ⱼ ∂ⱼ ⟪v, σ eⱼ⟫` (`TauCeti.inner_rowDivergence`). It is additive on differentiable
fields, obeys the product rule `rowDivergence (p • σ) = σ ∇p + p • rowDivergence σ`
(`TauCeti.rowDivergence_smul`), and for `m • id` it is the gradient of `m`
(`TauCeti.rowDivergence_smul_id`). The file `TauCeti/Analysis/Calculus/FDeriv/RowDivergence.lean`
treats measurability and bounds for a field of matrices in coordinates.

This file computes its components. Along a constant vector `a`, the divergence of `σ` is the
divergence `LinearMap.trace ℝ E (fderiv ℝ (fun y => σ(y)† a) x)` of the vector field `σ† a`
(`DifferentiableAt.inner_traceL_fderiv`). For a field of self-adjoint operators, such as a
stress, this is `(Div σ) · a = div (σ a)` (`DifferentiableAt.inner_traceL_fderiv_of_isSelfAdjoint`),
which lets a divergence theorem for vector fields be applied to `σ a`. For such a field and a
vector field `v`, the product rule reads `div (σ v) = (Div σ) · v + tr (σ Dv)`
(`DifferentiableAt.trace_fderiv_clm_apply_of_isSelfAdjoint`, a case of
`DifferentiableAt.trace_fderiv_clm_apply` for arbitrary fields); this is the pointwise identity
behind the work of a stress against a velocity.

The divergence is covariant under a rigid motion `T x = O x + c` with `O` a linear isometric
equivalence: the operator field `y ↦ O σ(O⁻¹ (y - c)) O⁻¹` has divergence `O (Div σ)(x)` at `T x`,
with no regularity assumption on `σ` (`LinearIsometryEquiv.traceL_fderiv_rigidMotion`).
-/

public section

open ContinuousLinearMap TauCeti
open scoped Gradient InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : E → E →L[ℝ] E} {x : E}

/-- For an operator field differentiable at `x`, the component of its divergence along a
constant vector `a` is the divergence of the vector field `σ† a`: `(Div σ) · a = div (σ† a)`. -/
theorem DifferentiableAt.inner_traceL_fderiv (hσ : DifferentiableAt ℝ σ x) (a : E) :
    ⟪traceL (fderiv ℝ σ x), a⟫_ℝ =
      LinearMap.trace ℝ E (fderiv ℝ (fun y => adjoint (σ y) a) x) := by
  have hderiv : HasFDerivAt (fun y => adjoint (σ y) a)
      ((ContinuousLinearMap.apply ℝ E a).comp (adjointRealCLM.comp (fderiv ℝ σ x))) x :=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp x hσ.hasFDerivAt.clm_adjoint
  rw [hderiv.fderiv, traceL_apply, sum_inner,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  simp [adjoint_inner_right]

/-- For an operator field that is self-adjoint near `x` and differentiable at `x`, the component
of its divergence along a constant vector `a` is the divergence of the vector field `σ a`:
`(Div σ) · a = div (σ a)`. -/
theorem DifferentiableAt.inner_traceL_fderiv_of_isSelfAdjoint (hσ : DifferentiableAt ℝ σ x)
    (hsa : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (σ y)) (a : E) :
    ⟪traceL (fderiv ℝ σ x), a⟫_ℝ = LinearMap.trace ℝ E (fderiv ℝ (fun y => σ y a) x) := by
  have hadj : (fun y => σ y a) =ᶠ[𝓝 x] fun y => adjoint (σ y) a :=
    hsa.mono fun y hy => by simp only [← star_eq_adjoint, hy.star_eq]
  rw [hadj.fderiv_eq, hσ.inner_traceL_fderiv]

/-- **Product rule for the divergence.** For an operator field `σ` and a vector field `v`, both
differentiable at `x`, the divergence of the vector field `σ v` is
`div (σ v) = (Div σ†) · v + tr (σ Dv)`. -/
theorem DifferentiableAt.trace_fderiv_clm_apply (hσ : DifferentiableAt ℝ σ x) {v : E → E}
    (hv : DifferentiableAt ℝ v x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => σ y (v y)) x) =
      ⟪traceL (fderiv ℝ (fun y => adjoint (σ y)) x), v x⟫_ℝ +
        LinearMap.trace ℝ E (σ x ∘L fderiv ℝ v x) := by
  have h := hσ.clm_adjoint.inner_traceL_fderiv (v x)
  simp only [adjoint_adjoint] at h
  rw [h, fderiv_clm_apply hσ hv, fderiv_clm_apply hσ (differentiableAt_const (v x))]
  simp [add_comm]

/-- **Product rule for the divergence of a self-adjoint field.** For an operator field `σ` that is
self-adjoint near `x` and a vector field `v`, both differentiable at `x`, the divergence of the
vector field `σ v` is `div (σ v) = (Div σ) · v + tr (σ Dv)`. -/
theorem DifferentiableAt.trace_fderiv_clm_apply_of_isSelfAdjoint (hσ : DifferentiableAt ℝ σ x)
    (hsa : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (σ y)) {v : E → E} (hv : DifferentiableAt ℝ v x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => σ y (v y)) x) =
      ⟪traceL (fderiv ℝ σ x), v x⟫_ℝ + LinearMap.trace ℝ E (σ x ∘L fderiv ℝ v x) := by
  have hadj : (fun y => adjoint (σ y)) =ᶠ[𝓝 x] σ :=
    hsa.mono fun y hy => by simp only [← star_eq_adjoint, hy.star_eq]
  rw [hσ.trace_fderiv_clm_apply hv, hadj.fderiv_eq]

/-- **Covariance of the divergence of an operator field.** For a linear isometric equivalence `O`
between finite-dimensional spaces, the transported field `y ↦ O σ(O⁻¹ (y - c)) O⁻¹` has divergence
`O (TauCeti.traceL (fderiv ℝ σ x))` at `O x + c`. No regularity of `σ` is needed. -/
theorem LinearIsometryEquiv.traceL_fderiv_rigidMotion {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (O : E ≃ₗᵢ[ℝ] F) (σ : E → E →L[ℝ] E) (c : F)
    (x : E) :
    traceL (fderiv ℝ (fun y => O.conjStarAlgEquiv (σ (O.symm (y - c)))) (O x + c)) =
      O (traceL (fderiv ℝ σ x)) := by
  let e := O.toContinuousLinearEquiv
  have hσ : (fun y => O.conjStarAlgEquiv (σ (O.symm (y - c)))) =
      fun y => e.arrowCongr e (σ (e.symm (y - c))) := by
    funext y
    ext ν
    simp [e]
  have h := e.fderiv_comp_comp_symm_sub (e.arrowCongr e) σ c x
  simp only [e, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  -- Compute both traces as sums over an orthonormal basis `b` and its image under `O⁻¹`.
  let b := stdOrthonormalBasis ℝ F
  rw [hσ, h, ContinuousLinearMap.traceL_apply_eq_sum _ b,
    ContinuousLinearMap.traceL_apply_eq_sum _ (b.map O.symm), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

namespace TauCeti

/-! ### The row divergence as a function of the field -/

/-- The row divergence of an operator field `M` at `x`: the trace `∑ⱼ (∂ⱼ M)(x) eⱼ` of its
derivative, with components `∑ⱼ ∂ⱼ Mᵢⱼ`. It is `0` where `M` is not differentiable. -/
noncomputable def rowDivergence (M : E → E →L[ℝ] E) (x : E) : E :=
  traceL (fderiv ℝ M x)

/-- Unfolding lemma for `rowDivergence`. -/
theorem rowDivergence_def (M : E → E →L[ℝ] E) (x : E) :
    rowDivergence M x = traceL (fderiv ℝ M x) := (rfl)

variable {M N : E → E →L[ℝ] E} {ι : Type*} [Fintype ι]

/-- The row divergence of a differentiable operator field is `∑ⱼ ∂ⱼ (M eⱼ)`, in an arbitrary
orthonormal basis. -/
theorem rowDivergence_eq_sum (b : OrthonormalBasis ι ℝ E) (hM : DifferentiableAt ℝ M x) :
    rowDivergence M x = ∑ j, fderiv ℝ (fun y ↦ M y (b j)) x (b j) := by
  rw [rowDivergence_def, ContinuousLinearMap.traceL_apply_eq_sum _ b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [fderiv_clm_apply hM (differentiableAt_const (b j))]

/-- The component of the row divergence of a differentiable operator field along a vector `v` is
`∑ⱼ ∂ⱼ ⟪v, M eⱼ⟫`. For `v = eᵢ` it is `∑ⱼ ∂ⱼ Mᵢⱼ`. -/
theorem inner_rowDivergence (b : OrthonormalBasis ι ℝ E) (hM : DifferentiableAt ℝ M x) (v : E) :
    ⟪v, rowDivergence M x⟫_ℝ = ∑ j, fderiv ℝ (fun y ↦ ⟪v, M y (b j)⟫_ℝ) x (b j) := by
  rw [rowDivergence_eq_sum b hM, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := ((innerSL ℝ v).hasFDerivAt.comp x
    (hM.clm_apply (differentiableAt_const (b j))).hasFDerivAt).fderiv
  simpa [Function.comp_def] using (DFunLike.congr_fun h (b j)).symm

/-- The row divergence is additive on operator fields that are differentiable at the point. -/
theorem rowDivergence_add (hM : DifferentiableAt ℝ M x) (hN : DifferentiableAt ℝ N x) :
    rowDivergence (fun y ↦ M y + N y) x = rowDivergence M x + rowDivergence N x := by
  simp only [rowDivergence_def, fderiv_fun_add hM hN, map_add]

/-- The row divergence commutes with a constant factor, for every operator field. -/
theorem rowDivergence_const_smul (c : ℝ) (M : E → E →L[ℝ] E) (x : E) :
    rowDivergence (fun y ↦ c • M y) x = c • rowDivergence M x := by
  have h : fderiv ℝ (fun y ↦ c • M y) x = c • fderiv ℝ M x :=
    congrFun (fderiv_const_smul_field c) x
  rw [rowDivergence_def, h, map_smul, rowDivergence_def]

/-- The product rule `rowDivergence (p • M) = M ∇p + p • rowDivergence M`. -/
theorem rowDivergence_smul {p : E → ℝ} (hp : DifferentiableAt ℝ p x)
    (hM : DifferentiableAt ℝ M x) :
    rowDivergence (fun y ↦ p y • M y) x = M x (∇ p x) + p x • rowDivergence M x := by
  simp only [rowDivergence_def, fderiv_fun_smul hp hM, map_add, map_smul,
    ContinuousLinearMap.traceL_smulRight, gradient]
  rw [add_comm]

/-- The row divergence of a constant operator field is zero. -/
@[simp] theorem rowDivergence_const (A : E →L[ℝ] E) : rowDivergence (fun _ ↦ A) x = 0 := by
  simp [rowDivergence_def]

/-- The row divergence of a scalar field `m • id` is the gradient of `m`. Where `m` is not
differentiable both sides are `0`. -/
@[simp] theorem rowDivergence_smul_id (m : E → ℝ) (x : E) :
    rowDivergence (fun y ↦ m y • ContinuousLinearMap.id ℝ E) x = ∇ m x := by
  by_cases hm : DifferentiableAt ℝ m x
  · rw [rowDivergence_smul hm (differentiableAt_const _), rowDivergence_const]
    simp
  · have hE : Nontrivial E := by
      by_contra h
      have := not_nontrivial_iff_subsingleton.1 h
      exact hm (differentiable_of_subsingleton _)
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have h : ¬ DifferentiableAt ℝ (fun y ↦ m y • ContinuousLinearMap.id ℝ E) x := fun h ↦ by
      refine hm ((((innerSL ℝ e).differentiableAt.comp x
        (h.clm_apply (differentiableAt_const e)))).congr_of_eventuallyEq (.of_forall fun y ↦ ?_))
      simp [real_inner_smul_right, he]
    rw [gradient_eq_zero_of_not_differentiableAt hm, rowDivergence_def,
      fderiv_zero_of_not_differentiableAt h, map_zero]

/-- The row divergence of a `C¹` operator field is continuous. -/
theorem continuous_rowDivergence (hM : ContDiff ℝ 1 M) : Continuous (rowDivergence M) :=
  traceL.continuous.comp (hM.continuous_fderiv one_ne_zero)

end TauCeti
