/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.PDE.Stokes.CoordinateFree
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# Covariance of Stokes flow under rigid motions

A rigid motion `T x = O x + c`, with `O` orthogonal and `c` a translation, transports a velocity
`u`, a pressure `p` and a body force `f` to the fields `u'`, `p'` and `f'` determined by
`u' (T x) = O (u x)`, `p' (T x) = p x` and `f' (T x) = O (f x)`, that is
`u' y = O (u (O⁻¹ (y - c)))`, `p' y = p (O⁻¹ (y - c))` and `f' y = O (f (O⁻¹ (y - c)))`. This file
shows that the velocity gradient, the stress, the traction, the divergence of the stress and the
steady Stokes equations are covariant under this transport (Kim–Karrila, *Microhydrodynamics*,
§1.2). No condition is imposed on `det O`, so reflections are included.

On the coordinate space `ι → ℝ`, with `O ∈ Matrix.orthogonalGroup ι ℝ` and `O⁻¹ = Oᵀ`:

* `TauCeti.Stokes.velocityGradient_rigidMotion`: `Du' (T x) = O Du(x) Oᵀ`, and so
  `div u' (T x) = div u x` (`TauCeti.Stokes.trace_velocityGradient_rigidMotion`);
* `TauCeti.Stokes.stress_rigidMotion`: `σ(u',p') (T x) = O σ(u,p)(x) Oᵀ`, and the traction on the
  rotated normal is the rotated traction, `σ(u',p') (T x) (O n) = O (σ(u,p)(x) n)`
  (`TauCeti.Stokes.stress_rigidMotion_mulVec`);
* `TauCeti.Stokes.stressDivergence_rigidMotion`: the row divergence of the transported matrix
  field `y ↦ O σ(O⁻¹ (y - c)) Oᵀ` at `T x` is `O (Div σ)(x)`, for any matrix field `σ` whose entries
  are differentiable at `x`; in particular `Div σ(u',p') (T x) = O Div σ(u,p)(x)`
  (`TauCeti.Stokes.stressDivergence_stress_rigidMotion`);
* `TauCeti.Stokes.isStokesSolutionAt_rigidMotion_iff`: the transported fields solve the pointwise
  Stokes equations at `T x` exactly when the original fields solve them at `x`.

The velocity gradient and stress laws need no regularity. The divergence laws assume the entries
of the stress differentiable at `x`, as for `TauCeti.Stokes.IsStokesSolutionAt.add`, since the row
divergence differentiates entry by entry.

Without coordinates, for real inner product spaces `F` and `G`, a linear isometric equivalence
`O : F ≃ₗᵢ[ℝ] G` and `c : G`, the same transport along `T x = O x + c` takes fields on `F` to fields
on `G`; for `G = F` this is a rigid motion of `F`. With the coordinate-free stress
`TauCeti.Stokes.stressOperator`, and conjugation `A ↦ O A O⁻¹` written
`LinearIsometryEquiv.conjStarAlgEquiv`:

* `TauCeti.Stokes.stressOperator_rigidMotion`: `σ(u',p') (T x) = O σ(u,p)(x) O⁻¹`, with the
  traction law `TauCeti.Stokes.stressOperator_rigidMotion_apply`;
* `TauCeti.Stokes.traceL_fderiv_rigidMotion`: in finite dimension, the divergence
  `TauCeti.traceL (fderiv ℝ σ x)` of an operator field `σ` is covariant, with no regularity
  assumption; in particular `Div σ(u',p') (T x) = O Div σ(u,p)(x)`
  (`TauCeti.Stokes.traceL_fderiv_stressOperator_rigidMotion`).

The chain rule behind all of these is `ContinuousLinearEquiv.fderiv_comp_comp_symm_sub`, and the
pointwise frame laws are `TauCeti.Stokes.newtonianStress_mul_mul_transpose` and
`TauCeti.Stokes.newtonianStressOperator_conjStarAlgEquiv`.

## References

* Sangtae Kim and Seppo J. Karrila, *Microhydrodynamics: Principles and Selected Applications*,
  Butterworth–Heinemann, 1991, §1.2.
-/

public section

open Matrix
open scoped Topology

namespace TauCeti.Stokes

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Matrix ι ι ℝ}

/-- **Covariance of the velocity gradient.** The velocity `y ↦ O u(Oᵀ (y - c))` transported by
the rigid motion `x ↦ O x + c` has velocity gradient `O Du(x) Oᵀ` at `O x + c`. No regularity of
`u` is needed. -/
theorem velocityGradient_rigidMotion (hO : O ∈ orthogonalGroup ι ℝ) (u : (ι → ℝ) → ι → ℝ)
    (c x : ι → ℝ) :
    velocityGradient (fun y => O *ᵥ u (Oᵀ *ᵥ (y - c))) (O *ᵥ x + c) =
      O * velocityGradient u x * Oᵀ := by
  have h₁ := (mem_orthogonalGroup_iff ι ℝ).mp hO
  have h₂ := (mem_orthogonalGroup_iff' ι ℝ).mp hO
  -- Multiplication by `O` as a continuous linear equivalence, with inverse `Oᵀ`.
  let e : (ι → ℝ) ≃L[ℝ] ι → ℝ := (O.toLinearEquiv' ⟨Oᵀ, h₂, h₁⟩).toContinuousLinearEquiv
  have he : ((e : (ι → ℝ) →L[ℝ] ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = O.mulVecLin := by
    ext v; simp [e]
  have he' : ((e.symm : (ι → ℝ) →L[ℝ] ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = Oᵀ.mulVecLin := by
    ext v; simp [e]
  have h := e.fderiv_comp_comp_symm_sub e u c x
  simp only [← ContinuousLinearEquiv.coe_coe, ← ContinuousLinearMap.coe_coe, he, he',
    mulVecLin_apply] at h
  rw [velocityGradient_def, h, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, he,
    he', toMatrix'_mulVecLin, toMatrix'_mulVecLin, velocityGradient_def, Matrix.mul_assoc]

/-- The divergence is invariant under a rigid motion: the transported velocity has divergence
`div u (x)` at `O x + c`. -/
theorem trace_velocityGradient_rigidMotion (hO : O ∈ orthogonalGroup ι ℝ)
    (u : (ι → ℝ) → ι → ℝ) (c x : ι → ℝ) :
    (velocityGradient (fun y => O *ᵥ u (Oᵀ *ᵥ (y - c))) (O *ᵥ x + c)).trace =
      (velocityGradient u x).trace := by
  rw [velocityGradient_rigidMotion hO, trace_mul_cycle, (mem_orthogonalGroup_iff' ι ℝ).mp hO,
    Matrix.one_mul]

/-- **Covariance of the stress.** The stress of the velocity and pressure transported by the rigid
motion `x ↦ O x + c` is `O σ(u,p)(x) Oᵀ` at `O x + c`. -/
theorem stress_rigidMotion (hO : O ∈ orthogonalGroup ι ℝ) (μ : ℝ) (u : (ι → ℝ) → ι → ℝ)
    (p : (ι → ℝ) → ℝ) (c x : ι → ℝ) :
    stress μ (fun y => O *ᵥ u (Oᵀ *ᵥ (y - c))) (fun y => p (Oᵀ *ᵥ (y - c))) (O *ᵥ x + c) =
      O * stress μ u p x * Oᵀ := by
  rw [stress_def, velocityGradient_rigidMotion hO, newtonianStress_mul_mul_transpose hO,
    add_sub_cancel_right, mulVec_mulVec, (mem_orthogonalGroup_iff' ι ℝ).mp hO, one_mulVec,
    stress_def]

/-- **Covariance of the traction.** At `O x + c`, the transported stress acting on the rotated
normal `O ν` is the rotated traction `O (σ(u,p)(x) ν)`. -/
theorem stress_rigidMotion_mulVec (hO : O ∈ orthogonalGroup ι ℝ) (μ : ℝ)
    (u : (ι → ℝ) → ι → ℝ) (p : (ι → ℝ) → ℝ) (c x ν : ι → ℝ) :
    stress μ (fun y => O *ᵥ u (Oᵀ *ᵥ (y - c))) (fun y => p (Oᵀ *ᵥ (y - c))) (O *ᵥ x + c) *ᵥ
        (O *ᵥ ν) = O *ᵥ (stress μ u p x *ᵥ ν) := by
  rw [stress_rigidMotion hO, mulVec_mulVec, Matrix.mul_assoc, mulVec_mulVec,
    (mem_orthogonalGroup_iff' ι ℝ).mp hO, Matrix.mul_one]

/-- **Covariance of the row divergence.** For a matrix field `σ` whose entries are differentiable
at `x`, the transported field `y ↦ O σ(Oᵀ (y - c)) Oᵀ` has row divergence `O (Div σ)(x)` at
`O x + c`. -/
theorem stressDivergence_rigidMotion (hO : O ∈ orthogonalGroup ι ℝ)
    {σ : (ι → ℝ) → Matrix ι ι ℝ} (c : ι → ℝ) {x : ι → ℝ}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y => σ y i j) x) :
    stressDivergence (fun y => O * σ (Oᵀ *ᵥ (y - c)) * Oᵀ) (O *ᵥ x + c) =
      O *ᵥ stressDivergence σ x := by
  have h₂ := (mem_orthogonalGroup_iff' ι ℝ).mp hO
  have hx : Oᵀ *ᵥ (O *ᵥ x + c - c) = x := by
    rw [add_sub_cancel_right, mulVec_mulVec, h₂, one_mulVec]
  -- The transposed rows of the transported field are transported vector fields.
  have hrow : ∀ a : ι → ℝ, (fun y => (O * σ (Oᵀ *ᵥ (y - c)) * Oᵀ)ᵀ *ᵥ a) =
      fun y => O *ᵥ ((fun z => (σ z)ᵀ *ᵥ (Oᵀ *ᵥ a)) (Oᵀ *ᵥ (y - c))) := fun a => by
    funext y
    simp only [transpose_mul, transpose_transpose, mulVec_mulVec, Matrix.mul_assoc]
  -- The entries of the transported field are differentiable at the image point.
  have hσ' : ∀ i j, DifferentiableAt ℝ (fun y => (O * σ (Oᵀ *ᵥ (y - c)) * Oᵀ) i j)
      (O *ᵥ x + c) := by
    have hT : DifferentiableAt ℝ (fun y => Oᵀ *ᵥ (y - c)) (O *ᵥ x + c) :=
      Matrix.differentiableAt_mulVec (fun _ _ => differentiableAt_const _)
        (differentiableAt_id.sub_const c)
    intro i j
    have hij : (fun y => (O * σ (Oᵀ *ᵥ (y - c)) * Oᵀ) i j) =
        fun y => ∑ l, (∑ k, O i k * σ (Oᵀ *ᵥ (y - c)) k l) * Oᵀ l j :=
      funext fun y => by simp only [Matrix.mul_apply]
    rw [hij]
    refine DifferentiableAt.fun_sum fun l _ => DifferentiableAt.mul_const
      (DifferentiableAt.fun_sum fun k _ => DifferentiableAt.const_mul ?_ _) _
    have hσx : DifferentiableAt ℝ (fun z => σ z k l) (Oᵀ *ᵥ (O *ᵥ x + c - c)) := by
      rw [hx]
      exact hσ k l
    exact DifferentiableAt.comp (g := fun z => σ z k l) (O *ᵥ x + c) hσx hT
  have key : ∀ a : ι → ℝ, a ⬝ᵥ stressDivergence (fun y => O * σ (Oᵀ *ᵥ (y - c)) * Oᵀ)
      (O *ᵥ x + c) = a ⬝ᵥ (O *ᵥ stressDivergence σ x) := fun a => by
    rw [dotProduct_stressDivergence hσ', hrow,
      trace_velocityGradient_rigidMotion hO (fun z => (σ z)ᵀ *ᵥ (Oᵀ *ᵥ a)),
      ← dotProduct_stressDivergence hσ, dotProduct_mulVec, mulVec_transpose]
  funext i
  simpa using key (Pi.single i 1)

/-- **Covariance of the stress divergence.** If the entries of `σ(u,p)` are differentiable at `x`,
then the stress of the transported velocity and pressure has divergence `O (Div σ(u,p))(x)` at
`O x + c`. -/
theorem stressDivergence_stress_rigidMotion (hO : O ∈ orthogonalGroup ι ℝ) (μ : ℝ)
    {u : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ} (c : ι → ℝ) {x : ι → ℝ}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y => stress μ u p y i j) x) :
    stressDivergence (stress μ (fun y => O *ᵥ u (Oᵀ *ᵥ (y - c))) (fun y => p (Oᵀ *ᵥ (y - c))))
        (O *ᵥ x + c) = O *ᵥ stressDivergence (stress μ u p) x := by
  have hstress : stress μ (fun y => O *ᵥ u (Oᵀ *ᵥ (y - c))) (fun y => p (Oᵀ *ᵥ (y - c))) =
      fun y => O * stress μ u p (Oᵀ *ᵥ (y - c)) * Oᵀ := by
    funext y
    have hy : O *ᵥ (Oᵀ *ᵥ (y - c)) + c = y := by
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff ι ℝ).mp hO, one_mulVec, sub_add_cancel]
    simpa only [hy] using stress_rigidMotion hO μ u p c (Oᵀ *ᵥ (y - c))
  rw [hstress, stressDivergence_rigidMotion hO c hσ]

/-- **Covariance of the Stokes equations.** If the entries of `σ(u,p)` are differentiable at `x`,
then the velocity, pressure and body force transported by the rigid motion `x ↦ O x + c` solve the
pointwise Stokes equations at `O x + c` if and only if `(u, p, f)` solves them at `x`. -/
theorem isStokesSolutionAt_rigidMotion_iff (hO : O ∈ orthogonalGroup ι ℝ) {μ : ℝ}
    {u f : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ} (c : ι → ℝ) {x : ι → ℝ}
    (hσ : ∀ i j, DifferentiableAt ℝ (fun y => stress μ u p y i j) x) :
    IsStokesSolutionAt μ (fun y => O *ᵥ u (Oᵀ *ᵥ (y - c))) (fun y => p (Oᵀ *ᵥ (y - c)))
        (fun y => O *ᵥ f (Oᵀ *ᵥ (y - c))) (O *ᵥ x + c) ↔ IsStokesSolutionAt μ u p f x := by
  have h₂ := (mem_orthogonalGroup_iff' ι ℝ).mp hO
  have hmom : stressDivergence (stress μ (fun y => O *ᵥ u (Oᵀ *ᵥ (y - c)))
      (fun y => p (Oᵀ *ᵥ (y - c)))) (O *ᵥ x + c) + O *ᵥ f (Oᵀ *ᵥ (O *ᵥ x + c - c)) =
      O *ᵥ (stressDivergence (stress μ u p) x + f x) := by
    rw [stressDivergence_stress_rigidMotion hO μ c hσ, add_sub_cancel_right, mulVec_mulVec, h₂,
      one_mulVec, mulVec_add]
  have hinj : ∀ v : ι → ℝ, O *ᵥ v = 0 ↔ v = 0 := fun v =>
    ⟨fun h => by rw [← one_mulVec v, ← h₂, ← mulVec_mulVec, h, mulVec_zero],
      fun h => by rw [h, mulVec_zero]⟩
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(hinj _).1 (hmom ▸ h₁), trace_velocityGradient_rigidMotion hO u c x ▸ h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨hmom ▸ (hinj _).2 h₁, (trace_velocityGradient_rigidMotion hO u c x).symm ▸ h₂⟩

end Coordinates

section CoordinateFree

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G]

/-- **Covariance of the coordinate-free stress.** For a linear isometric equivalence `O`, the
stress of the velocity `y ↦ O u(O⁻¹ (y - c))` and pressure `y ↦ p(O⁻¹ (y - c))` at `O x + c` is
the conjugate `O σ(u,p)(x) O⁻¹`. No regularity is needed. -/
theorem stressOperator_rigidMotion [CompleteSpace F] [CompleteSpace G] (O : F ≃ₗᵢ[ℝ] G) (μ : ℝ)
    (u : F → F) (p : F → ℝ) (c : G) (x : F) :
    stressOperator μ (fun y => O (u (O.symm (y - c)))) (fun y => p (O.symm (y - c))) (O x + c) =
      O.conjStarAlgEquiv (stressOperator μ u p x) := by
  have h := O.toContinuousLinearEquiv.fderiv_comp_comp_symm_sub O.toContinuousLinearEquiv u c x
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm] at h
  rw [stressOperator_def, h, add_sub_cancel_right, O.symm_apply_apply, stressOperator_def,
    ← newtonianStressOperator_conjStarAlgEquiv, LinearIsometryEquiv.conjStarAlgEquiv_apply]

/-- **Covariance of the coordinate-free traction.** At `O x + c`, the transported stress acting on
the normal `O ν` is `O (σ(u,p)(x) ν)`. -/
theorem stressOperator_rigidMotion_apply [CompleteSpace F] [CompleteSpace G] (O : F ≃ₗᵢ[ℝ] G)
    (μ : ℝ) (u : F → F) (p : F → ℝ) (c : G) (x ν : F) :
    stressOperator μ (fun y => O (u (O.symm (y - c)))) (fun y => p (O.symm (y - c))) (O x + c)
        (O ν) = O (stressOperator μ u p x ν) := by
  rw [stressOperator_rigidMotion, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    O.symm_apply_apply]

/-- **Covariance of the divergence of an operator field.** For an operator field `σ` on a
finite-dimensional space, the transported field `y ↦ O σ(O⁻¹ (y - c)) O⁻¹` has divergence
`O (TauCeti.traceL (fderiv ℝ σ x))` at `O x + c`. No regularity of `σ` is needed. -/
theorem traceL_fderiv_rigidMotion [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (O : F ≃ₗᵢ[ℝ] G) (σ : F → F →L[ℝ] F) (c : G) (x : F) :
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
  let b := stdOrthonormalBasis ℝ G
  rw [hσ, h, ContinuousLinearMap.traceL_apply_eq_sum _ b,
    ContinuousLinearMap.traceL_apply_eq_sum _ (b.map O.symm), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **Covariance of the coordinate-free stress divergence.** The stress of the transported velocity
and pressure has divergence `O (Div σ(u,p))(x)` at `O x + c`, with no regularity assumption. -/
theorem traceL_fderiv_stressOperator_rigidMotion [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (O : F ≃ₗᵢ[ℝ] G) (μ : ℝ) (u : F → F) (p : F → ℝ) (c : G) (x : F) :
    traceL (fderiv ℝ
        (stressOperator μ (fun y => O (u (O.symm (y - c)))) (fun y => p (O.symm (y - c))))
        (O x + c)) =
      O (traceL (fderiv ℝ (stressOperator μ u p) x)) := by
  have hσ : stressOperator μ (fun y => O (u (O.symm (y - c)))) (fun y => p (O.symm (y - c))) =
      fun y => O.conjStarAlgEquiv (stressOperator μ u p (O.symm (y - c))) := by
    funext y
    have hy : O (O.symm (y - c)) + c = y := by rw [O.apply_symm_apply, sub_add_cancel]
    simpa only [hy] using stressOperator_rigidMotion O μ u p c (O.symm (y - c))
  rw [hσ, traceL_fderiv_rigidMotion]

end CoordinateFree

end TauCeti.Stokes
