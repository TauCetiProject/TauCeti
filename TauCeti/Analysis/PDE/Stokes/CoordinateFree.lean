/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
public import TauCeti.Analysis.PDE.Stokes.LocalIdentities
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.ContDiff.Adjoint
import TauCeti.Analysis.InnerProductSpace.Trace.FDeriv
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The coordinate-free Stokes stress

On a finite-dimensional real inner product space `F`, this file states the Stokes stress and its
divergence without coordinates, and shows that in every orthonormal basis they read as the
coordinate stress `TauCeti.Stokes.stress` and row divergence `TauCeti.Stokes.stressDivergence` of
the coordinate space `ι → ℝ`.

* `TauCeti.Stokes.newtonianStressOperator μ p A = μ (A + A†) - p I` is the Newtonian stress of a
  velocity gradient `A : F →L[ℝ] F`, with `A†` the adjoint `ContinuousLinearMap.adjoint A`. It is
  self-adjoint, and its matrix in an orthonormal basis is the matrix stress
  `TauCeti.Stokes.newtonianStress` of the matrix of `A`
  (`TauCeti.Stokes.toMatrix_newtonianStressOperator`). It is covariant under conjugation
  `A ↦ O A O⁻¹` by a linear isometric equivalence `O`
  (`LinearIsometryEquiv.newtonianStressOperator_conjStarAlgEquiv`). Its contraction with a
  gradient `B` is `tr (σ(A,p) B) = 2μ tr (e(A) e(B)) - p tr B`, where the strain
  `e(A) = (A + A†) / 2` is `selfAdjointPart ℝ A`
  (`TauCeti.Stokes.trace_newtonianStressOperator_comp`).
* `TauCeti.Stokes.stressOperator μ u p x` is the stress field `-p(x) I + μ (Du(x) + Du(x)†)` of a
  velocity `u : F → F` and a pressure `p : F → ℝ`, where `Du(x) = fderiv ℝ u x`. The divergence
  of `u` is the trace `LinearMap.trace ℝ F (fderiv ℝ u x)`.
* The divergence of an operator field `σ : F → F →L[ℝ] F` is the trace
  `TauCeti.traceL (fderiv ℝ σ x) = ∑ᵢ (∂_{bᵢ} σ)(x) bᵢ` of its derivative, the same sum for every
  orthonormal basis `b`. For the stress field its component along a constant vector `a` is the
  divergence of `σ(u,p) a`, `(Div σ) · a = div (σ a)`
  (`TauCeti.Stokes.inner_traceL_fderiv_stressOperator`). Against a velocity field `v`, the
  divergence of the work flux `σ(u,p) v` is `(Div σ(u,p)) · v + 2μ tr (e(u) e(v)) - p div v`
  (`TauCeti.Stokes.trace_fderiv_stressOperator_apply`).

For an orthonormal basis `b` of `F` indexed by `ι`, let `e = b.toBasis.equivFunL : F ≃L[ℝ] ι → ℝ`
be the coordinate map, and read a velocity, pressure and force in coordinates as `e ∘ u ∘ e.symm`,
`p ∘ e.symm` and `e ∘ f ∘ e.symm`. Then the velocity gradient of the coordinate velocity is the
matrix of `Du` (`TauCeti.Stokes.velocityGradient_equivFunL_comp`, for any basis), the coordinate
stress is the matrix of the stress operator (`TauCeti.Stokes.stress_equivFunL_comp`), and, at
points `x` where `Du` and `p` are differentiable, the row divergence of the coordinate stress is
the coordinate vector of `Div σ(u,p)` (`TauCeti.Stokes.stressDivergence_stress_equivFunL_comp`).
Consequently, at such points, the pointwise Stokes equations `TauCeti.Stokes.IsStokesSolutionAt`
of the coordinate fields are exactly the coordinate-free equations `Div σ(u,p) + f = 0` and
`div u = 0`, in every orthonormal basis (`TauCeti.Stokes.isStokesSolutionAt_equivFunL_comp_iff`).
Since the coordinate-free objects mention no basis, the coordinate formulation is independent of
the orthonormal basis.

## References

* Sangtae Kim and Seppo J. Karrila, *Microhydrodynamics: Principles and Selected Applications*,
  Butterworth–Heinemann, 1991, §1.2.
-/

public section

open ContinuousLinearMap Matrix
open scoped InnerProductSpace Topology

namespace TauCeti.Stokes

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The Newtonian stress operator -/

section CompleteSpace

variable [CompleteSpace F]

/-- The Newtonian stress `σ(A,p) = μ (A + A†) - p I` of a velocity gradient `A : F →L[ℝ] F`, with
viscosity `μ` and pressure `p`, where `A†` is the adjoint of `A`. -/
noncomputable def newtonianStressOperator (μ p : ℝ) (A : F →L[ℝ] F) : F →L[ℝ] F :=
  μ • (A + adjoint A) - p • ContinuousLinearMap.id ℝ F

theorem newtonianStressOperator_def (μ p : ℝ) (A : F →L[ℝ] F) :
    newtonianStressOperator μ p A = μ • (A + adjoint A) - p • ContinuousLinearMap.id ℝ F := (rfl)

/-- The traction of the Newtonian stress on a normal `ν`: `σ(A,p) ν = μ (A ν + A† ν) - p ν`. -/
@[simp]
theorem newtonianStressOperator_apply (μ p : ℝ) (A : F →L[ℝ] F) (ν : F) :
    newtonianStressOperator μ p A ν = μ • (A ν + adjoint A ν) - p • ν := by
  simp [newtonianStressOperator_def]

@[simp]
theorem adjoint_newtonianStressOperator (μ p : ℝ) (A : F →L[ℝ] F) :
    adjoint (newtonianStressOperator μ p A) = newtonianStressOperator μ p A := by
  simp [newtonianStressOperator_def, add_comm]

theorem isSelfAdjoint_newtonianStressOperator (μ p : ℝ) (A : F →L[ℝ] F) :
    IsSelfAdjoint (newtonianStressOperator μ p A) := by
  rw [IsSelfAdjoint, star_eq_adjoint, adjoint_newtonianStressOperator]

/-- The Newtonian stress operator is unchanged when the velocity gradient is replaced by its
adjoint: `σ(A†,p) = σ(A,p)`. -/
@[simp]
theorem newtonianStressOperator_adjoint (μ p : ℝ) (A : F →L[ℝ] F) :
    newtonianStressOperator μ p (adjoint A) = newtonianStressOperator μ p A := by
  simp [newtonianStressOperator_def, add_comm]

/-- Linearity of the stress operator in the pair `(p, A)`: additivity. -/
theorem newtonianStressOperator_add (μ p q : ℝ) (A B : F →L[ℝ] F) :
    newtonianStressOperator μ (p + q) (A + B) =
      newtonianStressOperator μ p A + newtonianStressOperator μ q B := by
  simp only [newtonianStressOperator_def, map_add, add_smul, smul_add]
  abel

/-- Linearity of the stress operator in the pair `(p, A)`: homogeneity. -/
theorem newtonianStressOperator_smul (μ c p : ℝ) (A : F →L[ℝ] F) :
    newtonianStressOperator μ (c * p) (c • A) = c • newtonianStressOperator μ p A := by
  simp only [newtonianStressOperator_def, map_smulₛₗ, conj_trivial, ← smul_add, smul_sub,
    smul_smul, mul_comm c μ]

@[simp]
theorem newtonianStressOperator_zero (μ : ℝ) :
    newtonianStressOperator μ 0 (0 : F →L[ℝ] F) = 0 := by
  simp [newtonianStressOperator_def]

/-- Shifting the pressure by a constant `c` shifts the stress operator by `-c I`. -/
theorem newtonianStressOperator_add_pressure (μ p c : ℝ) (A : F →L[ℝ] F) :
    newtonianStressOperator μ (p + c) A =
      newtonianStressOperator μ p A - c • ContinuousLinearMap.id ℝ F := by
  rw [newtonianStressOperator_def, newtonianStressOperator_def, add_smul, sub_add_eq_sub_sub]

/-- The Newtonian stress operator is covariant under a linear isometric change of frame
`A ↦ O A O⁻¹`, written `LinearIsometryEquiv.conjStarAlgEquiv`. No orientation condition is imposed
on `O`, so reflections are included. -/
theorem _root_.LinearIsometryEquiv.newtonianStressOperator_conjStarAlgEquiv {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] (O : F ≃ₗᵢ[ℝ] G) (μ p : ℝ)
    (A : F →L[ℝ] F) :
    newtonianStressOperator μ p (O.conjStarAlgEquiv A) =
      O.conjStarAlgEquiv (newtonianStressOperator μ p A) := by
  simp only [newtonianStressOperator_def, ← star_eq_adjoint, ← ContinuousLinearMap.one_def,
    map_sub, map_smul, map_add, map_star, map_one]

end CompleteSpace

section FiniteDimensional

variable [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In an orthonormal basis, the matrix of the Newtonian stress operator is the matrix Newtonian
stress `σ(M,p) = μ (M + Mᵀ) - p I` of the matrix `M` of the velocity gradient. -/
theorem toMatrix_newtonianStressOperator (b : OrthonormalBasis ι ℝ F) (μ p : ℝ)
    (A : F →L[ℝ] F) :
    LinearMap.toMatrix b.toBasis b.toBasis (newtonianStressOperator μ p A) =
      newtonianStress μ p (LinearMap.toMatrix b.toBasis b.toBasis A) := by
  have hA : LinearMap.toMatrix b.toBasis b.toBasis (adjoint A) =
      (LinearMap.toMatrix b.toBasis b.toBasis A)ᵀ := by
    rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint,
      conjTranspose_eq_transpose_of_trivial]
  simp only [newtonianStressOperator_def, newtonianStress_def, toLinearMap_sub, toLinearMap_add,
    toLinearMap_smul, coe_id, map_sub, map_add, map_smul, hA, LinearMap.toMatrix_id]

/-- The trace of the Newtonian stress operator: `tr σ(A,p) = 2μ tr A - p dim F`. -/
theorem trace_newtonianStressOperator (μ p : ℝ) (A : F →L[ℝ] F) :
    LinearMap.trace ℝ F (newtonianStressOperator μ p A) =
      2 * μ * LinearMap.trace ℝ F A - p * Module.finrank ℝ F := by
  let b := stdOrthonormalBasis ℝ F
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    toMatrix_newtonianStressOperator, trace_newtonianStress, Fintype.card_fin]

/-- The pairing identity `σ(A,p) : B = 2μ e(A) : e(B) - p tr B` for arbitrary operators `A` and
`B`, where the strain `e(A) = (A + A†) / 2` is `selfAdjointPart ℝ A`. Since `σ(A,p)` and the
strains are self-adjoint, the contraction `S : T = tr (S† T)` is the trace `tr (S T)` here. -/
theorem trace_newtonianStressOperator_comp (μ p : ℝ) (A B : F →L[ℝ] F) :
    LinearMap.trace ℝ F (newtonianStressOperator μ p A ∘L B) =
      2 * μ * LinearMap.trace ℝ F
        ((selfAdjointPart ℝ A : F →L[ℝ] F) ∘L (selfAdjointPart ℝ B : F →L[ℝ] F)) -
        p * LinearMap.trace ℝ F B := by
  -- Read both sides as matrices in an orthonormal basis, where this is the matrix pairing
  -- identity `TauCeti.Stokes.trace_transpose_newtonianStress_mul`.
  let b := stdOrthonormalBasis ℝ F
  have hstar : ∀ T : F →ₗ[ℝ] F, LinearMap.toMatrix b.toBasis b.toBasis (star T) =
      (LinearMap.toMatrix b.toBasis b.toBasis T)ᵀ := fun T ↦ by
    rw [LinearMap.star_eq_adjoint, LinearMap.toMatrix_adjoint,
      conjTranspose_eq_transpose_of_trivial]
  have hsym : ∀ T : F →L[ℝ] F,
      LinearMap.toMatrix b.toBasis b.toBasis (selfAdjointPart ℝ T : F →L[ℝ] F) =
        PDE.coefficientSymmetricPart (LinearMap.toMatrix b.toBasis b.toBasis T) := fun T ↦ by
    rw [selfAdjointPart_apply_coe, PDE.coefficientSymmetricPart_def]
    simp [hstar, invOf_eq_inv]
  simp only [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, toLinearMap_comp,
    ← Module.End.mul_eq_comp, LinearMap.toMatrix_mul, toMatrix_newtonianStressOperator, hsym]
  rw [← transpose_newtonianStress, trace_transpose_newtonianStress_mul,
    (PDE.coefficientSymmetricPart_isSymm _).eq]

end FiniteDimensional

/-! ### The stress field and the divergence of an operator field -/

section Field

variable [CompleteSpace F]

/-- The coordinate-free Newtonian stress field `σ(u,p)(x) = -p(x) I + μ (Du(x) + Du(x)†)` of a
velocity `u` and a pressure `p` with constant viscosity `μ`, where `Du(x) = fderiv ℝ u x`. -/
noncomputable def stressOperator (μ : ℝ) (u : F → F) (p : F → ℝ) (x : F) : F →L[ℝ] F :=
  newtonianStressOperator μ (p x) (fderiv ℝ u x)

theorem stressOperator_def (μ : ℝ) (u : F → F) (p : F → ℝ) (x : F) :
    stressOperator μ u p x = newtonianStressOperator μ (p x) (fderiv ℝ u x) := (rfl)

@[simp]
theorem adjoint_stressOperator (μ : ℝ) (u : F → F) (p : F → ℝ) (x : F) :
    adjoint (stressOperator μ u p x) = stressOperator μ u p x :=
  adjoint_newtonianStressOperator μ (p x) _

theorem isSelfAdjoint_stressOperator (μ : ℝ) (u : F → F) (p : F → ℝ) (x : F) :
    IsSelfAdjoint (stressOperator μ u p x) :=
  isSelfAdjoint_newtonianStressOperator μ (p x) _

/-- Velocities and pressures that agree near `x` have stress fields that agree near `x`. -/
theorem _root_.Filter.EventuallyEq.stressOperator {u v : F → F} {p q : F → ℝ} {x : F}
    (hu : u =ᶠ[𝓝 x] v) (hp : p =ᶠ[𝓝 x] q) (μ : ℝ) :
    stressOperator μ u p =ᶠ[𝓝 x] stressOperator μ v q := by
  filter_upwards [hu.eventuallyEq_nhds, hp] with y hy hpy
  rw [stressOperator_def, stressOperator_def, hy.fderiv_eq, hpy]

/-- The stress field is differentiable where the velocity is twice differentiable and the
pressure is differentiable. -/
theorem differentiableAt_stressOperator (μ : ℝ) {u : F → F} {p : F → ℝ} {x : F}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hp : DifferentiableAt ℝ p x) :
    DifferentiableAt ℝ (stressOperator μ u p) x :=
  ((hu.add hu.clm_adjoint).const_smul μ).sub (hp.smul_const (ContinuousLinearMap.id ℝ F))

/-- The stress field is `C^k` where the velocity is `C^{k+1}` and the pressure is `C^k`. -/
theorem contDiffAt_stressOperator (μ : ℝ) {k : WithTop ℕ∞} {u : F → F} {p : F → ℝ} {x : F}
    (hu : ContDiffAt ℝ (k + 1) u x) (hp : ContDiffAt ℝ k p x) :
    ContDiffAt ℝ k (stressOperator μ u p) x := by
  have hDu : ContDiffAt ℝ k (fderiv ℝ u) x := hu.fderiv_right le_rfl
  exact ((hDu.add hDu.clm_adjoint).const_smul μ).sub (hp.smul contDiffAt_const)

@[simp]
theorem stressOperator_zero (μ : ℝ) (x : F) :
    stressOperator μ (0 : F → F) (0 : F → ℝ) x = 0 := by
  simp [stressOperator_def]

/-- Linearity of the stress field in the pair `(u, p)`: additivity, at a point where both
velocities are differentiable. -/
theorem stressOperator_add (μ : ℝ) {u₁ u₂ : F → F} (p₁ p₂ : F → ℝ) {x : F}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    stressOperator μ (u₁ + u₂) (p₁ + p₂) x =
      stressOperator μ u₁ p₁ x + stressOperator μ u₂ p₂ x := by
  rw [stressOperator_def, fderiv_add hu₁ hu₂, Pi.add_apply, newtonianStressOperator_add]
  rfl

/-- Linearity of the stress field in the pair `(u, p)`: homogeneity. -/
theorem stressOperator_smul (μ c : ℝ) (u : F → F) (p : F → ℝ) (x : F) :
    stressOperator μ (c • u) (c • p) x = c • stressOperator μ u p x := by
  rw [stressOperator_def, fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    newtonianStressOperator_smul, stressOperator_def]

end Field

section Divergence

variable [FiniteDimensional ℝ F]

/-- For the stress field, `(Div σ(u,p)) · a = div (σ(u,p) a)` for every constant vector `a`, where
`Div σ = TauCeti.traceL (fderiv ℝ σ x)` is the divergence of the operator field `σ`. -/
theorem inner_traceL_fderiv_stressOperator (μ : ℝ) {u : F → F} {p : F → ℝ} {x : F}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hp : DifferentiableAt ℝ p x) (a : F) :
    ⟪traceL (fderiv ℝ (stressOperator μ u p) x), a⟫_ℝ =
      LinearMap.trace ℝ F (fderiv ℝ (fun y => stressOperator μ u p y a) x) :=
  (differentiableAt_stressOperator μ hu hp).inner_traceL_fderiv_of_isSelfAdjoint
    (Filter.Eventually.of_forall fun y => isSelfAdjoint_stressOperator μ u p y) a

/-- **Pairing identity.** The divergence of the work flux `σ(u,p) v` of the stress of `(u,p)`
against a velocity `v` is `(Div σ(u,p)) · v + 2μ e(u) : e(v) - p div v`, where
`e(u) = (Du + Du†) / 2`. The velocity `u` is twice differentiable at `x`, the pressure `p` and
the comparison velocity `v` are differentiable at `x`, and no equation is assumed. -/
theorem trace_fderiv_stressOperator_apply (μ : ℝ) {u v : F → F} {p : F → ℝ} {x : F}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hp : DifferentiableAt ℝ p x)
    (hv : DifferentiableAt ℝ v x) :
    LinearMap.trace ℝ F (fderiv ℝ (fun y => stressOperator μ u p y (v y)) x) =
      ⟪traceL (fderiv ℝ (stressOperator μ u p) x), v x⟫_ℝ +
        2 * μ * LinearMap.trace ℝ F ((selfAdjointPart ℝ (fderiv ℝ u x) : F →L[ℝ] F) ∘L
          (selfAdjointPart ℝ (fderiv ℝ v x) : F →L[ℝ] F)) -
        p x * LinearMap.trace ℝ F (fderiv ℝ v x) := by
  rw [(differentiableAt_stressOperator μ hu hp).trace_fderiv_clm_apply_of_isSelfAdjoint
    (Filter.Eventually.of_forall fun y => isSelfAdjoint_stressOperator μ u p y) hv,
    stressOperator_def, trace_newtonianStressOperator_comp, add_sub_assoc]

end Divergence

/-! ### Agreement with the coordinate formulation -/

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any basis `b`, the velocity gradient of the coordinate velocity `e ∘ u ∘ e.symm`, for the
coordinate map `e = b.equivFunL`, is the matrix of `Du`. -/
theorem velocityGradient_equivFunL_comp (b : Module.Basis ι ℝ E) (u : E → E) (y : ι → ℝ) :
    velocityGradient (b.equivFunL ∘ u ∘ b.equivFunL.symm) y =
      LinearMap.toMatrix b b (fderiv ℝ u (b.equivFunL.symm y)) := by
  ext i j
  rw [velocityGradient_apply, ← Function.comp_assoc, b.equivFunL.symm.comp_right_fderiv,
    b.equivFunL.comp_fderiv]
  simp [LinearMap.toMatrix_apply, Pi.single_apply]

/-- In any basis, the divergence of the coordinate velocity is the coordinate-free divergence
`tr Du`. -/
theorem trace_velocityGradient_equivFunL_comp (b : Module.Basis ι ℝ E) (u : E → E)
    (y : ι → ℝ) :
    (velocityGradient (b.equivFunL ∘ u ∘ b.equivFunL.symm) y).trace =
      LinearMap.trace ℝ E (fderiv ℝ u (b.equivFunL.symm y)) := by
  rw [velocityGradient_equivFunL_comp, LinearMap.trace_eq_matrix_trace ℝ b]

end Basis

variable [FiniteDimensional ℝ F]

/-- In an orthonormal basis, the coordinate stress of the coordinate velocity and pressure is the
matrix of the coordinate-free stress field. -/
theorem stress_equivFunL_comp (b : OrthonormalBasis ι ℝ F) (μ : ℝ) (u : F → F) (p : F → ℝ)
    (y : ι → ℝ) :
    stress μ (b.toBasis.equivFunL ∘ u ∘ b.toBasis.equivFunL.symm) (p ∘ b.toBasis.equivFunL.symm)
        y =
      LinearMap.toMatrix b.toBasis b.toBasis
        (stressOperator μ u p (b.toBasis.equivFunL.symm y)) := by
  rw [stress_def, velocityGradient_equivFunL_comp, stressOperator_def,
    toMatrix_newtonianStressOperator, Function.comp_apply]

/-- In an orthonormal basis, the row divergence of the matrix field of an operator field `σ`,
read in coordinates, is the coordinate vector of the divergence `TauCeti.traceL (fderiv ℝ σ x)`
of `σ`. -/
theorem stressDivergence_toMatrix_equivFunL_comp (b : OrthonormalBasis ι ℝ F)
    {σ : F → F →L[ℝ] F} {x : F} (hσ : DifferentiableAt ℝ σ x) :
    stressDivergence
        (fun y => LinearMap.toMatrix b.toBasis b.toBasis (σ (b.toBasis.equivFunL.symm y)))
        (b.toBasis.equivFunL x) =
      b.toBasis.equivFunL (traceL (fderiv ℝ σ x)) := by
  set e := b.toBasis.equivFunL
  funext i
  rw [stressDivergence_apply, traceL_apply_eq_sum _ b, Module.Basis.equivFunL_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- The `(i, j)` entry of the matrix field is `⟪bᵢ, σ(e⁻¹ y) bⱼ⟫`.
  let L : (F →L[ℝ] F) →L[ℝ] ℝ := (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ F (b j))
  have hentry : (fun y => LinearMap.toMatrix b.toBasis b.toBasis (σ (e.symm y)) i j) =
      L ∘ σ ∘ e.symm := by
    funext y
    simp [L, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
  have hσ' : DifferentiableAt ℝ σ (e.symm (e x)) := by rwa [e.symm_apply_apply]
  have hd : HasFDerivAt (L ∘ σ ∘ e.symm)
      (L.comp ((fderiv ℝ σ (e.symm (e x))).comp (e.symm : (ι → ℝ) →L[ℝ] F))) (e x) :=
    L.hasFDerivAt.comp _ (hσ'.hasFDerivAt.comp _ e.symm.hasFDerivAt)
  rw [hentry, hd.fderiv, e.symm_apply_apply]
  simp [L, e, Pi.single_apply]

/-- In an orthonormal basis, at a point `x` where `Du` and `p` are differentiable, the row
divergence of the coordinate stress is the coordinate vector of the divergence of the
coordinate-free stress, `Div σ(u,p)`. -/
theorem stressDivergence_stress_equivFunL_comp (b : OrthonormalBasis ι ℝ F) (μ : ℝ)
    {u : F → F} {p : F → ℝ} {x : F} (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hp : DifferentiableAt ℝ p x) :
    stressDivergence
        (stress μ (b.toBasis.equivFunL ∘ u ∘ b.toBasis.equivFunL.symm)
          (p ∘ b.toBasis.equivFunL.symm))
        (b.toBasis.equivFunL x) =
      b.toBasis.equivFunL (traceL (fderiv ℝ (stressOperator μ u p) x)) := by
  rw [← stressDivergence_toMatrix_equivFunL_comp b (differentiableAt_stressOperator μ hu hp)]
  congr 1
  funext y
  exact stress_equivFunL_comp b μ u p y

/-- **Agreement of the coordinate and coordinate-free Stokes equations.** For a velocity `u` whose
derivative `Du` is differentiable at `x` and a pressure `p` differentiable at `x`, in every
orthonormal basis the coordinate velocity, pressure and force solve the pointwise Stokes equations
at the coordinates of `x` exactly when `Div σ(u,p) + f = 0` and `div u = 0` hold at `x`. -/
theorem isStokesSolutionAt_equivFunL_comp_iff (b : OrthonormalBasis ι ℝ F) {μ : ℝ}
    {u f : F → F} {p : F → ℝ} {x : F} (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hp : DifferentiableAt ℝ p x) :
    IsStokesSolutionAt μ (b.toBasis.equivFunL ∘ u ∘ b.toBasis.equivFunL.symm)
        (p ∘ b.toBasis.equivFunL.symm) (b.toBasis.equivFunL ∘ f ∘ b.toBasis.equivFunL.symm)
        (b.toBasis.equivFunL x) ↔
      traceL (fderiv ℝ (stressOperator μ u p) x) + f x = 0 ∧
        LinearMap.trace ℝ F (fderiv ℝ u x) = 0 := by
  let e := b.toBasis.equivFunL
  have hmom : stressDivergence (stress μ (e ∘ u ∘ e.symm) (p ∘ e.symm)) (e x) +
      (e ∘ f ∘ e.symm) (e x) = e (traceL (fderiv ℝ (stressOperator μ u p) x) + f x) := by
    rw [stressDivergence_stress_equivFunL_comp b μ hu hp, map_add, Function.comp_apply,
      Function.comp_apply, e.symm_apply_apply]
  have hdiv := trace_velocityGradient_equivFunL_comp b.toBasis u (e x)
  rw [e.symm_apply_apply] at hdiv
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨e.injective (by rw [← hmom, h₁, map_zero]), hdiv ▸ h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by rw [hmom, h₁, map_zero], hdiv ▸ h₂⟩

end Coordinates

end TauCeti.Stokes
