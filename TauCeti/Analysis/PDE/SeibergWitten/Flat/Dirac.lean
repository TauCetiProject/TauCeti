/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
public import TauCeti.LinearAlgebra.CliffordAlgebra.Module.Pairing
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic

/-!
# The flat Dirac operator

Let `V` be a finite-dimensional real inner product space and `W` a Hermitian Clifford module,
`c(v) = ρ (ι Q v)`. Given a real one-form `b` on `V` (representing the imaginary connection form
`a = i b` of a line) and a spinor field `ψ : V → W`, this file defines the **flat Dirac operator**
`D ψ = ∑ₖ c(eₖ) ∇_{eₖ} ψ` (`flatDirac`) as the metric trace of the Clifford pairing
`(v, w) ↦ c(v) ∇_w ψ` (`flatDirac_def`, `flatDirac_eq_sum`), together with
`covariantDeriv_smul_const`, linearity and connection-shift identities, and the norm and local
Lipschitz bounds for `i c(b) φ`.

## Main definitions

* `TauCeti.SeibergWitten.flatDirac`: the flat Dirac operator `D ψ = ∑ₖ c(eₖ) ∇_{eₖ} ψ`.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace

section CovariantDeriv
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℂ W] {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V}
/-- The covariant derivative of `α u₀` for a constant spinor `u₀` is `(∇_a α) u₀`. -/
theorem covariantDeriv_smul_const {α : V → ℂ} (hα : DifferentiableAt ℝ α x) (u₀ : W) (v : V) :
    covariantDeriv b (fun y ↦ α y • u₀) x v = covariantDeriv b α x v • u₀ := by
  rw [covariantDeriv_apply, fderiv_smul_const hα, covariantDeriv_apply]
  simp only [ContinuousLinearMap.smulRight_apply, add_smul, smul_assoc]
end CovariantDeriv

section Dirac
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : QuadraticForm ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W) {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ψ : V → W} {x : V}
/-- The **flat Dirac operator** `D ψ = ∑ₖ c(eₖ) ∇_{eₖ} ψ` of the connection `d + i b`, defined
without a basis as the metric contraction of `(v, w) ↦ c(v) ∇_w ψ`. -/
def flatDirac (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V → W) (x : V) : W :=
  LinearMap.BilinMap.metricTrace (ρ.cliffordPairing (covariantDeriv b ψ x).toLinearMap)
/-- The flat Dirac operator is the metric trace of `(v, w) ↦ c(v) ∇_w ψ`. -/
theorem flatDirac_def (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V → W) (x : V) :
    flatDirac ρ b ψ x =
      LinearMap.BilinMap.metricTrace (ρ.cliffordPairing (covariantDeriv b ψ x).toLinearMap) := (rfl)
/-- The flat Dirac operator in an orthonormal basis: `D ψ = ∑ₖ c(eₖ) ∇_{eₖ} ψ`. -/
theorem flatDirac_eq_sum {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V)
    (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V → W) (x : V) :
    flatDirac ρ b ψ x = ∑ k, ρ (ι Q (e k)) (covariantDeriv b ψ x (e k)) := by
  rw [flatDirac_def, LinearMap.BilinMap.metricTrace_eq_sum _ e]
  simp only [AlgHom.cliffordPairing_apply, ContinuousLinearMap.coe_coe]
/-- The flat Dirac operator of `α u₀` for a constant spinor `u₀`:
`D (α u₀) = ∑ₖ (∇_a α)(eₖ) c(eₖ) u₀`. -/
theorem flatDirac_smul_const {α : V → ℂ} (hα : DifferentiableAt ℝ α x) (u₀ : W) {κ : Type*}
    [Fintype κ] (e : OrthonormalBasis κ ℝ V) :
    flatDirac ρ b (fun y ↦ α y • u₀) x = ∑ k, covariantDeriv b α x (e k) • ρ (ι Q (e k)) u₀ := by
  simp [flatDirac_eq_sum ρ e, covariantDeriv_smul_const hα]
/-- **The flat Dirac operator is affine in the connection**: changing `b` by `b'` adds `i c(b') ψ`,
the flat Dirac operator of the constant field `ψ x` for `b'`. -/
theorem flatDirac_add_connection (b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V → W) (x : V) :
    flatDirac ρ (b + b') ψ x = flatDirac ρ b ψ x + flatDirac ρ b' (fun _ ↦ ψ x) x := by
  simp only [flatDirac_eq_sum ρ (stdOrthonormalBasis ℝ V), covariantDeriv_apply, fderiv_fun_const,
    Pi.zero_apply, zero_apply, zero_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    add_smul, map_add, Finset.sum_add_distrib, add_assoc]
/-- The flat Dirac operator is additive in fields differentiable at the point. -/
theorem flatDirac_add {ζ : V → W} (hψ : DifferentiableAt ℝ ψ x) (hζ : DifferentiableAt ℝ ζ x) :
    flatDirac ρ b (ψ + ζ) x = flatDirac ρ b ψ x + flatDirac ρ b ζ x := by
  simp only [flatDirac_eq_sum ρ (stdOrthonormalBasis ℝ V), covariantDeriv_apply, fderiv_add hψ hζ,
    add_apply, Pi.add_apply, smul_add, map_add, Finset.sum_add_distrib]; abel
/-- The flat Dirac operator is complex-linear in the field. -/
theorem flatDirac_smul (c : ℂ) : flatDirac ρ b (c • ψ) x = c • flatDirac ρ b ψ x := by
  simp only [flatDirac_eq_sum ρ (stdOrthonormalBasis ℝ V), covariantDeriv_apply,
    fderiv_const_smul_field, smul_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← LinearMap.map_smul, smul_add, smul_comm c (b x _), smul_comm c I]
/-- `i c(b) φ`, the flat Dirac operator of a constant field, is linear in `b`. -/
theorem flatDirac_smul_connection_const (c : ℝ) (φ : W) :
    flatDirac ρ (c • b) (fun _ ↦ φ) x = c • flatDirac ρ b (fun _ ↦ φ) x := by
  simp only [flatDirac_eq_sum ρ (stdOrthonormalBasis ℝ V), covariantDeriv_apply, fderiv_fun_const,
    Pi.zero_apply, zero_apply, zero_add, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, mul_smul, Finset.smul_sum, LinearMap.map_smul_of_tower]
/-- **Clifford multiplication by a connection form**: `flatDirac ρ b (fun _ ↦ φ) x = i c(v) φ`
where `v` is dual to `b x`. -/
theorem flatDirac_const_eq_smul_ι (φ : W) :
    flatDirac ρ b (fun _ ↦ φ) x = I • ρ (ι Q ((InnerProductSpace.toDual ℝ V).symm
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
        (0 : Fin 1)).symm (b x)))) φ := by
  set v := (InnerProductSpace.toDual ℝ V).symm
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).symm
      (b x))
  have hv (w : V) : b x (fun _ ↦ w) = ⟪v, w⟫ := by simp [v, InnerProductSpace.toDual_symm_apply]
  let e := stdOrthonormalBasis ℝ V
  rw [flatDirac_eq_sum ρ e]; conv_rhs => rw [← e.sum_repr' v]
  simp [covariantDeriv_apply, hv, map_sum, Finset.smul_sum, real_inner_comm,
    LinearMap.map_smul_of_tower, smul_comm I]
variable [FiniteDimensional ℂ W]
/-- **Norm of Clifford multiplication by a connection form**: `‖i c(b) φ‖ = ‖b x‖ * ‖φ‖`. -/
theorem norm_flatDirac_const (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (φ : W) :
    ‖flatDirac ρ b (fun _ ↦ φ) x‖ = ‖b x‖ * ‖φ‖ := by
  rw [flatDirac_const_eq_smul_ι, norm_smul, norm_I, one_mul, CliffordAlgebra.norm_map_ι_apply hQ hρ,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
/-- **Local Lipschitz bound for `i c(b) φ`**:
`‖i c(b₁) φ₁ - i c(b₂) φ₂‖ ≤ ‖b₁ - b₂‖ ‖φ₁‖ + ‖b₂‖ ‖φ₁ - φ₂‖`. -/
theorem norm_flatDirac_const_sub_flatDirac_const_le (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (φ₁ φ₂ : W) :
    ‖flatDirac ρ b₁ (fun _ ↦ φ₁) x - flatDirac ρ b₂ (fun _ ↦ φ₂) x‖ ≤
      ‖b₁ x - b₂ x‖ * ‖φ₁‖ + ‖b₂ x‖ * ‖φ₁ - φ₂‖ := by
  have hb : flatDirac ρ b₁ (fun _ ↦ φ₁) x =
      flatDirac ρ b₂ (fun _ ↦ φ₁) x + flatDirac ρ (b₁ - b₂) (fun _ ↦ φ₁) x := by
    rw [← flatDirac_add_connection, add_sub_cancel]
  have hφ : flatDirac ρ b₂ (fun _ ↦ φ₁) x =
      flatDirac ρ b₂ (fun _ ↦ φ₂) x + flatDirac ρ b₂ (fun _ ↦ φ₁ - φ₂) x := by
    rw [← flatDirac_add ρ (differentiableAt_const _) (differentiableAt_const _)]; congr 1; ext; simp
  rw [hb, hφ, add_sub_right_comm, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_flatDirac_const ρ hQ hρ, norm_flatDirac_const ρ hQ hρ, Pi.sub_apply]; linarith
end Dirac
end TauCeti.SeibergWitten
