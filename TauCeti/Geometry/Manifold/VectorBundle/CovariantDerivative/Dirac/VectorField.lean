/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Square
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis

/-!
# The Dirac operator and Clifford multiplication by a vector field

Let `V` be a vector bundle over a Riemannian manifold `M` with a Clifford multiplication
`c x : T_x M → End (V x)`, a connection `∇` on `V` compatible with `c` and a connection `∇ᵀ` on the
tangent bundle, and Dirac operator `D σ = ∑ᵢ c(eᵢ) ∇_{eᵢ} σ`
(`CovariantDerivative.diracOperator`). For a vector field `Y` and a section `σ` this file computes

`D (c(Y) σ) = -c(Y) D σ - 2 ∇_Y σ - (∑ᵢ ⟪∇ᵀ_{eᵢ} Y, eᵢ⟫) σ`
`    + (1 / 2) ∑ᵢ ∑ⱼ (⟪∇ᵀ_{eᵢ} Y, eⱼ⟫ - ⟪∇ᵀ_{eⱼ} Y, eᵢ⟫) c(eᵢ) c(eⱼ) σ`

(`CovariantDerivative.IsCliffordCompatibleAt.diracOperator_clifford_eq`). For the Levi-Civita
connection the third term is minus the divergence of `Y` times `σ`, and the last one is Clifford
multiplication by the exterior derivative of the metric dual of `Y`. So `D` anticommutes with `c(Y)`
up to a derivative along `Y`, and the zeroth-order terms are those of `(d + d*) Y♭`. The Leibniz
form below, `CovariantDerivative.IsCliffordCompatibleAt.diracOperator_clifford_eq_add_sum`, is the
case `A(v) = c(∇ᵀ_v Y) σ` of `CovariantDerivative.diracOperator_clifford_eq_add_sum`, whose case
`A = 0` is `CovariantDerivative.diracOperator_clifford_eq`.

The identity is what makes the first-order cross terms cancel in the linearization of the
Seiberg–Witten equations at a configuration with nonzero spinor.

## Main results

* `CovariantDerivative.IsCliffordCompatibleAt.diracOperator_clifford_eq_add_sum`: the Leibniz form
  `D (c(Y) σ) = -c(Y) D σ - 2 ∇_Y σ + ∑ᵢ c(eᵢ) c(∇ᵀ_{eᵢ} Y) σ`.
* `CovariantDerivative.IsCliffordCompatibleAt.diracOperator_clifford_eq`: the identity above.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles and the operator `d + d*`).
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {cov : _root_.CovariantDerivative I F V}
  {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x}
  {Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x} {x : M}

/-- **The Dirac operator of `c(Y) σ`, in Leibniz form.** Let `∇` be Clifford compatible at `x` with
`c` and a connection `∇ᵀ` on the tangent bundle, and let `c` satisfy the Clifford relation
`c(u) c(Y) + c(Y) c(u) = -2 ⟪u, Y⟫` with `Y` at `x`. For a vector field `Y` and a section `σ`
differentiable at `x`, and every orthonormal basis `eᵢ` of the tangent space,

`D (c(Y) σ) = -c(Y) D σ - 2 ∇_Y σ + ∑ᵢ c(eᵢ) c(∇ᵀ_{eᵢ} Y) σ`. -/
theorem IsCliffordCompatibleAt.diracOperator_clifford_eq_add_sum
    (hcomp : cov.IsCliffordCompatibleAt covT c x)
    (hc : ∀ u s, c x u (c x (Y x) s) + c x (Y x) (c x u s) = -(2 * ⟪u, Y x⟫) • s)
    (hY : MDiffAt (T% Y) x) (hσ : MDiffAt (T% σ) x) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.diracOperator c (fun y ↦ c y (Y y) (σ y)) x =
      -c x (Y x) (cov.diracOperator c σ x) - (2 : ℝ) • cov σ x (Y x) +
        ∑ i, c x (e i) (c x (covT Y x (e i)) (σ x)) :=
  cov.diracOperator_clifford_eq_add_sum c Y hc
    (LinearMap.toContinuousLinearMap
      { toFun v := c x (covT Y x v) (σ x)
        map_add' v w := by simp only [map_add, add_apply]
        map_smul' a v := by simp only [map_smul, smul_apply, RingHom.id_apply] })
    (ContinuousLinearMap.ext fun v ↦ hcomp.leibniz hY hσ v) e

/-- **The Dirac operator of `c(Y) σ`.** Let `∇` be Clifford compatible at `x` with `c` and a
connection `∇ᵀ` on the tangent bundle, and let `c` satisfy the Clifford relation
`c(u) c(w) + c(w) c(u) = -2 ⟪u, w⟫` for all tangent vectors `u` and `w` at `x`. For a vector field
`Y` and a section `σ` differentiable at `x`, and every orthonormal basis `eᵢ` of the tangent space,

`D (c(Y) σ) = -c(Y) D σ - 2 ∇_Y σ - (∑ᵢ ⟪∇ᵀ_{eᵢ} Y, eᵢ⟫) σ`
`    + (1 / 2) ∑ᵢ ∑ⱼ (⟪∇ᵀ_{eᵢ} Y, eⱼ⟫ - ⟪∇ᵀ_{eⱼ} Y, eᵢ⟫) c(eᵢ) c(eⱼ) σ`

at `x`: the trace of `∇ᵀY` acts by a scalar and its alternation by Clifford multiplication. -/
theorem IsCliffordCompatibleAt.diracOperator_clifford_eq
    (hcomp : cov.IsCliffordCompatibleAt covT c x)
    (hc : ∀ u w s, c x u (c x w s) + c x w (c x u s) = -(2 * ⟪u, w⟫) • s)
    (hY : MDiffAt (T% Y) x) (hσ : MDiffAt (T% σ) x) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.diracOperator c (fun y ↦ c y (Y y) (σ y)) x =
      -c x (Y x) (cov.diracOperator c σ x) - (2 : ℝ) • cov σ x (Y x) -
        (∑ i, ⟪covT Y x (e i), e i⟫) • σ x +
          (2 : ℝ)⁻¹ • ∑ i, ∑ j, (⟪covT Y x (e i), e j⟫ - ⟪covT Y x (e j), e i⟫) •
            c x (e i) (c x (e j) (σ x)) := by
  classical
  -- Expand `∇ᵀ_{eᵢ} Y` in the basis; the Clifford relation splits off the trace.
  have h := TauCeti.two_nsmul_sum_sum_apply_apply_eq (fun i ↦ c x (e i))
    (fun i j s ↦ by
      rw [hc, e.inner_eq_ite]
      split_ifs <;> module)
    (fun i j ↦ ⟪covT Y x (e i), e j⟫ • σ x)
  have hexp (i : ι) : c x (e i) (c x (covT Y x (e i)) (σ x)) =
      ∑ j, c x (e i) (c x (e j) (⟪covT Y x (e i), e j⟫ • σ x)) := by
    conv_lhs => rw [← e.sum_repr' (covT Y x (e i))]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, real_inner_comm]
  rw [hcomp.diracOperator_clifford_eq_add_sum (fun u s ↦ hc u (Y x) s) hY hσ e]
  simp only [hexp]
  simp only [← sub_smul, map_smul, ← Finset.sum_smul] at h ⊢
  linear_combination (norm := module) (2⁻¹ : ℝ) • h

end CovariantDerivative
