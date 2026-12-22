/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Prod

/-!
# The chiral pieces of the Dirac operator of a direct sum

Let `V₁` and `V₂` be vector bundles over a Riemannian manifold `M`, with connections `∇¹` and `∇²`,
and let `c` be a Clifford multiplication on the direct sum `V₁ ⊕ V₂ = V₁ ×ᵇ V₂` which exchanges the
summands,

`c(v) (s₁, s₂) = (c₁(v) s₂, c₂(v) s₁)`,  `c₁(v) : V₂ → V₁`,  `c₂(v) : V₁ → V₂`.

This is the situation of the spinor bundle `W = W⁺ ⊕ W⁻` of an even-dimensional manifold, on which
Clifford multiplication by a vector exchanges the half-spinor bundles. The Dirac operator `D` of the
direct-sum connection `∇¹ ⊕ ∇²` (`CovariantDerivative.prod`) and of `c` then has the block form

`D = [[0, D⁻], [D⁺, 0]]`,  that is  `D (σ₁, σ₂) = (D⁻ σ₂, D⁺ σ₁)`

(`CovariantDerivative.diracOperator_prod_apply`), with the **chiral pieces**

`D⁺ σ₁ = ∑ᵢ c₂(eᵢ) ∇¹_{eᵢ} σ₁` from `V₁` to `V₂`  and  `D⁻ σ₂ = ∑ᵢ c₁(eᵢ) ∇²_{eᵢ} σ₂` from `V₂`
to `V₁`,

the Dirac operators of `(∇¹, c₂)` and of `(∇², c₁)` (`CovariantDerivative.diracOperator` with a
multiplication between two bundles). In particular `D` sends sections of `V₁` to sections of `V₂`,
`D (σ₁, 0) = (0, D⁺ σ₁)`, and sections of `V₂` to sections of `V₁`, `D (0, σ₂) = (D⁻ σ₂, 0)`
(`CovariantDerivative.diracOperator_prod_apply_mk_zero`,
`CovariantDerivative.diracOperator_prod_apply_zero_mk`), and its square is block diagonal,

`D² (σ₁, σ₂) = (D⁻ D⁺ σ₁, D⁺ D⁻ σ₂)`

(`CovariantDerivative.diracOperator_diracOperator_prod_apply`). For the spinor bundle of a `Spinᶜ`
structure on a four-manifold, `D⁺` is the Dirac operator `D_A : Γ(W⁺) → Γ(W⁻)` of the
Seiberg–Witten equations, and `D⁻ D⁺` is the operator of its Weitzenböck formula.

The first-order calculus of `CovariantDerivative.diracOperator` applies to the chiral pieces
directly: for instance the Leibniz rule `D⁺ (f σ) = f D⁺ σ + c₂(grad f) σ`
(`CovariantDerivative.diracOperator_smul`), so the principal symbol of `D⁺` at `ξ` is `c₂(ξ♯)`, and
its ellipticity under the Clifford relation `c₁(v) c₂(v) = -⟪v, v⟫`, which is the first component
of the Clifford relation `c(v) c(v) = -⟪v, v⟫` of `c` on the direct sum
(`CovariantDerivative.eq_zero_of_diracOperator_smul_sub_eq_zero` with `c' = c₁ x`). When `V₁` and
`V₂` are Riemannian, `c₁(v)` is minus the adjoint of `c₂(v)` and the connections are metric and
compatible with `c` and the Levi-Civita connection, `D⁻` is a formal adjoint of `D⁺`,
`∫ ⟪D⁺ σ₁, σ₂⟫ dV = ∫ ⟪σ₁, D⁻ σ₂⟫ dV` for smooth sections one of which has compact support
(`CovariantDerivative.IsMetricCompatible.integral_inner_diracOperator_left_eq_right` in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.DifferentialOperator`).

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles and their gradings).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂]
  {cov₁ : CovariantDerivative I F₁ V₁} {cov₂ : CovariantDerivative I F₂ V₂}
  {c : Π x : M, TangentSpace I x →L[ℝ] V₁ x × V₂ x →L[ℝ] V₁ x × V₂ x}
  {c₁ : Π x : M, TangentSpace I x →L[ℝ] V₂ x →L[ℝ] V₁ x}
  {c₂ : Π x : M, TangentSpace I x →L[ℝ] V₁ x →L[ℝ] V₂ x}

/-- **The block form of the Dirac operator of a direct sum.** If the Clifford multiplication of
`V₁ ⊕ V₂` exchanges the summands, `c(v) (s₁, s₂) = (c₁(v) s₂, c₂(v) s₁)`, then the Dirac operator
of `∇¹ ⊕ ∇²` and `c` is `D (σ₁, σ₂) = (D⁻ σ₂, D⁺ σ₁)`, where `D⁺` is the Dirac operator of
`(∇¹, c₂)` from `V₁` to `V₂` and `D⁻` that of `(∇², c₁)` from `V₂` to `V₁`. -/
theorem diracOperator_prod_apply (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1))
    (σ : Π x, V₁ x × V₂ x) (x : M) :
    (cov₁.prod cov₂).diracOperator c σ x =
      (cov₂.diracOperator c₁ (fun y ↦ (σ y).2) x, cov₁.diracOperator c₂ (fun y ↦ (σ y).1) x) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [diracOperator_eq_sum _ _ _ x b, diracOperator_eq_sum _ _ _ x b,
    diracOperator_eq_sum _ _ _ x b]
  simp only [hc, prod_apply]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- **The Dirac operator of a direct sum sends `V₁` to `V₂`.** Under the hypotheses of
`CovariantDerivative.diracOperator_prod_apply`, `D (σ₁, 0) = (0, D⁺ σ₁)`. -/
theorem diracOperator_prod_apply_mk_zero [VectorBundle ℝ F₂ V₂]
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1)) (σ₁ : Π x, V₁ x) (x : M) :
    (cov₁.prod cov₂).diracOperator c (fun y ↦ (σ₁ y, 0)) x = (0, cov₁.diracOperator c₂ σ₁ x) := by
  rw [diracOperator_prod_apply hc]
  exact Prod.ext (cov₂.diracOperator_zero c₁ x) rfl

/-- **The Dirac operator of a direct sum sends `V₂` to `V₁`.** Under the hypotheses of
`CovariantDerivative.diracOperator_prod_apply`, `D (0, σ₂) = (D⁻ σ₂, 0)`. -/
theorem diracOperator_prod_apply_zero_mk [VectorBundle ℝ F₁ V₁]
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1)) (σ₂ : Π x, V₂ x) (x : M) :
    (cov₁.prod cov₂).diracOperator c (fun y ↦ (0, σ₂ y)) x = (cov₂.diracOperator c₁ σ₂ x, 0) := by
  rw [diracOperator_prod_apply hc]
  exact Prod.ext rfl (cov₁.diracOperator_zero c₂ x)

/-- **The square of the Dirac operator of a direct sum is block diagonal.** Under the hypotheses
of `CovariantDerivative.diracOperator_prod_apply`, `D² (σ₁, σ₂) = (D⁻ D⁺ σ₁, D⁺ D⁻ σ₂)`. -/
theorem diracOperator_diracOperator_prod_apply
    (hc : ∀ x v s, c x v s = (c₁ x v s.2, c₂ x v s.1)) (σ : Π x, V₁ x × V₂ x) (x : M) :
    (cov₁.prod cov₂).diracOperator c ((cov₁.prod cov₂).diracOperator c σ) x =
      (cov₂.diracOperator c₁ (cov₁.diracOperator c₂ (fun y ↦ (σ y).1)) x,
        cov₁.diracOperator c₂ (cov₂.diracOperator c₁ (fun y ↦ (σ y).2)) x) := by
  simp only [diracOperator_prod_apply hc]

end CovariantDerivative
