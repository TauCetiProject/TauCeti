/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.InnerProductSpace.Variational.FormKernel
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Checks for compact form pairs and the restricted Euler–Lagrange equation

* **Non-examples of compact form pairs.** The identity of `ℓ²(ℕ, 𝕜)` is not compact
  (`TauCeti.EulerLagrangeExamples.not_isCompactOperator_id`), the zero map into a nontrivial space
  does not have dense range (`TauCeti.EulerLagrangeExamples.not_denseRange_zero`), and neither
  does the inclusion `a ↦ a e₀` of the first coordinate line into `ℓ²`
  (`TauCeti.EulerLagrangeExamples.not_denseRange_lineInclusion`).
* **The pair `(id, diag(1, 2))` on `𝕜²`**, with energy `q(u) = |u₀|² + 2 |u₁|²`. On the unit sphere
  `S_H` the minimum `1` is attained at `e₀`
  (`TauCeti.EulerLagrangeExamples.isMinOn_energy_diagOneTwoPair`), which satisfies the
  Euler–Lagrange equation `a(e₀, v) = q(e₀) ⟪e₀, v⟫` for every `v`
  (`TauCeti.EulerLagrangeExamples.form_e_zero_diagOneTwoPair`). The unit vector
  `u = (1, 1)/√2` has `q(u) = 3/2`, is not a minimizer, and fails the equation at `e₁`:
  `a(u, e₁) = 2/√2 ≠ (3/2) ⟪u, e₁⟫ = 3/(2√2)`
  (`TauCeti.EulerLagrangeExamples.form_u_e_one_ne_diagOneTwoPair`).
-/

public section

noncomputable section

open RCLike ComplexConjugate
open scoped lp InnerProductSpace

namespace TauCeti.EulerLagrangeExamples

open FormKernelExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Non-examples -/

/-- The identity of `ℓ²(ℕ, 𝕜)` is not a compact operator, since `ℓ²(ℕ, 𝕜)` is infinite
dimensional. -/
theorem not_isCompactOperator_id : ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 ℓ^2(ℕ, 𝕜)) :=
  fun h ↦ (HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 ℓ^2(ℕ, 𝕜))
    ).infinite_iff_not_finiteDimensional.1 inferInstance (.of_isCompactOperator_id h)

/-- The zero map into a nontrivial space does not have dense range. -/
theorem not_denseRange_zero {V H : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] [Nontrivial H] :
    ¬ DenseRange (0 : V →L[𝕜] H) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hrange : Set.range (0 : V →L[𝕜] H) = {0} := by
    ext y
    simp
  have hx' := h x
  rw [hrange, closure_singleton] at hx'
  exact hx hx'

/-- The inclusion `a ↦ a e₀` of the first coordinate line into `ℓ²(ℕ, 𝕜)`. -/
def lineInclusion : 𝕜 →L[𝕜] ℓ^2(ℕ, 𝕜) :=
  (ContinuousLinearMap.id 𝕜 𝕜).smulRight (lp.single 2 0 1)

@[simp]
theorem lineInclusion_apply (a : 𝕜) : lineInclusion a = a • lp.single 2 0 (1 : 𝕜) := (rfl)

/-- The inclusion of the first coordinate line into `ℓ²` does not have dense range: its range is
a closed line missing `e₁`. -/
theorem not_denseRange_lineInclusion : ¬ DenseRange (lineInclusion (𝕜 := 𝕜)) := by
  intro h
  have hclosed : IsClosed (LinearMap.range (lineInclusion (𝕜 := 𝕜) : 𝕜 →ₗ[𝕜] ℓ^2(ℕ, 𝕜)) :
      Set ℓ^2(ℕ, 𝕜)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hmem : lp.single 2 1 (1 : 𝕜) ∈ closure (LinearMap.range
      (lineInclusion (𝕜 := 𝕜) : 𝕜 →ₗ[𝕜] ℓ^2(ℕ, 𝕜)) : Set ℓ^2(ℕ, 𝕜)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact h _
  rw [hclosed.closure_eq] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h1 := congrArg (fun f : ℓ^2(ℕ, 𝕜) ↦ f 1) ha
  simp at h1

/-! ### The pair `(id, diag(1, 2))` on `𝕜²` -/

/-- The form `a(u, v) = ⟪u, diag(1, 2) v⟫ = conj(u₀) v₀ + 2 conj(u₁) v₁` on `𝕜²`. -/
def diagOneTwoForm : EuclideanSpace 𝕜 (Fin 2) →L⋆[𝕜] EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜 :=
  ContinuousLinearMap.toSesqForm (Matrix.toEuclideanCLM (𝕜 := 𝕜) (Matrix.diagonal ![1, 2]))

/-- The values of the form `diag(1, 2)`. -/
@[simp]
theorem diagOneTwoForm_apply (u v : EuclideanSpace 𝕜 (Fin 2)) :
    diagOneTwoForm u v = conj (u 0) * v 0 + 2 * (conj (u 1) * v 1) := by
  simp [diagOneTwoForm, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal, mul_comm]
  ring

/-- The quadratic form of `diag(1, 2)` is `|u₀|² + 2 |u₁|²`. -/
theorem re_diagOneTwoForm_self (u : EuclideanSpace 𝕜 (Fin 2)) :
    re (diagOneTwoForm u u) = ‖u 0‖ ^ 2 + 2 * ‖u 1‖ ^ 2 := by
  simp only [diagOneTwoForm_apply, RCLike.conj_mul]
  norm_cast

/-- The compact form pair `(id, diag(1, 2))` on `𝕜²`, with shift `ω = 0`. -/
def diagOneTwoPair : CompactFormPair 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) :=
  idPair diagOneTwoForm
    (fun u v ↦ by simp only [diagOneTwoForm_apply]; simp [mul_comm]) 0 fun u ↦ by
      rw [re_diagOneTwoForm_self, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖]

/-- The energy of `diag(1, 2)` is `|u₀|² + 2 |u₁|²`. -/
theorem energy_diagOneTwoPair (u : EuclideanSpace 𝕜 (Fin 2)) :
    diagOneTwoPair.energy u = ‖u 0‖ ^ 2 + 2 * ‖u 1‖ ^ 2 := by
  rw [CompactFormPair.energy_def, diagOneTwoPair, idPair_form, re_diagOneTwoForm_self]

/-- The coordinate vector `e₀` of `𝕜²`. -/
abbrev e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1

/-- The coordinate vector `e₁` of `𝕜²`. -/
abbrev e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1

/-- `e₀` lies on the unit sphere `S_H`. -/
theorem e_zero_mem_unitConstraint : (e₀ : EuclideanSpace 𝕜 (Fin 2)) ∈
    (diagOneTwoPair (𝕜 := 𝕜)).unitConstraint ⊤ := by
  simp [diagOneTwoPair]

/-- **`e₀` minimizes the energy on `S_H`**: `q(u) = |u₀|² + 2 |u₁|² ≥ ‖u‖² = 1 = q(e₀)`. -/
theorem isMinOn_energy_diagOneTwoPair :
    IsMinOn (diagOneTwoPair (𝕜 := 𝕜)).energy ((diagOneTwoPair (𝕜 := 𝕜)).unitConstraint ⊤) e₀ := by
  intro u hu
  have h1 := (CompactFormPair.mem_unitConstraint.1 hu).2
  simp only [diagOneTwoPair, idPair_inclusion, ContinuousLinearMap.id_apply] at h1
  have hn := EuclideanSpace.norm_sq_eq u
  rw [Fin.sum_univ_two, h1] at hn
  simp only [Set.mem_ofPred_eq, energy_diagOneTwoPair]
  simp
  nlinarith [sq_nonneg ‖u 1‖]

/-- **The Euler–Lagrange equation at `e₀`**: `a(e₀, v) = q(e₀) ⟪e₀, v⟫` for every `v`, including
the phase-rotated test vectors `I v` used over `ℂ`. -/
theorem form_e_zero_diagOneTwoPair (v : EuclideanSpace 𝕜 (Fin 2)) :
    diagOneTwoPair.form e₀ v = ((diagOneTwoPair (𝕜 := 𝕜)).energy e₀ : 𝕜) *
      ⟪diagOneTwoPair.inclusion e₀, diagOneTwoPair.inclusion v⟫_𝕜 :=
  diagOneTwoPair.form_apply_eq_mul_inner_of_isMinOn e_zero_mem_unitConstraint
    isMinOn_energy_diagOneTwoPair Submodule.mem_top

/-- The unit vector `u = (1, 1)/√2`. -/
def u : EuclideanSpace 𝕜 (Fin 2) :=
  !₂[((Real.sqrt 2)⁻¹ : ℝ), ((Real.sqrt 2)⁻¹ : ℝ)]

/-- `‖(1/√2)‖² = 1/2`. -/
private theorem norm_inv_sqrt_two_sq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : 𝕜)‖ ^ 2 = 1 / 2 := by
  rw [RCLike.norm_ofReal, sq_abs, inv_pow, Real.sq_sqrt zero_le_two, one_div]

/-- `u = (1, 1)/√2` has energy `q(u) = 3/2`. -/
theorem energy_u : (diagOneTwoPair (𝕜 := 𝕜)).energy u = 3 / 2 := by
  rw [energy_diagOneTwoPair]
  simp only [u, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [norm_inv_sqrt_two_sq]
  norm_num

/-- `u = (1, 1)/√2` lies on the unit sphere `S_H`. -/
theorem u_mem_unitConstraint : (u : EuclideanSpace 𝕜 (Fin 2)) ∈
    (diagOneTwoPair (𝕜 := 𝕜)).unitConstraint ⊤ := by
  refine CompactFormPair.mem_unitConstraint.2 ⟨Submodule.mem_top, ?_⟩
  simp only [diagOneTwoPair, idPair_inclusion, ContinuousLinearMap.id_apply]
  have h2 : ‖(u : EuclideanSpace 𝕜 (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [u, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [norm_inv_sqrt_two_sq]
    norm_num
  have h0 := norm_nonneg (u : EuclideanSpace 𝕜 (Fin 2))
  exact le_antisymm (by nlinarith) (by nlinarith)

/-- `u = (1, 1)/√2` does not minimize the energy on `S_H`: `q(e₀) = 1 < 3/2 = q(u)`. -/
theorem not_isMinOn_energy_u :
    ¬ IsMinOn (diagOneTwoPair (𝕜 := 𝕜)).energy ((diagOneTwoPair (𝕜 := 𝕜)).unitConstraint ⊤) u := by
  intro h
  have h1 : (diagOneTwoPair (𝕜 := 𝕜)).energy u ≤ (diagOneTwoPair (𝕜 := 𝕜)).energy e₀ :=
    h e_zero_mem_unitConstraint
  rw [energy_u, energy_diagOneTwoPair] at h1
  simp at h1
  norm_num at h1

/-- **`u = (1, 1)/√2` fails the Euler–Lagrange equation at `e₁`**:
`a(u, e₁) = 2/√2`, while `q(u) ⟪u, e₁⟫ = 3/(2√2)`. -/
theorem form_u_e_one_ne_diagOneTwoPair :
    (diagOneTwoPair (𝕜 := 𝕜)).form u e₁ ≠ ((diagOneTwoPair (𝕜 := 𝕜)).energy u : 𝕜) *
      ⟪(diagOneTwoPair (𝕜 := 𝕜)).inclusion u, (diagOneTwoPair (𝕜 := 𝕜)).inclusion e₁⟫_𝕜 := by
  rw [energy_u]
  simp only [diagOneTwoPair, idPair_form, idPair_inclusion, ContinuousLinearMap.id_apply,
    diagOneTwoForm_apply, EuclideanSpace.inner_single_right]
  have he0 : (e₁ : EuclideanSpace 𝕜 (Fin 2)) 0 = 0 := by simp [e₁]
  have he1 : (e₁ : EuclideanSpace 𝕜 (Fin 2)) 1 = 1 := by simp [e₁]
  simp only [u, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, he0, he1,
    RCLike.conj_ofReal]
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos)
  intro h
  apply hs
  have h2 : ((2 : 𝕜) - 3 / 2) * (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) = 0 := by
    push_cast at h ⊢
    linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact h3

end TauCeti.EulerLagrangeExamples
