/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
import TauCeti.Examples.Analysis.InnerProductSpace.Variational.DiagForm
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Checks for compact form pairs and the restricted Euler–Lagrange equation

* **The pairs `(id, a)` on `𝕜²`.** For a Hermitian form `a` on `𝕜²` with
  `‖u‖² ≤ re a(u, u) + ω ‖u‖²`, `TauCeti.CompactFormPairExamples.idPair` is the compact form pair
  with `V = H = 𝕜²` and `j = id`; it is shared with the checks of
  `TauCeti.Examples.Analysis.InnerProductSpace.Variational.Form.Kernel`.
* **Non-examples of compact form pairs.** The identity of `ℓ²(ℕ, 𝕜)` is not compact
  (`TauCeti.CompactFormPairExamples.not_isCompactOperator_id`), the zero map into a nontrivial space
  does not have dense range (`TauCeti.CompactFormPairExamples.not_denseRange_zero`), and neither
  does the inclusion `a ↦ a e₀` of the first coordinate line into `ℓ²`, which is
  `ContinuousLinearMap.toSpanSingleton 𝕜 e₀`
  (`TauCeti.CompactFormPairExamples.not_denseRange_toSpanSingleton_single`).
* **The pair `(id, diag(1, 2))` on `𝕜²`**, with energy `q(u) = |u₀|² + 2 |u₁|²`. On the unit sphere
  `S_H` the minimum `1` is attained at `e₀`
  (`TauCeti.CompactFormPairExamples.isMinOn_energy_e_zero`), which satisfies the
  Euler–Lagrange equation `a(e₀, v) = q(e₀) ⟪e₀, v⟫` for every `v`
  (`TauCeti.CompactFormPairExamples.form_diagOneTwoPair_e_zero_eq_mul_inner`). The unit vector
  `u = (1, 1)/√2` (`TauCeti.CompactFormPairExamples.invSqrtTwoVec`) has `q(u) = 3/2`, is not a
  minimizer, and fails the equation at `e₁`: `a(u, e₁) = 2/√2 ≠ (3/2) ⟪u, e₁⟫ = 3/(2√2)`
  (`TauCeti.CompactFormPairExamples.form_diagOneTwoPair_invSqrtTwoVec_e_one_ne_mul_inner`).
-/

public section

noncomputable section

open RCLike
open scoped lp InnerProductSpace

namespace TauCeti.CompactFormPairExamples

open VariationalExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The pairs `(id, a)` on `𝕜²` -/

/-- The compact form pair on `𝕜²` with `j = id`, for a Hermitian form `a` with
`‖u‖² ≤ re a(u, u) + ω ‖u‖²`. -/
def idPair (a : EuclideanSpace 𝕜 (Fin 2) →L⋆[𝕜] EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜)
    (ha : ∀ u v, a u v = star (a v u)) (ω : ℝ)
    (hω : ∀ u, ‖u‖ ^ 2 ≤ re (a u u) + ω * ‖u‖ ^ 2) :
    CompactFormPair 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) where
  inclusion := ContinuousLinearMap.id 𝕜 _
  injective := Function.injective_id
  denseRange := Function.Surjective.denseRange Function.surjective_id
  isCompactOperator := (isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜)).2 inferInstance
  form := a
  hermitian := ha
  exists_shifted_coercive := ⟨1, one_pos, ω, fun u ↦ by simpa using hω u⟩

section idPair

variable (a : EuclideanSpace 𝕜 (Fin 2) →L⋆[𝕜] EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜)
  (ha : ∀ u v, a u v = star (a v u)) (ω : ℝ) (hω : ∀ u, ‖u‖ ^ 2 ≤ re (a u u) + ω * ‖u‖ ^ 2)

/-- The inclusion of `idPair` is the identity. -/
@[simp]
theorem idPair_inclusion : (idPair a ha ω hω).inclusion = ContinuousLinearMap.id 𝕜 _ :=
  (rfl)

/-- The form of `idPair a` is `a`. -/
@[simp]
theorem idPair_form : (idPair a ha ω hω).form = a :=
  (rfl)

end idPair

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

/-- The inclusion `a ↦ a e₀ = toSpanSingleton 𝕜 e₀ a` of the first coordinate line into `ℓ²` does
not have dense range: its range is a closed line missing `e₁`. -/
theorem not_denseRange_toSpanSingleton_single :
    ¬ DenseRange (ContinuousLinearMap.toSpanSingleton 𝕜 (lp.single 2 0 (1 : 𝕜) : ℓ^2(ℕ, 𝕜))) := by
  intro h
  set f := ContinuousLinearMap.toSpanSingleton 𝕜 (lp.single 2 0 (1 : 𝕜) : ℓ^2(ℕ, 𝕜))
  have hclosed : IsClosed (LinearMap.range (f : 𝕜 →ₗ[𝕜] ℓ^2(ℕ, 𝕜)) : Set ℓ^2(ℕ, 𝕜)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hmem : lp.single 2 1 (1 : 𝕜) ∈
      closure (LinearMap.range (f : 𝕜 →ₗ[𝕜] ℓ^2(ℕ, 𝕜)) : Set ℓ^2(ℕ, 𝕜)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact h _
  rw [hclosed.closure_eq] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h1 := congrArg (fun g : ℓ^2(ℕ, 𝕜) ↦ g 1) ha
  simp [f] at h1

/-! ### The pair `(id, diag(1, 2))` on `𝕜²` -/

/-- The compact form pair `(id, diag(1, 2))` on `𝕜²`, with shift `ω = 0`. -/
def diagOneTwoPair : CompactFormPair 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) :=
  idPair (diagForm ![1, 2]) (diagForm_hermitian _) 0 fun u ↦ by
    rw [re_diagForm_self, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖]

/-- The energy of `diag(1, 2)` is `|u₀|² + 2 |u₁|²`. -/
theorem energy_diagOneTwoPair (u : EuclideanSpace 𝕜 (Fin 2)) :
    diagOneTwoPair.energy u = ‖u 0‖ ^ 2 + 2 * ‖u 1‖ ^ 2 := by
  rw [CompactFormPair.energy_def, diagOneTwoPair, idPair_form, re_diagForm_self]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]

/-- The coordinate vector `e₀` of `𝕜²`. -/
abbrev e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1

/-- The coordinate vector `e₁` of `𝕜²`. -/
abbrev e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1

/-- `e₀` lies on the unit sphere `S_H`. -/
theorem e_zero_mem_unitConstraint : (e₀ : EuclideanSpace 𝕜 (Fin 2)) ∈
    (diagOneTwoPair (𝕜 := 𝕜)).unitConstraint ⊤ := by
  simp [diagOneTwoPair]

/-- **`e₀` minimizes the energy on `S_H`**: `q(u) = |u₀|² + 2 |u₁|² ≥ ‖u‖² = 1 = q(e₀)`. -/
theorem isMinOn_energy_e_zero :
    IsMinOn (diagOneTwoPair (𝕜 := 𝕜)).energy ((diagOneTwoPair (𝕜 := 𝕜)).unitConstraint ⊤) e₀ := by
  refine isMinOn_iff.2 fun u hu ↦ ?_
  have h1 := (CompactFormPair.mem_unitConstraint.1 hu).2
  simp only [diagOneTwoPair, idPair_inclusion, ContinuousLinearMap.id_apply] at h1
  have hn := EuclideanSpace.norm_sq_eq u
  rw [Fin.sum_univ_two, h1] at hn
  have he₀ : (diagOneTwoPair (𝕜 := 𝕜)).energy e₀ = 1 := by simp [energy_diagOneTwoPair]
  rw [he₀, energy_diagOneTwoPair]
  nlinarith [sq_nonneg ‖u 1‖]

/-- **The Euler–Lagrange equation at `e₀`**: `a(e₀, v) = q(e₀) ⟪e₀, v⟫` for every `v`, including
the phase-rotated test vectors `I v` used over `ℂ`. -/
theorem form_diagOneTwoPair_e_zero_eq_mul_inner (v : EuclideanSpace 𝕜 (Fin 2)) :
    diagOneTwoPair.form e₀ v = ((diagOneTwoPair (𝕜 := 𝕜)).energy e₀ : 𝕜) *
      ⟪diagOneTwoPair.inclusion e₀, diagOneTwoPair.inclusion v⟫_𝕜 :=
  diagOneTwoPair.form_apply_eq_mul_inner_of_isMinOn e_zero_mem_unitConstraint
    isMinOn_energy_e_zero Submodule.mem_top

/-- The unit vector `(1, 1)/√2` of `𝕜²`. -/
def invSqrtTwoVec : EuclideanSpace 𝕜 (Fin 2) :=
  !₂[((√2)⁻¹ : ℝ), ((√2)⁻¹ : ℝ)]

/-- Both coordinates of `(1, 1)/√2` are `1/√2`. -/
@[simp]
theorem invSqrtTwoVec_apply (i : Fin 2) :
    (invSqrtTwoVec : EuclideanSpace 𝕜 (Fin 2)) i = ((√2)⁻¹ : ℝ) := by
  fin_cases i <;> simp [invSqrtTwoVec]

/-- Both coordinates of `(1, 1)/√2` have `|1/√2|² = 1/2`. -/
theorem norm_invSqrtTwoVec_apply_sq (i : Fin 2) :
    ‖(invSqrtTwoVec : EuclideanSpace 𝕜 (Fin 2)) i‖ ^ 2 = 1 / 2 := by
  rw [invSqrtTwoVec_apply, RCLike.norm_ofReal, sq_abs, inv_pow, Real.sq_sqrt zero_le_two,
    one_div]

/-- `(1, 1)/√2` has energy `q = 3/2`. -/
theorem energy_invSqrtTwoVec : (diagOneTwoPair (𝕜 := 𝕜)).energy invSqrtTwoVec = 3 / 2 := by
  rw [energy_diagOneTwoPair, norm_invSqrtTwoVec_apply_sq, norm_invSqrtTwoVec_apply_sq]
  norm_num

/-- `(1, 1)/√2` lies on the unit sphere `S_H`. -/
theorem invSqrtTwoVec_mem_unitConstraint : (invSqrtTwoVec : EuclideanSpace 𝕜 (Fin 2)) ∈
    (diagOneTwoPair (𝕜 := 𝕜)).unitConstraint ⊤ := by
  refine CompactFormPair.mem_unitConstraint.2 ⟨Submodule.mem_top, ?_⟩
  simp only [diagOneTwoPair, idPair_inclusion, ContinuousLinearMap.id_apply]
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, norm_invSqrtTwoVec_apply_sq,
    norm_invSqrtTwoVec_apply_sq]
  norm_num

/-- `(1, 1)/√2` does not minimize the energy on `S_H`: `q(e₀) = 1 < 3/2 = q((1, 1)/√2)`. -/
theorem not_isMinOn_energy_invSqrtTwoVec :
    ¬ IsMinOn (diagOneTwoPair (𝕜 := 𝕜)).energy ((diagOneTwoPair (𝕜 := 𝕜)).unitConstraint ⊤)
      invSqrtTwoVec := by
  intro h
  have h1 : (diagOneTwoPair (𝕜 := 𝕜)).energy invSqrtTwoVec ≤
      (diagOneTwoPair (𝕜 := 𝕜)).energy e₀ :=
    isMinOn_iff.1 h _ e_zero_mem_unitConstraint
  rw [energy_invSqrtTwoVec, energy_diagOneTwoPair] at h1
  norm_num at h1

/-- **`(1, 1)/√2` fails the Euler–Lagrange equation at `e₁`**:
`a((1, 1)/√2, e₁) = 2/√2`, while `q((1, 1)/√2) ⟪(1, 1)/√2, e₁⟫ = 3/(2√2)`. -/
theorem form_diagOneTwoPair_invSqrtTwoVec_e_one_ne_mul_inner :
    (diagOneTwoPair (𝕜 := 𝕜)).form invSqrtTwoVec e₁ ≠
      ((diagOneTwoPair (𝕜 := 𝕜)).energy invSqrtTwoVec : 𝕜) *
        ⟪(diagOneTwoPair (𝕜 := 𝕜)).inclusion invSqrtTwoVec,
          (diagOneTwoPair (𝕜 := 𝕜)).inclusion e₁⟫_𝕜 := by
  rw [energy_invSqrtTwoVec]
  simp only [diagOneTwoPair, idPair_form, idPair_inclusion, ContinuousLinearMap.id_apply,
    diagForm_apply, EuclideanSpace.inner_single_right, invSqrtTwoVec_apply, RCLike.conj_ofReal]
  have he0 : (e₁ : EuclideanSpace 𝕜 (Fin 2)) 0 = 0 := by simp [e₁]
  have he1 : (e₁ : EuclideanSpace 𝕜 (Fin 2)) 1 = 1 := by simp [e₁]
  have hs : (((√2)⁻¹ : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos)
  rw [he0, he1]
  intro h
  exact hs (by push_cast at h ⊢; linear_combination 2 * h)

end TauCeti.CompactFormPairExamples
