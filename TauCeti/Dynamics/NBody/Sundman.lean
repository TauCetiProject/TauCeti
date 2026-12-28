/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Dynamics.NBody.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared angular momentum and Sundman's inequality

This file defines the squared norm `TauCeti.NBody.angularMomentumSq` of the angular momentum
bivector `∑ mⱼ xⱼ ∧ vⱼ` of an `n`-body state in an arbitrary real inner product space `E`, and
proves Sundman's inequality in strong form:
`|C|² + (∑ mⱼ ⟪xⱼ, vⱼ⟫)² ≤ 2 I T` for nonnegative masses.

Restricting to any finite-dimensional subspace `W` containing the positions and velocities,
`angularMomentumSq m x v` equals half the Frobenius norm squared of the antisymmetric angular
momentum operator `B` on `W`. Hence `angularMomentumSq` is nonnegative for arbitrary real masses
and vanishes if and only if the angular momentum bilinear form vanishes identically. For
nonnegative masses, bounding `‖(J • id - B) y‖² ≤ (J² + |C|²) ‖y‖²` via a two-vector Bessel
estimate and applying weighted Cauchy–Schwarz gives Sundman's inequality directly without
extending to a full basis or restricting to finite-dimensional `E`.

## Main declarations

* `TauCeti.NBody.angularMomentumSq`: the basis-independent squared norm of the angular momentum
  bivector, `∑ j, ∑ k, m j * m k * (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪v j, x k⟫)`.
* `TauCeti.NBody.angularMomentumSq_eq_half_sum_sq`: basis expansion in any orthonormal basis of
  a finite-dimensional subspace containing `x` and `v`.
* `TauCeti.NBody.angularMomentumSq_nonneg`, `TauCeti.NBody.angularMomentumSq_eq_zero_iff`:
  nonnegativity and vanishing characterization for arbitrary real masses.
* `TauCeti.NBody.sundman_inequality`: strong Sundman inequality
  `angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2 ≤ 2 * inertia m x * kineticEnergy m v`.
* `TauCeti.NBody.angularMomentumSq_le_two_mul_inertia_mul_kineticEnergy`: weak Sundman
  inequality `|C|² ≤ 2 I T`.
* `TauCeti.NBody.angularMomentumSq_fin_one`: exact equality for a single body.

## References

* K. F. Sundman, *Mémoire sur le problème des trois corps*, Acta Math. **36** (1912), 105–179.
* S. B. Volchan, *Some insights from total collapse*, arXiv:0803.2258v1 (2008), Lemma, p. 8,
  eqs. (10)–(12).
* K. Suzuki, T. Nakamura, and K. Yamada, *Sundman's inequality and its generalizations*, eq. (1)
  and Appendix A.
-/

public noncomputable section

namespace TauCeti.NBody

open Finset
open scoped RealInnerProductSpace

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The squared norm of the angular momentum bivector `∑ mⱼ xⱼ ∧ vⱼ`:
`∑ j, ∑ k, m j * m k * (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪v j, x k⟫)`. -/
def angularMomentumSq (m : Fin n → ℝ) (x v : Fin n → E) : ℝ :=
  ∑ j, ∑ k, m j * m k * (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪v j, x k⟫)

/-- Unfolding `angularMomentumSq`. -/
theorem angularMomentumSq_def (m : Fin n → ℝ) (x v : Fin n → E) :
    angularMomentumSq m x v =
      ∑ j, ∑ k, m j * m k * (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪v j, x k⟫) :=
  (rfl)

private theorem sum_inner_mul_inner_of_mem {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {u w : E} (hu : u ∈ W) (hw : w ∈ W) :
    ∑ a : ι, ⟪u, (b a : E)⟫ * ⟪w, (b a : E)⟫ = ⟪u, w⟫ := by
  have h := b.sum_inner_mul_inner ⟨u, hu⟩ ⟨w, hw⟩
  simpa only [Submodule.coe_inner, real_inner_comm (b _ : E) w] using h

private theorem sum_pair_wedge_eq {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {x₁ x₂ v₁ v₂ : E}
    (hx₁ : x₁ ∈ W) (hx₂ : x₂ ∈ W) (hv₁ : v₁ ∈ W) (hv₂ : v₂ ∈ W) :
    ∑ a : ι, ∑ c : ι,
      (⟪x₁, (b a : E)⟫ * ⟪v₁, (b c : E)⟫ - ⟪x₁, (b c : E)⟫ * ⟪v₁, (b a : E)⟫) *
        (⟪x₂, (b a : E)⟫ * ⟪v₂, (b c : E)⟫ - ⟪x₂, (b c : E)⟫ * ⟪v₂, (b a : E)⟫) =
      2 * (⟪x₁, x₂⟫ * ⟪v₁, v₂⟫ - ⟪x₁, v₂⟫ * ⟪v₁, x₂⟫) := by
  have h1 := sum_inner_mul_inner_of_mem b hx₁ hx₂
  have h2 := sum_inner_mul_inner_of_mem b hv₁ hv₂
  have h3 := sum_inner_mul_inner_of_mem b hx₁ hv₂
  have h4 := sum_inner_mul_inner_of_mem b hv₁ hx₂
  have hsplit (a c : ι) :
      (⟪x₁, (b a : E)⟫ * ⟪v₁, (b c : E)⟫ - ⟪x₁, (b c : E)⟫ * ⟪v₁, (b a : E)⟫) *
        (⟪x₂, (b a : E)⟫ * ⟪v₂, (b c : E)⟫ - ⟪x₂, (b c : E)⟫ * ⟪v₂, (b a : E)⟫) =
      (⟪x₁, (b a : E)⟫ * ⟪x₂, (b a : E)⟫) * (⟪v₁, (b c : E)⟫ * ⟪v₂, (b c : E)⟫) -
      (⟪x₁, (b a : E)⟫ * ⟪v₂, (b a : E)⟫) * (⟪v₁, (b c : E)⟫ * ⟪x₂, (b c : E)⟫) -
      (⟪v₁, (b a : E)⟫ * ⟪x₂, (b a : E)⟫) * (⟪x₁, (b c : E)⟫ * ⟪v₂, (b c : E)⟫) +
      (⟪v₁, (b a : E)⟫ * ⟪v₂, (b a : E)⟫) * (⟪x₁, (b c : E)⟫ * ⟪x₂, (b c : E)⟫) := by ring
  simp_rw [hsplit, sum_add_distrib, sum_sub_distrib, ← sum_mul_sum, h1, h2, h3, h4]
  ring

private theorem sum_sq_angularMomentum_eq_two_mul {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (m : Fin n → ℝ) {x v : Fin n → E}
    (hx : ∀ j, x j ∈ W) (hv : ∀ j, v j ∈ W) :
    ∑ a : ι, ∑ c : ι, (angularMomentum m x v (b a) (b c)) ^ 2 =
      2 * angularMomentumSq m x v := by
  have hexp (a c : ι) : (angularMomentum m x v (b a) (b c)) ^ 2 =
      ∑ j, ∑ k, m j * m k *
        ((⟪x j, (b a : E)⟫ * ⟪v j, (b c : E)⟫ - ⟪x j, (b c : E)⟫ * ⟪v j, (b a : E)⟫) *
          (⟪x k, (b a : E)⟫ * ⟪v k, (b c : E)⟫ - ⟪x k, (b c : E)⟫ * ⟪v k, (b a : E)⟫)) := by
    rw [sq, angularMomentum_apply, sum_mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [sum_comm (s := univ) (t := univ)]
  rw [sum_congr rfl fun a _ ↦ sum_comm (s := univ) (t := univ)]
  rw [sum_comm (s := univ) (t := univ), angularMomentumSq_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm (s := univ) (t := univ)]
  rw [sum_congr rfl fun a _ ↦ sum_comm (s := univ) (t := univ)]
  rw [sum_comm (s := univ) (t := univ), mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hinner : ∑ a : ι, ∑ c : ι, m j * m k *
      ((⟪x j, (b a : E)⟫ * ⟪v j, (b c : E)⟫ - ⟪x j, (b c : E)⟫ * ⟪v j, (b a : E)⟫) *
        (⟪x k, (b a : E)⟫ * ⟪v k, (b c : E)⟫ - ⟪x k, (b c : E)⟫ * ⟪v k, (b a : E)⟫)) =
      m j * m k * (2 * (⟪x j, x k⟫ * ⟪v j, v k⟫ - ⟪x j, v k⟫ * ⟪v j, x k⟫)) := by
    rw [← sum_pair_wedge_eq b (hx j) (hx k) (hv j) (hv k), mul_sum]
    exact sum_congr rfl fun a _ ↦ (mul_sum ..).symm
  rw [hinner]
  ring

/-- In any orthonormal basis of a finite-dimensional subspace containing all positions and
velocities, `angularMomentumSq` is half the sum of squares of the angular momentum matrix
entries. -/
theorem angularMomentumSq_eq_half_sum_sq {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (m : Fin n → ℝ) {x v : Fin n → E}
    (hx : ∀ j, x j ∈ W) (hv : ∀ j, v j ∈ W) :
    angularMomentumSq m x v =
      (∑ a : ι, ∑ c : ι, (angularMomentum m x v (b a) (b c)) ^ 2) / 2 := by
  linarith [sum_sq_angularMomentum_eq_two_mul b m hx hv]

/-- `angularMomentumSq` is nonnegative for arbitrary real masses. -/
theorem angularMomentumSq_nonneg (m : Fin n → ℝ) (x v : Fin n → E) :
    0 ≤ angularMomentumSq m x v := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range x ∪ Set.range v)
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range x).union (Set.finite_range v))
  let b := stdOrthonormalBasis ℝ W
  have hx : ∀ j, x j ∈ W := fun j ↦ Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  have hv : ∀ j, v j ∈ W := fun j ↦ Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  rw [angularMomentumSq_eq_half_sum_sq b m hx hv]
  exact div_nonneg (sum_nonneg fun a _ ↦ sum_nonneg fun c _ ↦ sq_nonneg _) zero_le_two

private theorem angularMomentum_eq_zero_of_basis {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {m : Fin n → ℝ} {x v : Fin n → E}
    (h0 : ∀ a c : ι, angularMomentum m x v (b a) (b c) = 0) {u w : E} (hu : u ∈ W) (hw : w ∈ W) :
    angularMomentum m x v u w = 0 := by
  have hsum_left (f : ι → ℝ) (g : ι → E) (z : E) :
      angularMomentum m x v (∑ a : ι, f a • g a) z =
        ∑ a : ι, f a * angularMomentum m x v (g a) z := by
    simp only [angularMomentum_apply, inner_sum, real_inner_smul_right, sum_mul, mul_sum,
      ← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hsum_right (f : ι → ℝ) (g : ι → E) (z : E) :
      angularMomentum m x v z (∑ c : ι, f c • g c) =
        ∑ c : ι, f c * angularMomentum m x v z (g c) := by
    simp only [angularMomentum_apply, inner_sum, real_inner_smul_right, sum_mul, mul_sum,
      ← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun c _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hu_eq : u = ∑ a : ι, ⟪(b a : E), u⟫ • (b a : E) := by
    have := congrArg Subtype.val (b.sum_repr' ⟨u, hu⟩).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using this
  have hw_eq : w = ∑ c : ι, ⟪(b c : E), w⟫ • (b c : E) := by
    have := congrArg Subtype.val (b.sum_repr' ⟨w, hw⟩).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using this
  rw [hu_eq, hsum_left]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [hw_eq, hsum_right]
  exact mul_eq_zero_of_right _ (sum_eq_zero fun c _ ↦ by rw [h0 a c, mul_zero])

/-- `angularMomentumSq` vanishes if and only if the angular momentum bilinear form vanishes
identically, for arbitrary real masses. -/
theorem angularMomentumSq_eq_zero_iff (m : Fin n → ℝ) (x v : Fin n → E) :
    angularMomentumSq m x v = 0 ↔ angularMomentum m x v = 0 := by
  constructor
  · intro hsq
    ext u w
    let W : Submodule ℝ E := Submodule.span ℝ (Set.range x ∪ Set.range v ∪ {u, w})
    have hfin : (Set.range x ∪ Set.range v ∪ {u, w}).Finite :=
      ((Set.finite_range x).union (Set.finite_range v)).union (Set.toFinite {u, w})
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ hfin
    let b := stdOrthonormalBasis ℝ W
    have hx : ∀ j, x j ∈ W := fun j ↦ Submodule.subset_span (Or.inl (Or.inl ⟨j, rfl⟩))
    have hv : ∀ j, v j ∈ W := fun j ↦ Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
    have hu : u ∈ W := Submodule.subset_span (Or.inr (Set.mem_insert u {w}))
    have hw : w ∈ W := Submodule.subset_span (Or.inr (Set.mem_insert_of_mem u rfl))
    have hsum := sum_sq_angularMomentum_eq_two_mul b m hx hv
    rw [hsq, mul_zero] at hsum
    have h0 : ∀ a c, angularMomentum m x v (b a) (b c) = 0 := by
      intro a c
      have h1 := (sum_eq_zero_iff_of_nonneg fun i _ ↦
        sum_nonneg fun j _ ↦ sq_nonneg _).mp hsum a (mem_univ a)
      have h2 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h1 c (mem_univ c)
      exact sq_eq_zero_iff.mp h2
    exact angularMomentum_eq_zero_of_basis b h0 hu hw
  · intro h0
    let W : Submodule ℝ E := Submodule.span ℝ (Set.range x ∪ Set.range v)
    have : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_range x).union (Set.finite_range v))
    let b := stdOrthonormalBasis ℝ W
    have hx : ∀ j, x j ∈ W := fun j ↦ Submodule.subset_span (Or.inl ⟨j, rfl⟩)
    have hv : ∀ j, v j ∈ W := fun j ↦ Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    rw [angularMomentumSq_eq_half_sum_sq b m hx hv]
    simp [h0]

private theorem inner_sq_add_inner_sq_le_norm_sq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {f₁ f₂ : W} (hf₁ : ‖f₁‖ = 1) (hf₂ : ‖f₂‖ = 1) (h12 : ⟪f₁, f₂⟫ = 0)
    (w : W) : ⟪f₁, w⟫ ^ 2 + ⟪f₂, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h21 : ⟪f₂, f₁⟫ = 0 := by rw [real_inner_comm, h12]
  have hnn : 0 ≤ ‖w - ⟪f₁, w⟫ • f₁ - ⟪f₂, w⟫ • f₂‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq] at hnn
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hf₁, hf₂, h12, h21,
    real_inner_comm f₁ w, real_inner_comm f₂ w] at hnn
  linarith

private theorem two_mul_norm_sq_apply_le_sum_norm_sq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W)
    (B : W →ₗ[ℝ] W) (hB : ∀ u w, ⟪u, B w⟫ = -⟪B u, w⟫) (y : W) :
    2 * ‖B y‖ ^ 2 ≤ (∑ c : ι, ‖B (b c)‖ ^ 2) * ‖y‖ ^ 2 := by
  by_cases hy : y = 0
  · simp [hy]
  by_cases hBy : B y = 0
  · rw [hBy, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (sum_nonneg fun c _ ↦ sq_nonneg _) (sq_nonneg _)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hBy_pos : 0 < ‖B y‖ := norm_pos_iff.mpr hBy
  have hself : ⟪y, B y⟫ = 0 := by
    have h := hB y y; rw [real_inner_comm y (B y)] at h; linarith
  let f₁ : W := ‖y‖⁻¹ • y
  let f₂ : W := ‖B y‖⁻¹ • B y
  have hf₁ : ‖f₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
  have hf₂ : ‖f₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBy_pos),
      inv_mul_cancel₀ hBy_pos.ne']
  have h12 : ⟪f₁, f₂⟫ = 0 := by
    simp only [f₁, f₂, real_inner_smul_left, real_inner_smul_right, hself, mul_zero]
  have hsum : ∑ c : ι, ⟪f₁, B (b c)⟫ ^ 2 + ∑ c : ι, ⟪f₂, B (b c)⟫ ^ 2 ≤
      ∑ c : ι, ‖B (b c)‖ ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun c _ ↦ inner_sq_add_inner_sq_le_norm_sq hf₁ hf₂ h12 (B (b c))
  have hparseval (u : W) : ∑ c : ι, ⟪u, B (b c)⟫ ^ 2 = ‖B u‖ ^ 2 := by
    have h : ∀ c : ι, ⟪u, B (b c)⟫ ^ 2 = ⟪B u, b c⟫ * ⟪b c, B u⟫ := fun c ↦ by
      rw [hB u (b c), neg_sq, real_inner_comm (b c) (B u), sq]
    simp_rw [h, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
  rw [hparseval f₁, hparseval f₂] at hsum
  have hBf₁ : ‖B f₁‖ ^ 2 = ‖B y‖ ^ 2 / ‖y‖ ^ 2 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), mul_pow,
      inv_pow, div_eq_inv_mul]
  have hBf₂ : ‖B y‖ ^ 2 / ‖y‖ ^ 2 ≤ ‖B f₂‖ ^ 2 := by
    have hcs : |⟪f₁, B f₂⟫| ≤ ‖B f₂‖ := by
      simpa only [hf₁, one_mul] using abs_real_inner_le_norm f₁ (B f₂)
    have hval : ⟪f₁, B f₂⟫ = -(‖B y‖ / ‖y‖) := by
      rw [hB f₁ f₂, show B f₁ = ‖y‖⁻¹ • B y from map_smul B _ _]
      simp only [f₂, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, hval, neg_sq, div_pow] at hsq
    exact hsq
  have h2 : 2 * (‖B y‖ ^ 2 / ‖y‖ ^ 2) ≤ ∑ c : ι, ‖B (b c)‖ ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖y‖)
  rwa [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hy_pos.ne')] at this

private def angularMomentumOp {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (m : Fin n → ℝ) (x v : Fin n → E) : W →ₗ[ℝ] W where
  toFun y := ∑ a : ι, (∑ c : ι, angularMomentum m x v (b a) (b c) * ⟪b c, y⟫) • b a
  map_add' y z := by
    simp only [inner_add_right, mul_add, sum_add_distrib, add_smul]
  map_smul' r y := by
    simp only [RingHom.id_apply]
    rw [smul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, mul_sum]
    congr 1
    refine sum_congr rfl fun c _ ↦ ?_
    rw [real_inner_smul_right]
    ring

private theorem inner_angularMomentumOp {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (m : Fin n → ℝ) (x v : Fin n → E) (u w : W) :
    ⟪u, angularMomentumOp b m x v w⟫ =
      ∑ a : ι, ∑ c : ι, ⟪u, b a⟫ * angularMomentum m x v (b a) (b c) * ⟪b c, w⟫ := by
  simp only [angularMomentumOp, LinearMap.coe_mk, AddHom.coe_mk, inner_sum,
    real_inner_smul_right]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun c _ ↦ by ring

private theorem angularMomentum_swap (m : Fin n → ℝ) (x v : Fin n → E) (a c : E) :
    angularMomentum m x v a c = -angularMomentum m x v c a := by
  simp only [angularMomentum_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

private theorem angularMomentumOp_antisymm {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (m : Fin n → ℝ) (x v : Fin n → E) (u w : W) :
    ⟪u, angularMomentumOp b m x v w⟫ = -⟪angularMomentumOp b m x v u, w⟫ := by
  rw [inner_angularMomentumOp, real_inner_comm w (angularMomentumOp b m x v u),
    inner_angularMomentumOp, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [angularMomentum_swap m x v (b a) (b c), real_inner_comm u (b c), real_inner_comm (b a) w]
  ring

private theorem sum_norm_sq_angularMomentumOp {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (m : Fin n → ℝ) {x v : Fin n → E}
    (hx : ∀ j, x j ∈ W) (hv : ∀ j, v j ∈ W) :
    ∑ c : ι, ‖angularMomentumOp b m x v (b c)‖ ^ 2 = 2 * angularMomentumSq m x v := by
  have hnorm (c : ι) : ‖angularMomentumOp b m x v (b c)‖ ^ 2 =
      ∑ a : ι, (angularMomentum m x v (b a) (b c)) ^ 2 := by
    have hinner (a : ι) : ⟪b a, angularMomentumOp b m x v (b c)⟫ =
        angularMomentum m x v (b a) (b c) := by
      rw [inner_angularMomentumOp, sum_eq_single a]
      · rw [sum_eq_single c]
        · simp [b.orthonormal.1]
        · intro c' _ hne; rw [b.orthonormal.2 hne, mul_zero]
        · intro hc'; exact absurd (mem_univ c) hc'
      · intro a' _ hne
        exact sum_eq_zero fun c' _ ↦ by rw [b.orthonormal.2 hne.symm, zero_mul, zero_mul]
      · intro ha'; exact absurd (mem_univ a) ha'
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [real_inner_comm (b a) (angularMomentumOp b m x v (b c)), hinner a, sq]
  simp_rw [hnorm]
  rw [sum_comm]
  exact sum_sq_angularMomentum_eq_two_mul b m hx hv

private theorem sum_mul_inner_angularMomentumOp {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (m : Fin n → ℝ) {x v : Fin n → E}
    (hx : ∀ j, x j ∈ W) (hv : ∀ j, v j ∈ W) :
    ∑ j, m j * ⟪angularMomentumOp b m x v ⟨x j, hx j⟩, ⟨v j, hv j⟩⟫ =
      -angularMomentumSq m x v := by
  have h1 : ∑ j, m j * ⟪angularMomentumOp b m x v ⟨x j, hx j⟩, ⟨v j, hv j⟩⟫ =
      ∑ a : ι, ∑ c : ι, angularMomentum m x v (b a) (b c) *
        (∑ j, m j * (⟪x j, (b c : E)⟫ * ⟪v j, (b a : E)⟫)) := by
    have hterm (j : Fin n) : m j * ⟪angularMomentumOp b m x v ⟨x j, hx j⟩, ⟨v j, hv j⟩⟫ =
        ∑ a : ι, ∑ c : ι, angularMomentum m x v (b a) (b c) *
          (m j * (⟪x j, (b c : E)⟫ * ⟪v j, (b a : E)⟫)) := by
      rw [real_inner_comm, inner_angularMomentumOp, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      simp only [Submodule.coe_inner, real_inner_comm (b c : E) (x j)]
      ring
    simp_rw [hterm]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ ↦ by rw [← mul_sum]
  have h2 : 2 * ∑ j, m j * ⟪angularMomentumOp b m x v ⟨x j, hx j⟩, ⟨v j, hv j⟩⟫ =
      -∑ a : ι, ∑ c : ι, (angularMomentum m x v (b a) (b c)) ^ 2 := by
    rw [h1, two_mul, ← sum_neg_distrib]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [angularMomentum_swap m x v (b c) (b a), angularMomentum_apply m x v (b a) (b c)]
    simp only [mul_sub, sum_sub_distrib]
    ring
  linarith [sum_sq_angularMomentum_eq_two_mul b m hx hv]

private theorem norm_sq_lin_sub_angularMomentumOp_le {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (m : Fin n → ℝ) {x v : Fin n → E}
    (hx : ∀ j, x j ∈ W) (hv : ∀ j, v j ∈ W) (J : ℝ) (y : W) :
    ‖J • y - angularMomentumOp b m x v y‖ ^ 2 ≤ (J ^ 2 + angularMomentumSq m x v) * ‖y‖ ^ 2 := by
  have hanti := angularMomentumOp_antisymm b m x v
  have hself : ⟪y, angularMomentumOp b m x v y⟫ = 0 := by
    have h := hanti y y; rw [real_inner_comm y _] at h; linarith
  have hpyth : ‖J • y - angularMomentumOp b m x v y‖ ^ 2 =
      J ^ 2 * ‖y‖ ^ 2 + ‖angularMomentumOp b m x v y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm y (angularMomentumOp b m x v y), hself]
    ring
  have hbound := two_mul_norm_sq_apply_le_sum_norm_sq b (angularMomentumOp b m x v) hanti y
  rw [sum_norm_sq_angularMomentumOp b m hx hv] at hbound
  linarith

private theorem weighted_cauchy_schwarz_sq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j) (u v : Fin n → W)
    (hnn : 0 ≤ ∑ j, m j * ⟪u j, v j⟫) :
    (∑ j, m j * ⟪u j, v j⟫) ^ 2 ≤ (∑ j, m j * ‖u j‖ ^ 2) * (∑ j, m j * ‖v j‖ ^ 2) := by
  have hle : ∑ j, m j * ⟪u j, v j⟫ ≤
      ∑ j, (Real.sqrt (m j) * ‖u j‖) * (Real.sqrt (m j) * ‖v j‖) := by
    refine sum_le_sum fun j _ ↦ ?_
    have hmv : (Real.sqrt (m j) * ‖u j‖) * (Real.sqrt (m j) * ‖v j‖) =
        m j * (‖u j‖ * ‖v j‖) := by
      calc (Real.sqrt (m j) * ‖u j‖) * (Real.sqrt (m j) * ‖v j‖)
          = (Real.sqrt (m j) * Real.sqrt (m j)) * (‖u j‖ * ‖v j‖) := by ring
        _ = m j * (‖u j‖ * ‖v j‖) := by rw [Real.mul_self_sqrt (hm j)]
    rw [hmv]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hm j)
  refine (pow_le_pow_left₀ hnn hle 2).trans ((sum_mul_sq_le_sq_mul_sq univ _ _).trans_eq ?_)
  congr 1 <;> refine sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hm j)]

private theorem sundman_on_subspace {W : Submodule ℝ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j) {x v : Fin n → E}
    (hx : ∀ j, x j ∈ W) (hv : ∀ j, v j ∈ W) :
    angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2 ≤
      2 * inertia m x * kineticEnergy m v := by
  let B := angularMomentumOp b m x v
  let xW : Fin n → W := fun j ↦ ⟨x j, hx j⟩
  let vW : Fin n → W := fun j ↦ ⟨v j, hv j⟩
  let J : ℝ := ∑ j, m j * ⟪x j, v j⟫
  let Csq : ℝ := angularMomentumSq m x v
  have hLsum : ∑ j, m j * ⟪J • xW j - B (xW j), vW j⟫ = J ^ 2 + Csq := by
    simp only [inner_sub_left, real_inner_smul_left, mul_sub, sum_sub_distrib,
      B, xW, vW, sum_mul_inner_angularMomentumOp b m hx hv]
    have hJ : ∑ j, m j * (J * ⟪(⟨x j, hx j⟩ : W), ⟨v j, hv j⟩⟫) = J * J := by
      have : ∀ j, m j * (J * ⟪(⟨x j, hx j⟩ : W), ⟨v j, hv j⟩⟫) = J * (m j * ⟪x j, v j⟫) :=
        fun j ↦ by simp only [Submodule.coe_inner]; ring
      simp_rw [this]
      rw [← mul_sum]
    rw [hJ]
    ring
  have hnn : 0 ≤ J ^ 2 + Csq := add_nonneg (sq_nonneg _) (angularMomentumSq_nonneg m x v)
  have hcs := weighted_cauchy_schwarz_sq hm (fun j ↦ J • xW j - B (xW j)) vW (hLsum.symm ▸ hnn)
  rw [hLsum] at hcs
  have hbound : ∑ j, m j * ‖J • xW j - B (xW j)‖ ^ 2 ≤ (J ^ 2 + Csq) * inertia m x := by
    rw [inertia_def, mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    have := mul_le_mul_of_nonneg_left
      (norm_sq_lin_sub_angularMomentumOp_le b m hx hv J (xW j)) (hm j)
    change m j * ‖J • xW j - B (xW j)‖ ^ 2 ≤ (J ^ 2 + Csq) * (m j * ‖xW j‖ ^ 2)
    linarith
  have hRHS : ∑ j, m j * ‖vW j‖ ^ 2 = 2 * kineticEnergy m v := by
    rw [kineticEnergy_def]; change ∑ j, m j * ‖v j‖ ^ 2 = _; ring
  have hT_nn : 0 ≤ 2 * kineticEnergy m v := by
    rw [← hRHS]; exact sum_nonneg fun j _ ↦ mul_nonneg (hm j) (sq_nonneg _)
  rw [hRHS] at hcs
  have hfinal : (J ^ 2 + Csq) ^ 2 ≤ (J ^ 2 + Csq) * (2 * inertia m x * kineticEnergy m v) := by
    have := hcs.trans (mul_le_mul_of_nonneg_right hbound hT_nn)
    linarith
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · have hI := inertia_nonneg hm x; nlinarith
  · exact le_of_mul_le_mul_left (by nlinarith : (J ^ 2 + Csq) * (Csq + J ^ 2) ≤
      (J ^ 2 + Csq) * (2 * inertia m x * kineticEnergy m v)) hpos

/-- **Sundman's inequality (strong form).** For nonnegative masses and arbitrary positions and
velocities in any real inner product space,
`|C|² + (∑ mⱼ ⟪xⱼ, vⱼ⟫)² ≤ 2 I T`. -/
theorem sundman_inequality {m : Fin n → ℝ} (hm : ∀ j, 0 ≤ m j) (x v : Fin n → E) :
    angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2 ≤
      2 * inertia m x * kineticEnergy m v := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range x ∪ Set.range v)
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range x).union (Set.finite_range v))
  exact sundman_on_subspace (stdOrthonormalBasis ℝ W) hm
    (fun j ↦ Submodule.subset_span (Or.inl ⟨j, rfl⟩))
    (fun j ↦ Submodule.subset_span (Or.inr ⟨j, rfl⟩))

/-- **Sundman's inequality (weak form).** For nonnegative masses, `|C|² ≤ 2 I T`. -/
theorem angularMomentumSq_le_two_mul_inertia_mul_kineticEnergy {m : Fin n → ℝ}
    (hm : ∀ j, 0 ≤ m j) (x v : Fin n → E) :
    angularMomentumSq m x v ≤ 2 * inertia m x * kineticEnergy m v :=
  le_trans (le_add_of_nonneg_right (sq_nonneg _)) (sundman_inequality hm x v)

/-- For a single body, Sundman's inequality holds with equality for every real mass. -/
theorem angularMomentumSq_fin_one (m : Fin 1 → ℝ) (x v : Fin 1 → E) :
    angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2 =
      2 * inertia m x * kineticEnergy m v := by
  simp only [angularMomentumSq_def, inertia_def, kineticEnergy_def, Fin.sum_univ_one,
    real_inner_self_eq_norm_sq, real_inner_comm (v 0) (x 0)]
  ring

end Main

/-! ### Examples and sharpness checks -/

-- Nonnegative masses are needed in Sundman's inequality: masses `1` and `-1` at `x₀ = x₁ = (1, 0)`
-- with `v₀ = (0, 1)` and `v₁ = 0` give `|C|² = 1`, `J = 0`, and `I = 0`.
example :
    let m : Fin 2 → ℝ := ![1, -1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₀]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₁, 0]
    angularMomentumSq m x v = 1 ∧ inertia m x = 0 ∧
      ¬ (angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2 ≤
        2 * inertia m x * kineticEnergy m v) := by
  intro m e₀ e₁ x v
  have h00 : ⟪e₀, e₀⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₀]
  have h11 : ⟪e₁, e₁⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₁]
  have h01 : ⟪e₀, e₁⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₀, e₁]
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, h01]
  have hn0 : ‖e₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h00]
  have hn1 : ‖e₁‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h11]
  have hC : angularMomentumSq m x v = 1 := by
    simp [angularMomentumSq_def, Fin.sum_univ_two, m, x, v, hn0, hn1, h01, h10]
  have hI : inertia m x = 0 := by
    simp [inertia_def, Fin.sum_univ_two, m, x, hn0]
  refine ⟨hC, hI, ?_⟩
  rw [hC, hI]
  have hsq : 0 ≤ (∑ j, m j * ⟪x j, v j⟫) ^ 2 := sq_nonneg _
  linarith

end TauCeti.NBody
