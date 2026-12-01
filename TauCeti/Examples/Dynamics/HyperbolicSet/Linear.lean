/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The linear maps `diag(2, 1/2)` and `diag(2, 1)` of `ℝ²`

These are the Checks of §7.1 of the HyperbolicDynamicsAndThermodynamicFormalism roadmap for
hyperbolic fixed points. For the diagonal map `diag(2, 1/2)` of `ℝ²` (the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`), the fixed point `0` is a hyperbolic set with `E^s` the second axis,
`E^u` the first, `C = 1` and `λ = 1/2` (`TauCeti.Examples.isHyperbolicSet_diag_two_half`). For
`diag(2, 1)` it is not: the second basis vector is fixed, so it is neither contracted nor
expanded (`TauCeti.Examples.not_isHyperbolicSet_diag_two_one`).
-/

public section

noncomputable section

open Function Set
open scoped Manifold

namespace TauCeti.Examples

/-- The diagonal automorphism of `ℝ²` with nonzero diagonal entries `d 0` and `d 1`. -/
@[expose]
def diagCLE (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans <|
    (ContinuousLinearEquiv.piCongrRight fun i ↦
      ContinuousLinearEquiv.smulLeft (Units.mk0 (d i) (hd i))).trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm

theorem diagCLE_apply (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : diagCLE d hd x i = d i * x i :=
  rfl

theorem diagCLE_symm_apply (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : (diagCLE d hd).symm x i = (d i)⁻¹ * x i :=
  rfl

theorem iterate_diagCLE_apply (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : (⇑(diagCLE d hd))^[n] x i = d i ^ n * x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', diagCLE_apply, ih, pow_succ, mul_assoc, mul_comm (d i),
      mul_assoc, mul_comm (x i)]

theorem iterate_diagCLE_symm_apply (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (⇑(diagCLE d hd).symm)^[n] x i = (d i)⁻¹ ^ n * x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', diagCLE_symm_apply, ih, pow_succ, mul_assoc,
      mul_comm (d i)⁻¹, mul_assoc, mul_comm (x i)]

theorem two_half_ne_zero : ∀ i, (![2, 1 / 2] : Fin 2 → ℝ) i ≠ 0 := by
  intro i; fin_cases i <;> norm_num

theorem two_one_ne_zero : ∀ i, (![2, 1] : Fin 2 → ℝ) i ≠ 0 := by
  intro i; fin_cases i <;> norm_num

/-- The axis `{x | x i = 0}` of `ℝ²` orthogonal to the `i`-th basis vector. -/
abbrev axisKer (i : Fin 2) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.ker ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)

theorem mem_axisKer {i : Fin 2} {x : EuclideanSpace ℝ (Fin 2)} : x ∈ axisKer i ↔ x i = 0 := by
  simp [axisKer]

theorem isCompl_axisKer : IsCompl (axisKer 0) (axisKer 1) := by
  refine ⟨Submodule.disjoint_def.2 fun x h₀ h₁ ↦ ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
  · rw [mem_axisKer] at h₀ h₁
    ext i
    fin_cases i <;> simp [h₀, h₁]
  · refine Submodule.mem_sup.2 ⟨x - EuclideanSpace.single 0 (x 0), ?_,
      EuclideanSpace.single 0 (x 0), ?_, sub_add_cancel _ _⟩ <;> simp

/-- A diagonal automorphism preserves each coordinate axis. -/
theorem map_diagCLE_axisKer (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) (i : Fin 2) :
    (axisKer i).map (diagCLE d hd : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      axisKer i := by
  refine le_antisymm ?_ fun v hv ↦ ⟨(diagCLE d hd).symm v, ?_, (diagCLE d hd).apply_symm_apply v⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_axisKer] at hv
    simp [diagCLE_apply, hv]
  · rw [mem_axisKer] at hv
    simp [diagCLE_symm_apply, hv]

/-- **Check.** For `diag(2, 1/2)` on `ℝ²` the fixed point `0` is a hyperbolic set, with `E^s` the
second axis, `E^u` the first, `C = 1` and `λ = 1/2`. -/
theorem isHyperbolicSet_diag_two_half :
    IsHyperbolicSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((diagCLE ![2, 1 / 2] two_half_ne_zero).toContDiffDiffeomorph 1) {0} := by
  refine isHyperbolicSet_singleton_zero_toContDiffDiffeomorph _ isCompl_axisKer
    (map_diagCLE_axisKer _ _ 0) (map_diagCLE_axisKer _ _ 1) one_pos (r := 1 / 2) (by norm_num)
    (by norm_num) (fun n v hv ↦ le_of_eq ?_) (fun n v hv ↦ le_of_eq ?_)
  · rw [mem_axisKer] at hv
    have : (⇑(diagCLE ![2, 1 / 2] two_half_ne_zero))^[n] v = (1 / 2 : ℝ) ^ n • v := by
      ext i
      fin_cases i <;> simp [iterate_diagCLE_apply, hv]
    rw [this, norm_smul, one_mul, norm_pow, Real.norm_of_nonneg (by norm_num)]
  · rw [mem_axisKer] at hv
    have : (⇑(diagCLE ![2, 1 / 2] two_half_ne_zero).symm)^[n] v = (1 / 2 : ℝ) ^ n • v := by
      ext i
      fin_cases i <;> simp [iterate_diagCLE_symm_apply, hv]
    rw [this, norm_smul, one_mul, norm_pow, Real.norm_of_nonneg (by norm_num)]

/-- **Check.** For `diag(2, 1)` on `ℝ²` the fixed point `0` is not a hyperbolic set: the second
basis vector is fixed. -/
theorem not_isHyperbolicSet_diag_two_one :
    ¬ IsHyperbolicSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((diagCLE ![2, 1] two_one_ne_zero).toContDiffDiffeomorph 1) {0} := by
  refine not_isHyperbolicSet_singleton_zero_toContDiffDiffeomorph _
    (v := EuclideanSpace.single 1 1) (by simp) (c := 1) (by simp) ?_
  ext i
  fin_cases i <;> simp [diagCLE_apply]

end TauCeti.Examples
