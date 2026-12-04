/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The linear maps `diag(2, 1/2)` and `diag(2, 1)` of `ℝ²`

Diagonal maps of `ℝ²` (the Euclidean plane `EuclideanSpace ℝ (Fin 2)`) illustrate a hyperbolic
and a non-hyperbolic fixed point. For `diag(2, 1/2)` the fixed point `0` is a hyperbolic set with
`E^s` the second axis, `E^u` the first, `C = 1` and `λ = 1/2`
(`TauCeti.Examples.isHyperbolicSet_diag_two_half`, with the explicit splitting
`TauCeti.Examples.diagTwoHalfSplitting`). For `diag(2, 1)` it is not: the second basis
vector is fixed, so it is neither contracted nor expanded
(`TauCeti.Examples.not_isHyperbolicSet_diag_two_one`).
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped Manifold ContDiff

namespace TauCeti.Examples

/-- The diagonal automorphism of `ℝ²` with nonzero diagonal entries `d 0` and `d 1`. -/
def diagCLE (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans <|
    (ContinuousLinearEquiv.piCongrRight fun i ↦
      ContinuousLinearEquiv.smulLeft (Units.mk0 (d i) (hd i))).trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm

@[simp]
theorem diagCLE_apply (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : diagCLE d hd x i = d i * x i := by
  simp [diagCLE]

@[simp]
theorem diagCLE_symm_apply (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : (diagCLE d hd).symm x i = (d i)⁻¹ * x i := by
  conv_rhs => rw [← (diagCLE d hd).apply_symm_apply x]
  rw [diagCLE_apply, inv_mul_cancel_left₀ (hd i)]

@[simp]
theorem iterate_diagCLE_apply (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : (⇑(diagCLE d hd))^[n] x i = d i ^ n * x i := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply', ih, pow_succ]; ring

@[simp]
theorem iterate_diagCLE_symm_apply (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (⇑(diagCLE d hd).symm)^[n] x i = (d i)⁻¹ ^ n * x i := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply', ih, pow_succ]; ring

/-- The inverse of a diagonal automorphism of `ℝ²` is diagonal, with the inverse entries. -/
theorem diagCLE_symm (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) :
    (diagCLE d hd).symm = diagCLE (fun i ↦ (d i)⁻¹) fun i ↦ inv_ne_zero (hd i) := by
  ext x i
  simp

/-- On the axis where coordinate `i` vanishes, the iterates of a diagonal automorphism of `ℝ²`
multiply by powers of the other diagonal entry `d j`. -/
theorem iterate_diagCLE_eq_smul (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) {i j : Fin 2} (hij : i ≠ j)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w i = 0) (n : ℕ) :
    (⇑(diagCLE d hd))^[n] w = d j ^ n • w := by
  ext k
  obtain rfl | rfl : k = i ∨ k = j := by omega
  · simp [hw]
  · simp

/-- If `1 < |d i|` and `|d j| ≤ 1` for the other index `j`, the forward orbit of `w` under the
diagonal automorphism `diagCLE d hd` is bounded exactly when the coordinate `w i` vanishes. -/
theorem exists_bound_norm_iterate_diagCLE_iff (d : Fin 2 → ℝ) (hd : ∀ i, d i ≠ 0) {i j : Fin 2}
    (hij : i ≠ j) (hi : 1 < |d i|) (hj : |d j| ≤ 1) (w : EuclideanSpace ℝ (Fin 2)) :
    (∃ B : ℝ, ∀ n : ℕ, ‖(⇑(diagCLE d hd))^[n] w‖ ≤ B) ↔ w i = 0 := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun hw ↦ ⟨‖w‖, fun n ↦ ?_⟩⟩
  · by_contra hw
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hi).atTop_mul_const
      (abs_pos.2 hw)).eventually (eventually_gt_atTop B) |>.exists
    have h := (PiLp.norm_apply_le ((⇑(diagCLE d hd))^[n] w) i).trans (hB n)
    rw [iterate_diagCLE_apply, Real.norm_eq_abs, abs_mul, abs_pow] at h
    linarith
  · rw [iterate_diagCLE_eq_smul d hd hij hw, norm_smul, norm_pow, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hj)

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
    simp [hv]
  · rw [mem_axisKer] at hv
    simp [hv]

/-- The hyperbolic splitting of the fixed point `0` of `diag(2, 1/2)` on `ℝ²`: `E^s` the second
axis, `E^u` the first, `C = 1` and `λ = 1/2`. -/
def diagTwoHalfSplitting :
    HyperbolicSplitting 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((diagCLE ![2, 1 / 2] two_half_ne_zero).toContDiffDiffeomorph 1) {0} :=
  (diagCLE _ _).hyperbolicSplittingSingletonZero isCompl_axisKer (map_diagCLE_axisKer _ _ 0)
    (map_diagCLE_axisKer _ _ 1) one_pos (r := 1 / 2) (by norm_num) (by norm_num)
    (fun n v hv ↦ le_of_eq (by
      rw [iterate_diagCLE_eq_smul _ _ zero_ne_one (mem_axisKer.1 hv)]
      simp [norm_smul]))
    (fun n v hv ↦ le_of_eq (by
      rw [diagCLE_symm, iterate_diagCLE_eq_smul _ _ one_ne_zero (mem_axisKer.1 hv)]
      simp [norm_smul]))

@[simp]
theorem diagTwoHalfSplitting_C : diagTwoHalfSplitting.C = 1 := by
  rw [diagTwoHalfSplitting, ContinuousLinearEquiv.hyperbolicSplittingSingletonZero_C]

@[simp]
theorem diagTwoHalfSplitting_rate : diagTwoHalfSplitting.rate = 1 / 2 := by
  rw [diagTwoHalfSplitting, ContinuousLinearEquiv.hyperbolicSplittingSingletonZero_rate]

@[simp]
theorem diagTwoHalfSplitting_stable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    diagTwoHalfSplitting.stable x = axisKer 0 := by
  rw [diagTwoHalfSplitting, ContinuousLinearEquiv.hyperbolicSplittingSingletonZero_stable]

@[simp]
theorem diagTwoHalfSplitting_unstable (x : ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    diagTwoHalfSplitting.unstable x = axisKer 1 := by
  rw [diagTwoHalfSplitting, ContinuousLinearEquiv.hyperbolicSplittingSingletonZero_unstable]

/-- For `diag(2, 1/2)` on `ℝ²` the fixed point `0` is a hyperbolic set, with `E^s` the
second axis, `E^u` the first, `C = 1` and `λ = 1/2` (`TauCeti.Examples.diagTwoHalfSplitting`). -/
theorem isHyperbolicSet_diag_two_half :
    IsHyperbolicSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((diagCLE ![2, 1 / 2] two_half_ne_zero).toContDiffDiffeomorph 1) {0} :=
  -- The canonical metric of `ℝ²` is analytic (`IsContMDiffRiemannianBundle.vectorSpace`), hence
  -- continuous.
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω) (F := EuclideanSpace ℝ (Fin 2))
    (V := fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
  .mk isCompact_singleton (by simp) diagTwoHalfSplitting

/-- For `diag(2, 1)` on `ℝ²` the fixed point `0` is not a hyperbolic set: the second
basis vector is fixed. -/
theorem not_isHyperbolicSet_diag_two_one :
    ¬ IsHyperbolicSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((diagCLE ![2, 1] two_one_ne_zero).toContDiffDiffeomorph 1) {0} := by
  refine (diagCLE _ _).not_isHyperbolicSet_toContDiffDiffeomorph_of_apply_eq_smul
    (singleton_nonempty 0) (v := EuclideanSpace.single 1 1) (by simp) (c := 1) (by simp) ?_
  ext i
  fin_cases i <;> simp

end TauCeti.Examples
