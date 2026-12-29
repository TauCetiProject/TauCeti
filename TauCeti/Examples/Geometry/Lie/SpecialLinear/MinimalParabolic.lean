/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Lie.SpecialLinear.Iwasawa
public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.MinimalParabolic
import Mathlib.Tactic.LinearCombination

/-!
# The minimal parabolic subgroup of `SL₂(ℝ)`

For the Iwasawa data `(SO(2), A, N₊)` of `SL₂(ℝ)`, where `A` is the group of positive diagonal
matrices and `N₊` is the upper unipotent group, `M = {±1}` and the minimal parabolic subgroup
`P = M A N₊` is the group of upper triangular matrices. The element `-1` of `P` is not in `A N₊`, so
the disconnected subgroup `M` cannot be replaced by its identity component.

All statements hold for any Lie group structure on the topological group `SL₂(ℝ)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace TauCeti.Lie.SL2

local notation "SL₂" => SpecialLinearGroup (Fin 2) ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HE : Type*} [TopologicalSpace HE] (I : ModelWithCorners ℝ E HE)
  [ChartedSpace HE SL₂] [LieGroup I ∞ SL₂]

/-- **`M = {±1}`** in `SL₂(ℝ)`. -/
theorem mem_upperIwasawaData_M_iff {g : SL₂} : g ∈ (upperIwasawaData I).M ↔ g = 1 ∨ g = -1 := by
  rw [IwasawaData.M_eq_K_inf_centralizer_A, Subgroup.mem_inf, mem_K_iff]
  constructor
  · rintro ⟨hK, hc⟩
    -- `g` commutes with `diag(e, e⁻¹)`, so it is diagonal.
    have ha : !![Real.exp 1, 0; 0, Real.exp (-1)] * (g : Matrix (Fin 2) (Fin 2) ℝ) =
        g * !![Real.exp 1, 0; 0, Real.exp (-1)] :=
      congrArg Subtype.val (Subgroup.mem_centralizer_iff.1 hc
        ⟨!![Real.exp 1, 0; 0, Real.exp (-1)], by simp [det_fin_two, ← Real.exp_add]⟩
        ((mem_A_iff I).2 ⟨1, rfl⟩))
    rw [eta_fin_two (g : Matrix (Fin 2) (Fin 2) ℝ), mul_fin_two, mul_fin_two] at ha
    have hne : Real.exp 1 - Real.exp (-1) ≠ 0 :=
      sub_ne_zero.2 fun h ↦ by norm_num at h
    have h01 : g 0 1 = 0 := by
      have h : Real.exp 1 * g 0 1 = g 0 1 * Real.exp (-1) := by simpa using congrFun₂ ha 0 1
      exact (mul_eq_zero.1 (by linear_combination h :
        (Real.exp 1 - Real.exp (-1)) * g 0 1 = 0)).resolve_left hne
    have h10 : g 1 0 = 0 := by
      have h : Real.exp (-1) * g 1 0 = g 1 0 * Real.exp 1 := by simpa using congrFun₂ ha 1 0
      exact (mul_eq_zero.1 (by linear_combination -h :
        (Real.exp 1 - Real.exp (-1)) * g 1 0 = 0)).resolve_left hne
    have hdet := g.det_coe
    rw [det_fin_two, h10, mul_zero, sub_zero] at hdet
    have hsq : g 0 0 * g 0 0 = 1 := by
      have h := congrFun₂ ((mem_orthogonalGroup_iff _ _).1 hK) 0 0
      simpa [Matrix.mul_apply, h01] using h
    refine (mul_self_eq_one_iff.1 hsq).imp (fun h00 ↦ ?_) fun h00 ↦ ?_
    · have h11 : g 1 1 = 1 := by simpa [h00] using hdet
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · have h11 : g 1 1 = -1 := by linear_combination -hdet + g 1 1 * h00
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rintro (rfl | rfl)
    · exact ⟨by simp, one_mem _⟩
    · refine ⟨by simp [mem_orthogonalGroup_iff], Subgroup.mem_centralizer_iff.2 fun a _ ↦ ?_⟩
      rw [mul_neg, neg_mul, mul_one, one_mul]

/-- The subgroup `N₊` of the Iwasawa data is the upper unipotent group. -/
theorem mem_upperIwasawaData_Nplus_iff {g : SL₂} :
    g ∈ (upperIwasawaData I).Nplus ↔
      ∃ x : ℝ, (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := by
  rw [upperIwasawaData_Nplus, mem_upperIwasawaData_N_iff]

/-- **The minimal parabolic subgroup of `SL₂(ℝ)` is the group of upper triangular matrices.** -/
theorem mem_upperIwasawaData_minimalParabolic_iff {g : SL₂} :
    g ∈ (upperIwasawaData I).minimalParabolic ↔ g 1 0 = 0 := by
  rw [IwasawaData.mem_minimalParabolic]
  constructor
  · rintro ⟨m, hm, a, ha, n, hn, rfl⟩
    obtain ⟨t, ht⟩ := (mem_A_iff I).1 ha
    obtain ⟨x, hx⟩ := (mem_upperIwasawaData_Nplus_iff I).1 hn
    obtain rfl | rfl := (mem_upperIwasawaData_M_iff I).1 hm <;>
      simp [ht, hx]
  · intro h10
    have hdet := g.det_coe
    rw [det_fin_two, h10, mul_zero, sub_zero] at hdet
    have h00 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![g 0 0, g 0 1; 0, (g 0 0)⁻¹] := by
      rw [← eq_inv_of_mul_eq_one_right hdet, ← h10]
      exact eta_fin_two _
    -- `a = diag(|g₀₀|, |g₀₀|⁻¹)`, `n = [[1, g₀₁ / g₀₀], [0, 1]]`, and `m` is the sign of `g₀₀`.
    obtain ⟨a, ha⟩ : ∃ a : SL₂, (a : Matrix (Fin 2) (Fin 2) ℝ) = !![|g 0 0|, 0; 0, |g 0 0|⁻¹] :=
      ⟨.mk _ (by simp [det_fin_two, h00]), Matrix.SpecialLinearGroup.coe_mk _⟩
    obtain ⟨n, hn⟩ : ∃ n : SL₂, (n : Matrix (Fin 2) (Fin 2) ℝ) = !![1, g 0 1 / g 0 0; 0, 1] :=
      ⟨.mk _ (by simp [det_fin_two]), Matrix.SpecialLinearGroup.coe_mk _⟩
    obtain ⟨m, hm, hma⟩ : ∃ m ∈ (upperIwasawaData I).M,
        (m * a : Matrix (Fin 2) (Fin 2) ℝ) = !![g 0 0, 0; 0, (g 0 0)⁻¹] := by
      rcases abs_choice (g 0 0) with h | h
      · exact ⟨1, one_mem _, by simp [ha, h]⟩
      · exact ⟨-1, (mem_upperIwasawaData_M_iff I).2 (.inr rfl), by simp [ha, h]⟩
    have hman : ((m * a * n : SL₂) : Matrix (Fin 2) (Fin 2) ℝ) = g := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hma, hn, hg]
      simp [mul_div_cancel₀, h00]
    refine ⟨m, hm, a, (mem_A_iff I).2 ⟨Real.log |g 0 0|, ?_⟩, n,
      (mem_upperIwasawaData_Nplus_iff I).2 ⟨_, hn⟩,
      Matrix.SpecialLinearGroup.ext _ _ (congrFun₂ hman)⟩
    rw [ha, Real.exp_neg, Real.exp_log (abs_pos.2 h00)]

/-- The element `-1` of `P` is not in `A N`: the factor `M` is needed. -/
theorem neg_one_notMem_A_sup_N : (-1 : SL₂) ∉ (upperIwasawaData I).A ⊔ (upperIwasawaData I).N := by
  intro h
  have hM : (-1 : SL₂) ∈ (upperIwasawaData I).M := (mem_upperIwasawaData_M_iff I).2 (.inr rfl)
  have h1 := Subgroup.disjoint_def.1 (upperIwasawaData I).disjoint_K_A_sup_N
    ((upperIwasawaData I).M_le_K hM) h
  have h2 := congrArg (fun x : SL₂ ↦ x 0 0) h1
  norm_num at h2

end TauCeti.Lie.SL2
