/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Real ℓ¹ embeddings by sign grids

The signed sums with the first sign fixed to one give a linear isometric embedding of
real ℓ¹ of dimension `n + 1` into the supremum space on `Fin n → Bool`, which has `2 ^ n`
coordinates. Thus uniform containment of finite real supremum spaces implies uniform
containment of finite real ℓ¹ spaces with the same distortion.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 60–61, and §7.3, pp. 96–98.
-/

public noncomputable section

open scoped BigOperators

namespace TauCeti

/-- Fixing the first sign does not change the maximum absolute signed sum of real
coefficients: it is their ℓ¹ norm. -/
theorem pi_norm_signed_sum_eq_sum_abs {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ‖fun ε : Fin n → Bool ↦ x 0 + ∑ i, (if ε i then (1 : ℝ) else -1) * x i.succ‖ =
      ∑ i, |x i| := by
  let F := fun ε : Fin n → Bool ↦ x 0 + ∑ i, (if ε i then (1 : ℝ) else -1) * x i.succ
  have hupper : ‖F‖ ≤ ∑ i, |x i| := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr
    intro ε
    calc
      ‖F ε‖ ≤ ‖x 0‖ + ∑ i, ‖(if ε i then (1 : ℝ) else -1) * x i.succ‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ = ∑ i, |x i| := by
        simp only [norm_mul, Real.norm_eq_abs]
        have hsign (i : Fin n) : |if ε i then (1 : ℝ) else -1| = 1 := by
          split_ifs <;> norm_num
        simp [hsign, Fin.sum_univ_succ]
  let ε : Fin n → Bool := fun i ↦ decide (0 ≤ x i.succ)
  have hpos : ∀ i, (if ε i then (1 : ℝ) else -1) * x i.succ = |x i.succ| := by
    intro i
    by_cases hi : 0 ≤ x i.succ
    · simp [ε, hi, abs_of_nonneg hi]
    · simp [ε, hi, abs_of_neg (lt_of_not_ge hi)]
  have hneg : ∀ i, (if !ε i then (1 : ℝ) else -1) * x i.succ = -|x i.succ| := by
    intro i
    cases h : ε i <;> simpa [h] using congrArg Neg.neg (hpos i)
  apply le_antisymm hupper
  rw [Fin.sum_univ_succ]
  by_cases hx : 0 ≤ x 0
  · have h := norm_le_pi_norm F ε
    simpa only [F, hpos, Real.norm_eq_abs, abs_of_nonneg hx,
      abs_of_nonneg (add_nonneg hx (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] using h
  · have h := norm_le_pi_norm F (fun i ↦ !ε i)
    simp only [F, hneg, Finset.sum_neg_distrib, Real.norm_eq_abs] at h
    rw [abs_of_nonpos (by linarith [Finset.sum_nonneg (fun i : Fin n ↦
      fun (_ : i ∈ Finset.univ) ↦ abs_nonneg (x i.succ))])] at h
    rw [abs_of_neg (lt_of_not_ge hx)]
    linarith

/-- The real sign-grid embedding of ℓ¹ of dimension `n + 1` into a supremum space
with `2 ^ n` coordinates. The first coefficient always has sign one. -/
def l1SignEmbedding (n : ℕ) :
    PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ) →ₗᵢ[ℝ] ((Fin n → Bool) → ℝ) where
  toFun x ε := x 0 + ∑ i, (if ε i then (1 : ℝ) else -1) * x i.succ
  map_add' x y := by
    ext ε
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]
    ring
  map_smul' c x := by
    ext ε
    simp [PiLp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_left_comm]
  norm_map' x := by
    simpa only [PiLp.norm_eq_of_L1, Real.norm_eq_abs, LinearMap.coe_mk, AddHom.coe_mk]
      using pi_norm_signed_sum_eq_sum_abs x.ofLp

/-- The coordinates of the sign-grid embedding. -/
@[simp]
theorem l1SignEmbedding_apply (n : ℕ) (x : PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ))
    (ε : Fin n → Bool) :
    l1SignEmbedding n x ε = x 0 + ∑ i, (if ε i then (1 : ℝ) else -1) * x i.succ := (rfl)

/-- Real ℓ¹ of dimension `n + 1` embeds isometrically into real ℓ∞ of dimension `2 ^ n`. -/
theorem nonempty_linearIsometry_piLp_one_fin (n : ℕ) :
    Nonempty (PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ) →ₗᵢ[ℝ] (Fin (2 ^ n) → ℝ)) := by
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)
  let R := (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin n → Bool ↦ ℝ) e).toLinearMap
  have hR : Isometry R := (IsometryEquiv.piCongrLeft' e).isometry
  exact ⟨(R.toLinearIsometry hR).comp (l1SignEmbedding n)⟩

/-- Containment of the real supremum space of dimension `2 ^ n` implies containment of
real ℓ¹ of dimension `n + 1`, with the same distortion and positive lower scales. -/
theorem exists_continuousLinearMap_piLp_one_of_fin_pi {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ} {n : ℕ}
    (h : ∃ b : ℝ, 0 < b ∧ ∃ T : (Fin (2 ^ n) → ℝ) →L[ℝ] E,
      ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖) :
    ∃ b : ℝ, 0 < b ∧ ∃ T : PiLp 1 (fun _ : Fin (n + 1) ↦ ℝ) →L[ℝ] E,
      ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖ := by
  obtain ⟨J⟩ := nonempty_linearIsometry_piLp_one_fin n
  obtain ⟨b, hb, T, hT⟩ := h
  refine ⟨b, hb, T.comp J.toContinuousLinearMap, fun x ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    J.norm_map] using hT (J x)

/-- Uniform containment of finite real supremum spaces implies uniform containment of
finite real ℓ¹ spaces, with the same distortion and positive lower scales. -/
theorem exists_continuousLinearMap_piLp_one_of_forall_fin_pi {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D : ℝ}
    (h : ∀ m : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ T : (Fin m → ℝ) →L[ℝ] E,
      ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖) (n : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∃ T : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] E,
      ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖ := by
  cases n with
  | zero => exact ⟨1, zero_lt_one, 0, fun x ↦ by simp [PiLp.norm_eq_of_L1]⟩
  | succ n => exact exists_continuousLinearMap_piLp_one_of_fin_pi (h (2 ^ n))

end TauCeti
