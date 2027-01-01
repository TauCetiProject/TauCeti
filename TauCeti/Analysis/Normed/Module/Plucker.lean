/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.Analysis.Normed.Module.IntegralVectors
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Norm bounds for Plücker coordinates

The Plücker coordinates of an independent family of integer vectors have
maximum norm at least one. Expansion along a new vector bounds the increase
in this norm. If two frames span the same subspace, every linear map
preserves the order of their norms in Plücker coordinates.
-/

public section

open Set Set.powersetCard

namespace TauCeti

variable {ι : Type*} [LinearOrder ι] {k : ℕ}

/-- The Plücker coordinates of a family of integer vectors are integers. -/
theorem isIntegralVector_plucker {v : Fin k → ι → ℝ} (h : ∀ i, IsIntegralVector (v i)) :
    IsIntegralVector (plucker v) := by
  choose z hz using fun i ↦ isIntegralVector_iff.mp (h i)
  have he : (fun i j ↦ Int.castRingHom ℝ (z i j)) = v := by
    funext i j
    simpa only [Int.coe_castRingHom] using hz i j
  apply isIntegralVector_iff.mpr
  intro s
  refine ⟨plucker z s, ?_⟩
  rw [← he, plucker_map, Int.coe_castRingHom]

variable [Fintype ι]

/-- Every integral basis has some minor of absolute value at least one. -/
theorem one_le_norm_plucker {v : Fin k → ι → ℝ} (h : ∀ i, IsIntegralVector (v i))
    (hv : LinearIndependent ℝ v) : 1 ≤ ‖plucker v‖ := by
  obtain ⟨n, hn⟩ := (isIntegralVector_plucker h).exists_nat_norm
  have hn' := norm_pos_iff.mpr ((plucker_ne_zero_iff v).mpr hv)
  rw [hn] at hn' ⊢
  have hn0 : 0 < n := by exact_mod_cast hn'
  exact_mod_cast Nat.succ_le_of_lt hn0

/-- The Plücker coordinates of a single vector have norm at most its norm. -/
theorem norm_plucker_singleton_le (x : ι → ℝ) :
    ‖plucker (fun _ : Fin 1 ↦ x)‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro r
  obtain ⟨i, rfl⟩ := ofSingleton.surjective r
  rw [plucker_ofSingleton]
  exact norm_le_pi_norm x i

/-- Expansion along a new vector bounds the increase in the Plücker norm. -/
theorem norm_plucker_cons_le (x : ι → ℝ) (v : Fin k → ι → ℝ) :
    ‖plucker (Fin.cons x v)‖ ≤ (k + 1 : ℝ) * (‖x‖ * ‖plucker v‖) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro r
  rw [plucker_apply, Matrix.det_succ_row_zero]
  apply (norm_sum_le _ _).trans
  have hsum : ∑ _ : Fin (k + 1), ‖x‖ * ‖plucker v‖ =
      (k + 1 : ℝ) * (‖x‖ * ‖plucker v‖) := by
    simp [nsmul_eq_mul]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i _
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Matrix.of_apply,
    Fin.cons_zero]
  apply mul_le_mul (norm_le_pi_norm x _) _ (norm_nonneg _) (norm_nonneg _)
  let e := (Fin.succAboveOrderEmb i).trans (ofFinEmbEquiv.symm r)
  have ht := norm_le_pi_norm (plucker v) (ofFinEmbEquiv e)
  rw [plucker_apply, Equiv.symm_apply_apply] at ht
  let w : Fin (k + 1) → ι → ℝ := Fin.cons x v
  have hd :
      (Matrix.of fun a b ↦ w a (ofFinEmbEquiv.symm r b)).submatrix
        Fin.succ i.succAbove = Matrix.of fun a b ↦ v a (e b) := by
    ext a b
    simp [w, e]
  rw [hd]
  exact ht

variable {K : Type*} [NormedField K]

/-- Suppose the second family lies in the span of the first. A bound with factor `C`
at a map `T` where the first Plücker norm is positive then holds at every map `U`. -/
theorem norm_plucker_comp_le_mul_of_le_mul {v w : Fin k → ι → K} {C : ℝ}
    {T : (ι → K) →ₗ[K] (ι → K)} (hs : range w ⊆ Submodule.span K (range v))
    (hp : 0 < ‖plucker (T ∘ v)‖) (hle : ‖plucker (T ∘ v)‖ ≤ C * ‖plucker (T ∘ w)‖)
    (U : (ι → K) →ₗ[K] (ι → K)) : ‖plucker (U ∘ v)‖ ≤ C * ‖plucker (U ∘ w)‖ := by
  obtain ⟨c, hc⟩ := exists_plucker_eq_smul hs
  rw [hc, norm_smul, ← mul_assoc] at hle
  rw [hc, norm_smul, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_of_le_mul_right₀ hp hle)

/-- A linear transformation preserves the comparison between the norms
of Plücker coordinates when the second family lies in the span of the first. -/
theorem norm_plucker_comp_le_of_le {v w : Fin k → ι → K}
    (h : range w ⊆ Submodule.span K (range v)) (hle : ‖plucker v‖ ≤ ‖plucker w‖)
    (T : (ι → K) →ₗ[K] (ι → K)) :
    ‖plucker (T ∘ v)‖ ≤ ‖plucker (T ∘ w)‖ := by
  by_cases hv : LinearIndependent K v
  · have hp := norm_pos_iff.mpr ((plucker_ne_zero_iff v).mpr hv)
    simpa using norm_plucker_comp_le_mul_of_le_mul (T := LinearMap.id) (C := 1) h
      (by simpa using hp) (by simpa using hle) T
  have hz : plucker (T ∘ v) = 0 := by
    by_contra hne
    exact hv (LinearIndependent.of_comp T ((plucker_ne_zero_iff _).mp hne))
  rw [hz, norm_zero]
  exact norm_nonneg _

end TauCeti
