/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The planar Kato equality and Codazzi-defect inequality

`OrthonormalBasis.planar_kato_identity_of_codazzi` states
`∑ᵢ (2 ⟪S, D eᵢ⟫_HS)² = 2 ⟪S, S⟫_HS · D.bilinearHilbertSchmidtEnergy`
for a symmetric trace-free endomorphism `S` of a real plane and a symmetric trace-free
endomorphism-valued map `D` satisfying `D u v = D v u`.

For the scalar second fundamental form `S = A` and its covariant derivative `D = ∇A` on a
minimal surface in ℝ³, this reads `|∇|A|²|² = 2 |A|² |∇A|²`. Hence
`|∇|A||² = |∇A|² / 2` wherever `A ≠ 0`, the sharp Kato equality used in the
surface-dimensional Simons formula. The energy uses the existing full two-slot tensor norm,
summed over an orthonormal basis in each input.

`OrthonormalBasis.planar_kato_le_of_codazzi_defect` replaces the equality when Codazzi holds
only up to a defect bounded by `Λ`: for every `ε > 0`,
`(1 - ε) ∑ᵢ (2 ⟪S, D eᵢ⟫_HS)² ≤ 2 |S|² |D|² + (40 / ε + 16) Λ² |S|²`.
Here `|S|² = ⟪S, S⟫_HS` and `|D|² = D.bilinearHilbertSchmidtEnergy`.
For the shape operator of a minimal surface in a curved ambient manifold, this is the Kato
estimate used in the surface Simons inequality, with ambient curvature controlling the defect.

## References

* R. Schoen, L. Simon and S.-T. Yau, *Curvature estimates for minimal hypersurfaces*,
  Acta Math. **134** (1975), 275–288, §1, equations (1.29)–(1.33), for the underlying sharp
  Kato estimate and its use in Simons' inequality (1.34).
  https://doi.org/10.1007/BF02392104

Adapted from Otis Chodosh's formalization in
`ForTauCeti/Analysis/InnerProductSpace/Trace/PlanarCodazzi.lean` in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory)
(commit `4f5bbcbfa5d49bbeb92fbcbf68f501a23bc56b0f`).
The Codazzi-defect inequality is adapted from Giada Franz's formalization in
`ForTauCeti/Analysis/InnerProductSpace/Trace/PlanarCodazziDefect.lean`
in ColdingMinicozziTheory (commit `0a9f5eea1f85be13ee1bf6afea32c007bcf37442`).
-/

public noncomputable section

open Module
open scoped InnerProductSpace

namespace OrthonormalBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem trace_eq_add_diagonal (b : OrthonormalBasis (Fin 2) ℝ V)
    (A : V →L[ℝ] V) :
    ⟪A (b 0), b 0⟫_ℝ + ⟪A (b 1), b 1⟫_ℝ = LinearMap.trace ℝ V A.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two]
  simp only [ContinuousLinearMap.coe_coe, real_inner_comm (A (b 0)), real_inner_comm (A (b 1))]

private theorem planar_coefficient_identity (a : Fin 2 → Fin 2 → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (ha : ∀ i j, a i j = a j i)
    (hatrace : a 0 0 + a 1 1 = 0) (htlast : ∀ i j k, t i j k = t i k j)
    (htfirst : ∀ i j k, t i j k = t j i k) (httrace : ∀ i, t i 0 0 + t i 1 1 = 0) :
    (∑ i, (2 * ∑ j, ∑ k, a j k * t i j k) ^ 2) =
      2 * (∑ i, ∑ j, a i j ^ 2) * (∑ i, ∑ j, ∑ k, t i j k ^ 2) := by
  have ha10 : a 1 0 = a 0 1 := ha 1 0
  have ha11 : a 1 1 = -a 0 0 := eq_neg_of_add_eq_zero_right hatrace
  have ht010 : t 0 1 0 = t 0 0 1 := htlast 0 1 0
  have ht011 : t 0 1 1 = -t 0 0 0 := eq_neg_of_add_eq_zero_right (httrace 0)
  have ht100 : t 1 0 0 = t 0 0 1 := (htfirst 1 0 0).trans ht010
  have ht101 : t 1 0 1 = -t 0 0 0 := (htfirst 1 0 1).trans ht011
  have ht110 : t 1 1 0 = -t 0 0 0 := (htlast 1 1 0).trans ht101
  have ht111 : t 1 1 1 = -t 0 0 1 := by
    rw [eq_neg_of_add_eq_zero_right (httrace 1), ht100]
  simp only [Fin.sum_univ_two, ha10, ha11, ht010, ht011, ht100, ht101, ht110, ht111]
  ring

/-- For a symmetric trace-free endomorphism `S` of a real plane and an endomorphism-valued
map `D` with symmetric trace-free values and `D u v = D v u`, the exact Kato contraction is
`∑ᵢ (2 ⟪S, D eᵢ⟫_HS)² = 2 ⟪S, S⟫_HS · D.bilinearHilbertSchmidtEnergy`.
For `S = A` and `D = ∇A` on a minimal surface in ℝ³, this gives
`|∇|A|²|² = 2 |A|² |∇A|²`, hence `|∇|A||² = |∇A|² / 2` wherever `A ≠ 0`. -/
theorem planar_kato_identity_of_codazzi (b : OrthonormalBasis (Fin 2) ℝ V)
    (S : V →L[ℝ] V) (D : V →L[ℝ] (V →L[ℝ] V)) (hS : S.toLinearMap.IsSymmetric)
    (hStrace : LinearMap.trace ℝ V S.toLinearMap = 0)
    (hD : ∀ w, (D w).toLinearMap.IsSymmetric)
    (hDtrace : ∀ w, LinearMap.trace ℝ V (D w).toLinearMap = 0)
    (hCodazzi : ∀ u v, D u v = D v u) :
    (∑ i, (2 * S.hilbertSchmidtInner (D (b i))) ^ 2) =
      2 * S.hilbertSchmidtInner S * D.bilinearHilbertSchmidtEnergy := by
  have h := planar_coefficient_identity
    (fun i j ↦ inner ℝ (S (b i)) (b j))
    (fun i j k ↦ inner ℝ (D (b i) (b j)) (b k))
    (fun i j ↦ (hS (b i) (b j)).trans (real_inner_comm _ _))
    ((trace_eq_add_diagonal b S).trans hStrace)
    (fun i j k ↦ (hD (b i) (b j) (b k)).trans (real_inner_comm _ _))
    (fun i j k ↦ congrArg (fun v ↦ inner ℝ v (b k)) (hCodazzi (b i) (b j)))
    (fun i ↦ (trace_eq_add_diagonal b (D (b i))).trans (hDtrace (b i)))
  simpa only [ContinuousLinearMap.hilbertSchmidtInner_eq_sum_sum_inner_mul_inner _ _ b b,
    ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_sum b b,
    ← b.sum_sq_inner_left, pow_two] using h

private theorem planar_coefficient_le (a b p q τ₁ τ₂ Λ ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hτ₁ : τ₁ ^ 2 ≤ Λ ^ 2) (hτ₂ : τ₂ ^ 2 ≤ Λ ^ 2) :
    2 * (1 - ε) * ((a * p + b * q) ^ 2 + (a * (q + τ₁) + b * (-p + τ₂)) ^ 2) ≤
      (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2 + (q + τ₁) ^ 2 + (-p + τ₂) ^ 2) +
        (10 / ε + 4) * (a ^ 2 + b ^ 2) * Λ ^ 2 := by
  have hW : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h1 : 0 ≤ 1 - ε := by linarith
  have key : ε * (2 * (1 - ε) * ((a * p + b * q) ^ 2 + (a * (q + τ₁) + b * (-p + τ₂)) ^ 2)) ≤
      ε * ((a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2 + (q + τ₁) ^ 2 + (-p + τ₂) ^ 2)) +
        (10 + 4 * ε) * (a ^ 2 + b ^ 2) * Λ ^ 2 := by
    have h5 : 0 ≤ (1 - ε) * (5 + 2 * ε) := mul_nonneg h1 (by linarith)
    nlinarith [mul_nonneg h1 (sq_nonneg (ε * (a * q - b * p) - 2 * (a * τ₁ + b * τ₂))),
      mul_nonneg hW (add_nonneg (sq_nonneg (ε * q + τ₁)) (sq_nonneg (ε * p - τ₂))),
      mul_nonneg (sq_nonneg ε) (sq_nonneg (a * p + b * q)),
      mul_nonneg (pow_nonneg hε.le 3) (sq_nonneg (a * q - b * p)),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 + 2 * ε) h1)
        (sq_nonneg (a * τ₂ - b * τ₁)),
      mul_nonneg (mul_nonneg h5 hW) (sub_nonneg.2 hτ₁),
      mul_nonneg (mul_nonneg h5 hW) (sub_nonneg.2 hτ₂),
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * ε + 4 * ε ^ 2) hW) (sq_nonneg Λ)]
  have hrhs : (10 / ε + 4) * (a ^ 2 + b ^ 2) * Λ ^ 2 * ε =
      (10 + 4 * ε) * (a ^ 2 + b ^ 2) * Λ ^ 2 := by
    field_simp
  nlinarith

private theorem planar_coefficient_le_of_defect (a : Fin 2 → Fin 2 → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → ℝ) (ha : ∀ i j, a i j = a j i)
    (hatrace : a 0 0 + a 1 1 = 0) (htlast : ∀ i j k, t i j k = t i k j)
    (httrace : ∀ i, t i 0 0 + t i 1 1 = 0) {Λ ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hdef : ∀ k, (t 1 0 k - t 0 1 k) ^ 2 ≤ Λ ^ 2) :
    (1 - ε) * ∑ i, (2 * ∑ j, ∑ k, a j k * t i j k) ^ 2 ≤
      2 * (∑ i, ∑ j, a i j ^ 2) * (∑ i, ∑ j, ∑ k, t i j k ^ 2) +
        (40 / ε + 16) * Λ ^ 2 * (∑ i, ∑ j, a i j ^ 2) := by
  have ha10 : a 1 0 = a 0 1 := ha 1 0
  have ha11 : a 1 1 = -a 0 0 := eq_neg_of_add_eq_zero_right hatrace
  have ht010 : t 0 1 0 = t 0 0 1 := htlast 0 1 0
  have ht011 : t 0 1 1 = -t 0 0 0 := eq_neg_of_add_eq_zero_right (httrace 0)
  have ht110 : t 1 1 0 = t 1 0 1 := htlast 1 1 0
  have ht111 : t 1 1 1 = -t 1 0 0 := eq_neg_of_add_eq_zero_right (httrace 1)
  have h₀ := hdef 0
  have h₁ := hdef 1
  rw [ht010] at h₀
  rw [ht011] at h₁
  have h := planar_coefficient_le (a 0 0) (a 0 1) (t 0 0 0) (t 0 0 1) (t 1 0 0 - t 0 0 1)
    (t 1 0 1 - -t 0 0 0) Λ ε hε hε₁ h₀ h₁
  simp only [Fin.sum_univ_two, ha10, ha11, ht010, ht011, ht110, ht111]
  linear_combination 8 * h

/-- **The planar Kato inequality with a Codazzi defect.** Let `S` be a symmetric trace-free
endomorphism of a real plane and `D` a linear map with symmetric trace-free values whose Codazzi
defect `D u v - D v u` is bounded by `Λ`. Then for `ε > 0`,
`(1 - ε) ∑ᵢ (2 ⟨S, D eᵢ⟩)² ≤ 2 |S|² |D|² + (40 / ε + 16) Λ² |S|²`. -/
theorem planar_kato_le_of_codazzi_defect (b : OrthonormalBasis (Fin 2) ℝ V)
    (S : V →L[ℝ] V) (D : V →L[ℝ] (V →L[ℝ] V)) (hS : S.toLinearMap.IsSymmetric)
    (hStrace : LinearMap.trace ℝ V S.toLinearMap = 0)
    (hD : ∀ w, (D w).toLinearMap.IsSymmetric)
    (hDtrace : ∀ w, LinearMap.trace ℝ V (D w).toLinearMap = 0) {Λ ε : ℝ} (hε : 0 < ε)
    (hdef : ∀ u v w, |⟪D u v - D v u, w⟫_ℝ| ≤ Λ * (‖u‖ * ‖v‖ * ‖w‖)) :
    (1 - ε) * ∑ i, (2 * S.hilbertSchmidtInner (D (b i))) ^ 2 ≤
      2 * S.hilbertSchmidtInner S * D.bilinearHilbertSchmidtEnergy +
        (40 / ε + 16) * Λ ^ 2 * S.hilbertSchmidtInner S := by
  by_cases hε₁ : ε ≤ 1
  swap
  · apply le_trans (b := 0)
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hS₀ := S.hilbertSchmidtInner_self_nonneg
      have hD₀ := D.bilinearHilbertSchmidtEnergy_nonneg
      positivity
  have hdef' (k : Fin 2) :
      (⟪D (b 1) (b 0), b k⟫_ℝ - ⟪D (b 0) (b 1), b k⟫_ℝ) ^ 2 ≤ Λ ^ 2 := by
    rw [← inner_sub_left]
    have h := hdef (b 1) (b 0) (b k)
    simp only [b.orthonormal.1, mul_one] at h
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have h := planar_coefficient_le_of_defect
    (fun i j ↦ ⟪S (b i), b j⟫_ℝ)
    (fun i j k ↦ ⟪D (b i) (b j), b k⟫_ℝ)
    (fun i j ↦ (hS (b i) (b j)).trans (real_inner_comm _ _))
    ((trace_eq_add_diagonal b S).trans hStrace)
    (fun i j k ↦ (hD (b i) (b j) (b k)).trans (real_inner_comm _ _))
    (fun i ↦ (trace_eq_add_diagonal b (D (b i))).trans (hDtrace (b i))) hε hε₁ hdef'
  simpa only [ContinuousLinearMap.hilbertSchmidtInner_eq_sum_sum_inner_mul_inner _ _ b b,
    ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_sum b b,
    ← b.sum_sq_inner_left, pow_two] using h

end OrthonormalBasis
