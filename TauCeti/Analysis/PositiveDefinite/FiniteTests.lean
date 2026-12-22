/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Toeplitz
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.Matrix.Order

/-!
# Finite tests for positive-definite sequences

The quantifier over all sizes in
`isPositiveDefiniteSub_iff_forall_posSemidef_toeplitzSection` is essential. Even a normalized,
conjugate-symmetric sequence of finite support can pass any prescribed initial segment of
the tests with strictly positive definite sections and still fail to be positive definite.

For each positive integer `d`, take the sequence with value `1` at zero, `9/10` out to distance
`2d` and zero beyond. Its sections through size `2d + 1` are sums of a positive multiple of
the identity and a positive semidefinite constant matrix. Sampling at multiples of `d`
recovers the case `d = 1`, whose fourth section has eigenvalue `(29 - 9√17) / 20 < 0`.
-/

open Matrix ComplexConjugate
open scoped ComplexOrder

namespace TauCeti

/-- The unit mass at zero gives the identity at every size. -/
example (n : ℕ) : toeplitzSection (Pi.single (0 : ℤ) 1) n = 1 := by
  ext i j
  simp [Pi.single_apply, sub_eq_zero, Matrix.one_apply, Fin.ext_iff]

/-- Every sequence gives the empty matrix at size zero. -/
example (φ : ℤ → ℂ) : toeplitzSection φ 0 = 0 := Subsingleton.elim _ _

private noncomputable def plateau (d : ℕ) (k : ℤ) : ℂ :=
  if k = 0 then 1 else if |k| ≤ 2 * (d : ℤ) then 9 / 10 else 0

private lemma toeplitzSection_plateau {d m : ℕ} (hm : m ≤ 2 * d + 1) :
    toeplitzSection (plateau d) m =
      (1 / 10 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) +
        Matrix.of (fun _ _ ↦ (9 / 10 : ℂ)) := by
  ext i j
  have h : |(i : ℤ) - j| ≤ 2 * (d : ℤ) := abs_le.mpr (by constructor <;> omega)
  simp [plateau, h, sub_eq_zero, Matrix.one_apply, Fin.ext_iff]
  split <;> norm_num

private lemma posDef_toeplitzSection_plateau {d m : ℕ} (hm : m ≤ 2 * d + 1) :
    (toeplitzSection (plateau d) m).PosDef := by
  rw [toeplitzSection_plateau hm]
  exact (PosDef.one.smul (by simp : (0 : ℂ) < 1 / 10)).add_posSemidef
    (posSemidef_const_of_nonneg (c := (9 / 10 : ℂ)) (by positivity))

/-- The first section has least eigenvalue one. -/
example : IsLeast (spectrum ℂ (toeplitzSection (plateau 1) 1)) 1 := by
  have h : toeplitzSection (plateau 1) 1 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [plateau]
  rw [h, spectrum.one_eq]
  exact isLeast_singleton

/-- From size two through size `2d + 1` the least eigenvalue is exactly `1/10`.
For `d = 1` these are the second and third sections. -/
example {d m : ℕ} (h₂ : 2 ≤ m) (hm : m ≤ 2 * d + 1) :
    IsLeast (spectrum ℂ (toeplitzSection (plateau d) m)) (1 / 10) := by
  let C : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun _ _ ↦ 9 / 10
  have hC : C.PosSemidef := posSemidef_const_of_nonneg (c := (9 / 10 : ℂ)) (by positivity)
  have hdet : C.det = 0 :=
    det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp) rfl
  have hz : (0 : ℂ) ∈ spectrum ℂ C := by
    simp [spectrum.zero_mem_iff, isUnit_iff_isUnit_det, hdet]
  rw [toeplitzSection_plateau hm, ← Algebra.algebraMap_eq_smul_one]
  constructor
  · simpa only [zero_add] using (spectrum.add_mem_add_iff (s := (1 / 10 : ℂ))).mpr hz
  · intro z hz'
    have h : z - 1 / 10 ∈ spectrum ℂ C := by
      rw [← spectrum.add_mem_add_iff (s := (1 / 10 : ℂ)), sub_add_cancel]
      exact hz'
    exact sub_nonneg.mp ((posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hC).2 h)

private lemma mem_spectrum_toeplitzSection_plateau_four :
    (((29 - 9 * Real.sqrt 17) / 20 : ℝ) : ℂ) ∈
      spectrum ℂ (toeplitzSection (plateau 1) 4) := by
  -- On vectors (1,t,t,1) the eigenvector equation reduces to 2t² - t - 2 = 0.
  let t : ℂ := (1 - (Real.sqrt 17 : ℂ)) / 4
  have hs : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![1, t, t, 1], ?_, ?_⟩
  · intro h
    simpa using congrFun h 0
  · funext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_succ, plateau, t] <;>
      first | ring1 | linear_combination (-9 / 80 : ℂ) * hs

private lemma not_posSemidef_toeplitzSection_plateau_four :
    ¬ (toeplitzSection (plateau 1) 4).PosSemidef := by
  intro h
  have hneg : (29 - 9 * Real.sqrt 17) / 20 < 0 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), Real.sqrt_nonneg 17]
  exact hneg.not_ge (Complex.zero_le_real.mp
    ((posSemidef_iff_isHermitian_and_spectrum_nonneg.mp h).2
      mem_spectrum_toeplitzSection_plateau_four))

/-- No finite bound on the sizes tested suffices for positive definiteness on `ℤ`, even
for normalized, conjugate-symmetric sequences of finite support and even if the tested
sections are all strictly positive definite. -/
public theorem exists_posDef_toeplitzSection_and_not_isPositiveDefiniteSub (n : ℕ) :
    ∃ φ : ℤ → ℂ, φ 0 = 1 ∧ (∀ k, φ (-k) = conj (φ k)) ∧ (Function.support φ).Finite ∧
      (∀ m ≤ n, (toeplitzSection φ m).PosDef) ∧ ¬ IsPositiveDefiniteSub φ := by
  let d := n + 1
  refine ⟨plateau d, by simp [plateau], ?_, ?_, ?_, ?_⟩
  · intro k
    simp [plateau]
    split_ifs <;> simp [map_ofNat]
  · refine (Set.finite_Icc (-(2 * (d : ℤ))) (2 * (d : ℤ))).subset fun k hk ↦ ?_
    apply abs_le.mp
    by_contra h
    have : k ≠ 0 := by rintro rfl; simp at h
    exact hk (by simp [plateau, this, h])
  · exact fun m hm ↦ posDef_toeplitzSection_plateau (by omega)
  · intro h
    have hd : 0 < (d : ℤ) := by omega
    have heq : (fun k : ℤ ↦ plateau d ((d : ℤ) • k)) = plateau 1 := by
      funext k
      have hle : |(d : ℤ) * k| ≤ 2 * (d : ℤ) ↔ |k| ≤ 2 := by
        rw [abs_mul, abs_of_pos hd, mul_comm 2, mul_le_mul_iff_right₀ hd]
      simp [plateau, -abs_mul, hle]
    have h' := h.comp_smul (d : ℤ)
    rw [heq] at h'
    exact not_posSemidef_toeplitzSection_plateau_four (h'.posSemidef_toeplitzSection 4)

end TauCeti
