/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Geometry.Group.Anosov
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Opposition invariance of Anosov representations

For a representation `ρ : Γ →* GL_d(𝕜)` over `ℝ` or `ℂ`, `ρ` is `k`-Anosov exactly when it is
`(d - k)`-Anosov. The key point is that the singular values of `g⁻¹` are the reciprocals of the
singular values of `g` in reverse order, so `singularValueGap k g⁻¹ = singularValueGap (d - k) g`.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Group.Generators

section MatrixLemmas

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Conjugating a reversed diagonal matrix by the reversal permutation matrix yields the diagonal
matrix with the reciprocal entries in the original order. -/
theorem permutationUnitary_rev_conj_diagonal (s : Fin d → ℝ) :
    (Matrix.permutationUnitary (R := 𝕜) Fin.revPerm).val *
        diagonal (fun i : Fin d ↦ (((s (Fin.rev i))⁻¹ : ℝ) : 𝕜)) *
        (Matrix.permutationUnitary (R := 𝕜) Fin.revPerm).val =
      diagonal (fun i : Fin d ↦ (((s i)⁻¹ : ℝ) : 𝕜)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.coe_permutationUnitary_apply]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · by_cases h : i = j <;> simp [h, eq_comm]
  · intro k _hk hki
    simp [hki]
  · intro h
    simp at h

private theorem diagonal_inv_ofReal (s : Fin d → ℝ) (hs : ∀ i, 0 < s i) :
    (diagonal (fun i : Fin d ↦ ((s i : ℝ) : 𝕜)))⁻¹ =
      diagonal (fun i : Fin d ↦ (((s i)⁻¹ : ℝ) : 𝕜)) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  have hne : s i ≠ 0 := (hs i).ne'
  norm_cast
  exact mul_inv_cancel₀ hne

private theorem coe_inv_unitaryGroup (U : Matrix.unitaryGroup (Fin d) 𝕜) :
    ((U⁻¹ : Matrix.unitaryGroup (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜) =
      (U : Matrix (Fin d) (Fin d) 𝕜)⁻¹ := by
  simp [Matrix.UnitaryGroup.coe_nonsing_inv]

private theorem singularValues_inv (g : GL (Fin d) 𝕜) (i : Fin d) :
    (toEuclideanLin ((g⁻¹ : GL (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜)).singularValues i =
      1 / (toEuclideanLin (g : Matrix (Fin d) (Fin d) 𝕜)).singularValues (Fin.rev i) := by
  let A : Matrix (Fin d) (Fin d) 𝕜 := (g : Matrix (Fin d) (Fin d) 𝕜)
  let s : Fin d → ℝ := fun j ↦ (toEuclideanLin A).singularValues j
  have hs_pos : ∀ j, 0 < s j := by
    intro j
    have h := Matrix.singularValues_toEuclideanLin_pos (A := A) g.det_ne_zero
      (i := (j : ℕ)) (by simp)
    simpa [s] using h
  obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  have hUV' : A = (U : Matrix (Fin d) (Fin d) 𝕜) *
      diagonal (fun j : Fin d ↦ ((s j : ℝ) : 𝕜)) * (V : Matrix (Fin d) (Fin d) 𝕜) := by
    simpa [s] using hUV
  let D : Matrix (Fin d) (Fin d) 𝕜 := diagonal (fun j : Fin d ↦ ((s j : ℝ) : 𝕜))
  let D' : Matrix (Fin d) (Fin d) 𝕜 :=
    diagonal (fun j : Fin d ↦ (((s (Fin.rev j))⁻¹ : ℝ) : 𝕜))
  let P : Matrix.unitaryGroup (Fin d) 𝕜 := Matrix.permutationUnitary (R := 𝕜) Fin.revPerm
  have hDinv : D⁻¹ = P.val * D' * P.val := by
    rw [show D = diagonal (fun j : Fin d ↦ ((s j : ℝ) : 𝕜)) from rfl,
      diagonal_inv_ofReal s hs_pos]
    exact (permutationUnitary_rev_conj_diagonal s).symm
  have hAinv : A⁻¹ = (V : Matrix (Fin d) (Fin d) 𝕜)⁻¹ * D⁻¹ *
      (U : Matrix (Fin d) (Fin d) 𝕜)⁻¹ := by
    rw [hUV', Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [D, Matrix.mul_assoc]
  have hform : A⁻¹ = (V⁻¹ * P).val * D' * (P * U⁻¹).val := by
    rw [hAinv, hDinv, ← coe_inv_unitaryGroup V, ← coe_inv_unitaryGroup U]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]
  have hsanti : Antitone s := by
    intro i j hij
    simpa [s] using (toEuclideanLin A).singularValues_antitone hij
  have hanti : Antitone (fun j : Fin d ↦ (s (Fin.rev j))⁻¹) := by
    intro i j hij
    exact inv_anti₀ (hs_pos (Fin.rev i)) (hsanti (Fin.rev_le_rev.mpr hij))
  have hginv : ((g⁻¹ : GL (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜) = A⁻¹ := by
    simp [A]
  have hSVD := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (A := (V⁻¹ * P).val * D' * (P * U⁻¹).val)
    (d := fun j : Fin d ↦ (s (Fin.rev j))⁻¹)
    (fun j ↦ inv_nonneg.2 (hs_pos (Fin.rev j)).le)
    hanti (V⁻¹ * P) (P * U⁻¹) (by rfl) i
  rw [hginv, hform]
  simpa [s, one_div] using hSVD

private theorem singularValues_inv_nat (g : GL (Fin d) 𝕜) {i : ℕ} (hi : i < d) :
    (toEuclideanLin ((g⁻¹ : GL (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜)).singularValues i =
      1 / (toEuclideanLin (g : Matrix (Fin d) (Fin d) 𝕜)).singularValues (d - 1 - i) := by
  have h := singularValues_inv g (⟨i, hi⟩ : Fin d)
  rw [show d - 1 - i = d - (i + 1) by omega]
  simpa [Fin.rev] using h

/-- **Duality of singular-value gaps**: replacing a matrix by its inverse reverses the order of
the singular values, so the `k`-th gap of `g⁻¹` is the `(d - k)`-th gap of `g`. -/
theorem singularValueGap_inv (g : GL (Fin d) 𝕜) (k : ℕ) :
    singularValueGap k g⁻¹ = singularValueGap (d - k) g := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst k
    have hcard : Fintype.card (Fin d) ≤ d := by simp
    rw [singularValueGap_zero, show d - 0 = d by omega, singularValueGap_of_card_le hcard]
  · rcases lt_or_ge k d with hklt | hkge
    · have hklt' : k < Fintype.card (Fin d) := by simpa using hklt
      have hdklt : d - k < Fintype.card (Fin d) := by
        simp
        omega
      rw [singularValueGap_eq_log_sub_log hklt', singularValueGap_eq_log_sub_log hdklt]
      have h1 := singularValues_inv_nat g (i := k - 1) (by omega)
      have h2 := singularValues_inv_nat g (i := k) hklt
      rw [show d - 1 - (k - 1) = d - k by omega] at h1
      rw [show d - 1 - k = d - k - 1 by omega] at h2
      rw [h1, h2, one_div, one_div, Real.log_inv, Real.log_inv]
      ring
    · have hcard : Fintype.card (Fin d) ≤ k := by simpa using hkge
      have hsub : d - k = 0 := Nat.sub_eq_zero_of_le hkge
      simp only [singularValueGap_of_card_le hcard, hsub, singularValueGap_zero]

end MatrixLemmas

section Anosov

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {Γ ι : Type*} [Group Γ]

/-- **Opposition invariance of `k`-Anosov representations**: over `ℝ` or `ℂ`, a representation
`ρ : Γ →* GL_d(𝕜)` is `k`-Anosov exactly when it is `(d - k)`-Anosov. -/
theorem isKAnosov_iff_opposition (S : Group.Generators Γ ι) (ρ : Γ →* GL (Fin d) 𝕜) (k : ℕ) :
    S.IsKAnosov k ρ ↔ S.IsKAnosov (d - k) ρ := by
  constructor
  · intro h
    obtain ⟨c, hc, C, hC, hgap⟩ := isKAnosov_iff.1 h
    refine isKAnosov_iff.2 ⟨c, hc, C, hC, fun γ ↦ ?_⟩
    have h1 := hgap γ⁻¹
    rw [S.wordLength_inv, map_inv, singularValueGap_inv] at h1
    exact h1
  · intro h
    obtain ⟨c, hc, C, hC, hgap⟩ := isKAnosov_iff.1 h
    refine isKAnosov_iff.2 ⟨c, hc, C, hC, fun γ ↦ ?_⟩
    have h1 := hgap γ⁻¹
    rw [S.wordLength_inv, map_inv] at h1
    have hgapk : singularValueGap (d - k) ((ρ γ)⁻¹) = singularValueGap k (ρ γ) := by
      have h2 := singularValueGap_inv (g := (ρ γ)⁻¹) k
      rw [inv_inv] at h2
      exact h2.symm
    rwa [hgapk] at h1

end Anosov

end Group.Generators

end

end
