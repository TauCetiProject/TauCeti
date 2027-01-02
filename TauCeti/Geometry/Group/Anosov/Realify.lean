/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Matrix
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Geometry.Group.Anosov
public import TauCeti.LinearAlgebra.Complex.Realification
public import TauCeti.LinearAlgebra.Matrix.Realify

/-!
# Realification comparison for `k`-Anosov representations

For a complex representation `ρ : Γ →* GL_d(ℂ)`, its realification
`ρ.realify : Γ →* GL_{2d}(ℝ)` is `2k`-Anosov exactly when `ρ` is `k`-Anosov.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup TauCeti

namespace Group.Generators

variable {d : ℕ}

private def halfIndex (j : Fin (2 * d)) : Fin d :=
  ⟨j.val / 2, by omega⟩

private theorem complexRealSumIndexEquiv_symm_apply (j : Fin (2 * d)) :
    (complexRealSumIndexEquiv d).symm j =
      if j.val % 2 = 0 then Sum.inl (halfIndex j) else Sum.inr (halfIndex j) := by
  apply (complexRealSumIndexEquiv d).injective
  rw [Equiv.apply_symm_apply]
  ext
  split_ifs with h
  · rw [complexRealSumIndexEquiv_inl, complexRealIndexEquiv_apply_val]
    simp [halfIndex]
    omega
  · rw [complexRealSumIndexEquiv_inr, complexRealIndexEquiv_apply_val]
    simp [halfIndex]
    omega

private theorem realify_diagonal_ofReal (s : Fin d → ℝ) :
    (diagonal (fun i : Fin d ↦ ((s i : ℝ) : ℂ))).realify =
      diagonal (fun x : Fin d ⊕ Fin d ↦ Sum.elim s s x) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> by_cases h : i = j <;> simp [h]

private theorem realify_mem_unitaryGroup (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ).realify ∈ Matrix.unitaryGroup (Fin d ⊕ Fin d) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h := (Matrix.realify_mem_orthogonalGroup_iff
    (A := (U : Matrix (Fin d) (Fin d) ℂ))).mpr U.property
  rw [Matrix.mem_orthogonalGroup_iff] at h
  simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem singularValues_realify (g : GL (Fin d) ℂ) (j : Fin (2 * d)) :
    (toEuclideanLin ((Matrix.GeneralLinearGroup.realify (Fin d) ℂ g : GL (Fin d ⊕ Fin d) ℝ) :
      Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).singularValues j =
      (toEuclideanLin (g : Matrix (Fin d) (Fin d) ℂ)).singularValues (j.val / 2) := by
  let A : Matrix (Fin d) (Fin d) ℂ := (g : Matrix (Fin d) (Fin d) ℂ)
  let s : Fin d → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ (toEuclideanLin A).singularValues_nonneg i
  have hs_anti : Antitone s := fun i j hij ↦ (toEuclideanLin A).singularValues_antitone hij
  obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  have hUV' : A = (U : Matrix (Fin d) (Fin d) ℂ) *
      diagonal (fun i : Fin d ↦ ((s i : ℝ) : ℂ)) * (V : Matrix (Fin d) (Fin d) ℂ) := by
    simpa [s] using hUV
  let UR : Matrix.unitaryGroup (Fin d ⊕ Fin d) ℝ :=
    ⟨(U : Matrix (Fin d) (Fin d) ℂ).realify, realify_mem_unitaryGroup U⟩
  let VR : Matrix.unitaryGroup (Fin d ⊕ Fin d) ℝ :=
    ⟨(V : Matrix (Fin d) (Fin d) ℂ).realify, realify_mem_unitaryGroup V⟩
  let D : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    diagonal (fun x : Fin d ⊕ Fin d ↦ Sum.elim s s x)
  have hreal : A.realify = (UR : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) * D *
      (VR : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
    rw [hUV', Matrix.realify_mul, Matrix.realify_mul, realify_diagonal_ofReal]
  have hnorm (k : Fin (2 * d)) :
      ‖Sum.elim s s ((complexRealSumIndexEquiv d).symm k)‖ = s (halfIndex k) := by
    rw [complexRealSumIndexEquiv_symm_apply]
    split_ifs <;> simp [halfIndex, Real.norm_of_nonneg (hs_nonneg _)]
  have hanti : Antitone fun k : Fin (2 * d) ↦
      ‖Sum.elim s s ((complexRealSumIndexEquiv d).symm k)‖ := by
    intro k l hkl
    change ‖Sum.elim s s ((complexRealSumIndexEquiv d).symm l)‖ ≤
      ‖Sum.elim s s ((complexRealSumIndexEquiv d).symm k)‖
    rw [hnorm k, hnorm l]
    exact hs_anti (by
      change (halfIndex k).val ≤ (halfIndex l).val
      exact Nat.div_le_div_right hkl)
  have hdiag : (toEuclideanLin D).singularValues j = s (halfIndex j) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    have h := Matrix.singularValues_toLin_diagonal
      (EuclideanSpace.basisFun (Fin d ⊕ Fin d) ℝ) (Sum.elim s s)
      (complexRealSumIndexEquiv d).symm hanti j
    simpa [D, halfIndex, hnorm j] using h
  have hsv : (toEuclideanLin A.realify).singularValues j = s (halfIndex j) := by
    rw [hreal]
    rw [show (UR : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) * D *
        (VR : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) =
        (UR : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) *
          (D * (VR : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) by rw [Matrix.mul_assoc]]
    rw [Matrix.singularValues_toEuclideanLin_unitary_mul _ UR]
    rw [Matrix.singularValues_toEuclideanLin_mul_unitary _ VR]
    exact hdiag
  simpa [A, s, Matrix.GeneralLinearGroup.coe_realify, halfIndex] using hsv

private theorem singularValueGap_realify (g : GL (Fin d) ℂ) (k : ℕ) :
    singularValueGap (2 * k) (Matrix.GeneralLinearGroup.realify (Fin d) ℂ g) =
      singularValueGap k g := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rcases lt_or_ge k d with hklt | hkge
    · have hklt' : k < Fintype.card (Fin d) := by simpa using hklt
      have hklt2 : 2 * k < Fintype.card (Fin d ⊕ Fin d) := by
        simp
        omega
      rw [singularValueGap_eq_log_sub_log hklt2, singularValueGap_eq_log_sub_log hklt']
      let j1 : Fin (2 * d) := ⟨2 * k - 1, by omega⟩
      let j2 : Fin (2 * d) := ⟨2 * k, by omega⟩
      have h1 := singularValues_realify g j1
      have h2 := singularValues_realify g j2
      have hj1 : j1.val / 2 = k - 1 := by
        simp [j1]
        omega
      have hj2 : j2.val / 2 = k := by
        simp [j2]
      rw [hj1] at h1
      rw [hj2] at h2
      have h1' : (toEuclideanLin ((Matrix.GeneralLinearGroup.realify (Fin d) ℂ g :
          GL (Fin d ⊕ Fin d) ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).singularValues
            (2 * k - 1) =
          (toEuclideanLin (g : Matrix (Fin d) (Fin d) ℂ)).singularValues (k - 1) := by
        simpa [j1] using h1
      have h2' : (toEuclideanLin ((Matrix.GeneralLinearGroup.realify (Fin d) ℂ g :
          GL (Fin d ⊕ Fin d) ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).singularValues
            (2 * k) =
          (toEuclideanLin (g : Matrix (Fin d) (Fin d) ℂ)).singularValues k := by
        simpa [j2] using h2
      rw [h1', h2']
    · have hcard : Fintype.card (Fin d ⊕ Fin d) ≤ 2 * k := by
        simp
        omega
      have hcard' : Fintype.card (Fin d) ≤ k := by simpa using hkge
      simp only [singularValueGap_of_card_le hcard, singularValueGap_of_card_le hcard']

variable {Γ ι : Type*} [Group Γ]

/-- The realification of a complex representation `ρ : Γ →* GL_d(ℂ)` into `GL_{2d}(ℝ)`. -/
def realifyRep (ρ : Γ →* GL (Fin d) ℂ) : Γ →* GL (Fin d ⊕ Fin d) ℝ :=
  (Matrix.GeneralLinearGroup.realify (Fin d) ℂ).comp ρ

/-- The realified representation is matrix realification at each group element. -/
@[simp]
theorem realifyRep_apply (ρ : Γ →* GL (Fin d) ℂ) (γ : Γ) :
    (realifyRep ρ γ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) =
      (ρ γ : Matrix (Fin d) (Fin d) ℂ).realify := by
  simp [realifyRep, Matrix.GeneralLinearGroup.coe_realify]

/-- **Realification comparison for `k`-Anosov representations**: a complex representation `ρ` is
`k`-Anosov if and only if its realification into `GL_{2d}(ℝ)` is `2k`-Anosov. -/
theorem isKAnosov_iff_realify (S : Group.Generators Γ ι) (ρ : Γ →* GL (Fin d) ℂ) (k : ℕ) :
    S.IsKAnosov k ρ ↔ S.IsKAnosov (2 * k) (realifyRep ρ) := by
  constructor
  · intro h
    obtain ⟨c, hc, C, hC, hle⟩ := isKAnosov_iff.1 h
    refine isKAnosov_iff.2 ⟨c, hc, C, hC, fun γ ↦ ?_⟩
    have hrep : (realifyRep ρ) γ = Matrix.GeneralLinearGroup.realify (Fin d) ℂ (ρ γ) := rfl
    rw [hrep, singularValueGap_realify]
    exact hle γ
  · intro h
    obtain ⟨c, hc, C, hC, hle⟩ := isKAnosov_iff.1 h
    refine isKAnosov_iff.2 ⟨c, hc, C, hC, fun γ ↦ ?_⟩
    have hγ := hle γ
    have hrep : (realifyRep ρ) γ = Matrix.GeneralLinearGroup.realify (Fin d) ℂ (ρ γ) := rfl
    rw [hrep, singularValueGap_realify] at hγ
    exact hγ

end Group.Generators

end

end
