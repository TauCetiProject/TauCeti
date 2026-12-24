/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Factorization
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Slopes

/-!
# Monic threshold factorizations of skew Laurent operators

Over a sequentially complete valued division ring with valuation-preserving integer action,
a monic skew Laurent operator supported in `[0, n]` with nonzero constant coefficient factors
in either order at a threshold outside its Newton slopes. The monic factors have nonzero
constant coefficients and carry the slopes strictly below and strictly above the threshold.
-/

public noncomputable section

open Multiplicative TauCeti

namespace SkewMonoidAlgebra

variable {K : Type*} [DivisionRing K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem threshold_face {v : AddValuation K (WithTop ℝ)} {P : D} {n : ℕ} {γ : ℝ}
    (hP0 : P.coeff (ofAdd 0) ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) {d : ℕ} (hd : d = ((P.newtonSlopes v).filter (· < γ)).card) :
    d ≤ n ∧ P.newtonFace v γ = {(d : ℤ)} := by
  subst d
  have hd_le : ((P.newtonSlopes v).filter (· < γ)).card ≤ n := by
    refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
    simpa using card_newtonSlopes_le_of_window (v := v) hP
  have hface : P.newtonFace v γ = {(((P.newtonSlopes v).filter (· < γ)).card : ℤ)} := by
    simpa only [zero_add] using newtonFace_eq_singleton_of_notMem_newtonSlopes
      (v := v) (fun i hi ↦ hP i (.inl hi)) (mt v.top_iff.mp hP0) hγ
  exact ⟨hd_le, hface⟩

variable {v : AddValuation K (WithTop ℝ)}
  (hcomplete : v.IsSeqComplete) (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)

include hcomplete hv

/-- Threshold factorization with the low slopes on the right, `P = Q * R` at a non-slope `γ`,
normalized so both `Q` and `R` are monic operators supported in `[0, deg]` with nonzero
constant terms. -/
theorem exists_monic_mul_of_notMem_newtonSlopes {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff (ofAdd 0) ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) {d : ℕ} (hd : d = ((P.newtonSlopes v).filter (· < γ)).card) :
    ∃ Q R : D, Q * R = P ∧
      Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ Q.newtonSlopes v, γ < σ) ∧
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ R.newtonSlopes v, σ < γ) := by
  subst d
  set d := ((P.newtonSlopes v).filter (· < γ)).card
  obtain ⟨hd_le, hface⟩ := threshold_face hP0 hP hγ (d := d) rfl
  obtain ⟨⟨Q, R⟩, ⟨hQR, hQlo, hQf, hRhi, hRd, hRf⟩, _⟩ :=
    existsUnique_mul_of_newtonFace_eq_singleton hcomplete hv P γ (d : ℤ) hface
  have hQ0 : Q.coeff (ofAdd 0) ≠ 0 := coeff_ne_zero_of_newtonFace_eq_singleton hQf
  have hRlo : ∀ i < 0, R.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_mem_nonZeroDivisorsLeft_lower hQR hQlo
      hQ0.isUnit.isRegular.left.mem_nonZeroDivisorsLeft
      (fun j hj ↦ hP j (.inl (by omega))) hi
  have hQhi : ∀ i, ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_mem_nonZeroDivisorsRight_upper hQR hRhi
      (by rw [hRd]; exact one_mem _)
      (fun j hj ↦ hP j (.inr (by omega))) hi
  have hQtop : Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 := by
    have hc := coeff_mul_add_of_upper_bounds hQhi hRhi
    rw [hQR, show ((n - d : ℕ) : ℤ) + (d : ℤ) = (n : ℤ) by omega, hmonic, hRd, smul_one,
      mul_one] at hc; exact hc.symm
  have hR0 : R.coeff (ofAdd 0) ≠ 0 := fun h0 ↦ hP0 <| by
    have hc := coeff_mul_add_of_lower_bounds hQlo hRlo
    rw [ofAdd_zero]
    rwa [add_zero, hQR, h0, ofAdd_zero, one_smul, mul_zero] at hc
  obtain ⟨hspL, hspR⟩ :=
    newtonSlopeMultiplicity_eq_of_mul_of_newtonFace_eq_singleton hv hQR hQlo hQf hRhi hRf
  exact ⟨Q, R, hQR, hQtop, hQ0, fun i hi ↦ hi.elim (hQlo i) (hQhi i),
    fun σ hσ ↦ lt_of_not_ge fun hle ↦ (mem_newtonSlopes_iff.mp hσ).ne' (hspL σ hle).right,
    hRd, hR0, fun i hi ↦ hi.elim (hRlo i) (hRhi i),
    fun σ hσ ↦ lt_of_not_ge fun hge ↦ (mem_newtonSlopes_iff.mp hσ).ne' (hspR σ hge).right⟩

/-- Threshold factorization with the low slopes on the left, `P = R * Q` at a non-slope `γ`,
normalized so both `R` and `Q` are monic operators supported in `[0, deg]` with nonzero
constant terms. -/
theorem exists_monic_left_mul_of_notMem_newtonSlopes {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff (ofAdd 0) ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) {d : ℕ} (hd : d = ((P.newtonSlopes v).filter (· < γ)).card) :
    ∃ R Q : D, R * Q = P ∧
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ R.newtonSlopes v, σ < γ) ∧
      Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ Q.newtonSlopes v, γ < σ) := by
  subst d
  set d := ((P.newtonSlopes v).filter (· < γ)).card
  obtain ⟨hd_le, hface⟩ := threshold_face hP0 hP hγ (d := d) rfl
  obtain ⟨⟨R₀, Q₀⟩, ⟨hRQ, hRhi, hRf, hQlo, hQ0₁, hQf⟩, _⟩ :=
    existsUnique_left_mul_of_newtonFace_eq_singleton hcomplete hv P γ (d : ℤ) hface
  have hRlo : ∀ i < 0, R₀.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_mem_nonZeroDivisorsRight_lower hRQ hQlo
      (by rw [ofAdd_zero, hQ0₁]; exact one_mem _)
      (fun j hj ↦ hP j (.inl (by omega))) hi
  have hQhi : ∀ i, ((n - d : ℕ) : ℤ) < i → Q₀.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_mem_nonZeroDivisorsLeft_upper hRQ hRhi
      (coeff_ne_zero_of_newtonFace_eq_singleton hRf).isUnit.isRegular.left.mem_nonZeroDivisorsLeft
      (fun j hj ↦ hP j (.inr (by omega))) hi
  let c : K := Q₀.coeff (ofAdd ((n - d : ℕ) : ℤ))
  have htop : R₀.coeff (ofAdd (d : ℤ)) * (ofAdd (d : ℤ) • c) = 1 := by
    have hc := coeff_mul_add_of_upper_bounds hRhi hQhi
    rw [hRQ, show (d : ℤ) + ((n - d : ℕ) : ℤ) = (n : ℤ) by omega, hmonic] at hc
    exact hc.symm
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, smul_zero, mul_zero] at htop; exact zero_ne_one htop
  let R := R₀ * single 1 c; let Q := single 1 c⁻¹ * Q₀
  have hRQ' : R * Q = P := by
    have hc : (single 1 c : D) * single 1 c⁻¹ = 1 := by
      simp [single_mul_single, mul_inv_cancel₀ hc_ne]
    dsimp [R, Q]
    rw [mul_assoc, ← mul_assoc (single 1 c), hc, one_mul, hRQ]
  have hRc (i : ℤ) : R.coeff (ofAdd i) = R₀.coeff (ofAdd i) * (ofAdd i • c) :=
    R₀.coeff_mul_single_one c (ofAdd i)
  have hQc (i : ℤ) : Q.coeff (ofAdd i) = c⁻¹ * Q₀.coeff (ofAdd i) :=
    Q₀.coeff_single_one_mul c⁻¹ (ofAdd i)
  have hR0 : R.coeff (ofAdd 0) ≠ 0 := fun h0 ↦ hP0 <| by
    have hc := coeff_mul_add_of_lower_bounds (fun i hi ↦ by rw [hRc, hRlo i hi, zero_mul])
      (fun i hi ↦ by rw [hQc, hQlo i hi, mul_zero])
    rw [ofAdd_zero]
    rwa [add_zero, hRQ', h0, ofAdd_zero, one_smul, zero_mul] at hc
  obtain ⟨hspL, hspR⟩ :=
    newtonSlopeMultiplicity_eq_of_left_mul_of_newtonFace_eq_singleton hv hRQ hRhi hRf hQlo hQf
  have hu (x : K) (hx : x ≠ 0) : IsUnit (single (1 : Multiplicative ℤ) x) :=
    isUnit_single isUnit_one (IsUnit.mk0 x hx)
  exact ⟨R, Q, hRQ', by rw [hRc]; exact htop, hR0,
    fun i hi ↦ by rw [hRc, hi.elim (hRlo i) (hRhi i), zero_mul],
    fun σ hσ ↦ lt_of_not_ge fun hge ↦ (mem_newtonSlopes_iff.mp (by
      rwa [newtonSlopes_mul_right_of_isUnit hv (hu c hc_ne)] at hσ)).ne' (hspR σ hge).right,
    by rw [hQc, inv_mul_cancel₀ hc_ne],
    by rw [hQc, ofAdd_zero, hQ0₁, mul_one]; exact inv_ne_zero hc_ne,
    fun i hi ↦ by rw [hQc, hi.elim (hQlo i) (hQhi i), mul_zero],
    fun σ hσ ↦ lt_of_not_ge fun hle ↦ (mem_newtonSlopes_iff.mp (by
      rwa [newtonSlopes_mul_left_of_isUnit hv (hu c⁻¹ (inv_ne_zero hc_ne))] at hσ)).ne'
        (hspL σ hle).right⟩

end SkewMonoidAlgebra
