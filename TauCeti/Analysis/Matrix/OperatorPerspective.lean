/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OperatorMean
import TauCeti.Analysis.Matrix.OperatorJensen
import TauCeti.Analysis.Matrix.OperatorMonotone.ChoiDavisJensen

/-!
# Operator perspectives

For a real function `f` and positive definite matrices `C` and `D`, the operator perspective of
`f` at `(C, D)` is `D^(1/2) f(D^(-1/2) C D^(-1/2)) D^(1/2)`, which is the operator mean
`TauCeti.opMean f D C`.

## Main results

* `TauCeti.IsOperatorConvexOn.opMean_sum_smul_le`: for `f` operator convex on `(0, ∞)` and
  weights `θ j ≥ 0`, `opMean f (∑ θ j • D j) (∑ θ j • C j) ≤ ∑ θ j • opMean f (D j) (C j)`.
* `TauCeti.isOperatorConvexOn_Ioi_iff_opMean`: the Effros–Ebadian–Nikoufar–Gharakhanlu theorem,
  `f` is operator convex on `(0, ∞)` iff its operator perspective is jointly convex on pairs of
  positive definite matrices of every size.
* `TauCeti.opMean_map_le_map_opMean`: for `f` operator convex on `(0, ∞)`, a positive linear
  map `Φ` and positive definite `A`, `B` with `Φ A` positive definite,
  `opMean f (Φ A) (Φ B) ≤ Φ (opMean f A B)`.

## Implementation notes

Joint convexity is Simon's proof: with `D = ∑ θ j • D j`, the matrices
`K j = √(θ j) • D j ^ (1/2) D ^ (-1/2)` satisfy `∑ (K j)ᴴ K j = 1`, and the Jensen operator
inequality `TauCeti.IsOperatorConvexOn.cfc_sum_conjTranspose_mul_mul_le` for the matrices
`D j ^ (-1/2) C j D j ^ (-1/2)`, conjugated by `D ^ (1/2)`, is the claim. The converse takes
`D₀ = D₁ = 1`, where the operator perspective is `cfc f C`.

For positive maps, with `X = A ^ (-1/2) B A ^ (-1/2)`, the map
`Ψ Y = (Φ A) ^ (-1/2) Φ (A ^ (1/2) Y A ^ (1/2)) (Φ A) ^ (-1/2)` is positive and unital, and
`Ψ X = (Φ A) ^ (-1/2) Φ B (Φ A) ^ (-1/2)`. The Choi–Davis–Jensen inequality
`TauCeti.IsOperatorConvexOn.cfc_map_le_map_cfc` gives `f (Ψ X) ≤ Ψ (f X)`, and conjugating by
`(Φ A) ^ (1/2)` gives the claim.

## References

* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer, 2019, Theorem 39.1, p. 393.
-/

public section

open CFC Matrix Ring Set
open scoped MatrixOrder ComplexOrder

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ℝ → ℝ}

/-- The joint convexity of the operator perspective when `∑ θ j • D j` is strictly positive. -/
private theorem opMean_sum_smul_le_of_isStrictlyPositive (hf : IsOperatorConvexOn f (Ioi 0))
    {J : Type*} [Fintype J] {θ : J → ℝ} (hθ : ∀ j, 0 ≤ θ j) {C D : J → Matrix ι ι ℂ}
    (hC : ∀ j, (C j).PosDef) (hD : ∀ j, (D j).PosDef)
    (hDs : IsStrictlyPositive (∑ j, θ j • D j)) :
    opMean f (∑ j, θ j • D j) (∑ j, θ j • C j) ≤ ∑ j, θ j • opMean f (D j) (C j) := by
  -- The square roots `s` of `∑ θ j • D j` and `t j` of `D j`, with inverses `r` and `(t j)⁻¹ʳ`.
  set s := sqrt (∑ j, θ j • D j)
  set r := s⁻¹ʳ
  have hsu : IsUnit s := hDs.isUnit_cfcSqrt
  have hsa : IsSelfAdjoint s := (IsStrictlyPositive.sqrt _ hDs).isSelfAdjoint
  obtain ⟨hsr, hrs, hra⟩ : s * r = 1 ∧ r * s = 1 ∧ IsSelfAdjoint r :=
    ⟨Ring.mul_inverse_cancel s hsu, Ring.inverse_mul_cancel s hsu,
      (isSelfAdjoint_ringInverse_iff hsu).2 hsa⟩
  have hss : s * s = ∑ j, θ j • D j := sqrt_mul_sqrt_self _ hDs.nonneg
  set t : J → Matrix ι ι ℂ := fun j ↦ sqrt (D j)
  have htu (j : J) : IsUnit (t j) := (hD j).isStrictlyPositive.isUnit_cfcSqrt
  have hta (j : J) : IsSelfAdjoint (t j) :=
    (IsStrictlyPositive.sqrt _ (hD j).isStrictlyPositive).isSelfAdjoint
  have htt (j : J) : t j * t j = D j := sqrt_mul_sqrt_self _ (hD j).isStrictlyPositive.nonneg
  -- The Jensen operator inequality for `K j = √(θ j) • t j * r`.
  set K : J → Matrix ι ι ℂ := fun j ↦ √(θ j) • (t j * r)
  have hconj (j : J) (Y : Matrix ι ι ℂ) : (K j)ᴴ * Y * K j = θ j • (r * (t j * Y * t j) * r) := by
    simp only [K, ← star_eq_conjTranspose, star_smul, star_trivial, star_mul, hra.star_eq,
      (hta j).star_eq, smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt (hθ j),
      mul_assoc]
  have hsum (Y : J → Matrix ι ι ℂ) : ∑ j, θ j • (r * Y j * r) = r * (∑ j, θ j • Y j) * r := by
    rw [Finset.mul_sum, Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc]
  have hK : ∑ j, (K j)ᴴ * K j = 1 := by
    have h1 (j : J) : (K j)ᴴ * K j = θ j • (r * D j * r) := by
      simpa only [mul_one, htt] using hconj j 1
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, hsum, ← hss, ← mul_assoc r s s, hrs, one_mul, hsr]
  have hX (j : J) : IsStrictlyPositive ((t j)⁻¹ʳ * C j * (t j)⁻¹ʳ) := by
    have h := ((htu j).ringInverse.isStrictlyPositive_star_right_conjugate_iff).2
      (hC j).isStrictlyPositive
    rwa [((isSelfAdjoint_ringInverse_iff (htu j)).2 (hta j)).star_eq] at h
  have hJ := hf.cfc_sum_conjTranspose_mul_mul_le (fun j ↦ (hX j).isSelfAdjoint.isHermitian)
    (fun j ↦ fun x hx ↦ (hX j).spectrum_pos hx) hK
  have hmid : ∑ j, (K j)ᴴ * ((t j)⁻¹ʳ * C j * (t j)⁻¹ʳ) * K j = r * (∑ j, θ j • C j) * r := by
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hsum C)
    rw [hconj]
    simp only [mul_assoc]
    rw [← mul_assoc (t j) (t j)⁻¹ʳ, Ring.mul_inverse_cancel _ (htu j), one_mul,
      ← mul_assoc (t j)⁻¹ʳ (t j), Ring.inverse_mul_cancel _ (htu j), one_mul]
  have hright : ∑ j, (K j)ᴴ * cfc f ((t j)⁻¹ʳ * C j * (t j)⁻¹ʳ) * K j =
      r * (∑ j, θ j • opMean f (D j) (C j)) * r := by
    simp only [hconj, ← hsum, opMean_eq_sqrt_mul_mul]
    rfl
  have h := hsa.conjugate_le_conjugate (hmid ▸ hright ▸ hJ)
  simp only [← mul_assoc, hsr, one_mul] at h
  rw [mul_assoc _ r s, hrs, mul_one] at h
  exact (opMean_eq_sqrt_mul_mul f _ _).trans_le h

/-- **Joint convexity of the operator perspective.** For `f` operator convex on `(0, ∞)`,
positive definite `C j` and `D j` and weights `θ j ≥ 0`,
`opMean f (∑ θ j • D j) (∑ θ j • C j) ≤ ∑ θ j • opMean f (D j) (C j)`. -/
theorem IsOperatorConvexOn.opMean_sum_smul_le (hf : IsOperatorConvexOn f (Ioi 0)) {J : Type*}
    [Fintype J] {θ : J → ℝ} (hθ : ∀ j, 0 ≤ θ j) {C D : J → Matrix ι ι ℂ}
    (hC : ∀ j, (C j).PosDef) (hD : ∀ j, (D j).PosDef) :
    opMean f (∑ j, θ j • D j) (∑ j, θ j • C j) ≤ ∑ j, θ j • opMean f (D j) (C j) := by
  classical
  -- If every weight vanishes, both sides are `0`.
  by_cases hθ0 : ∀ j, θ j = 0
  · simp [hθ0]
  obtain ⟨j₀, hj₀⟩ := not_forall.1 hθ0
  refine opMean_sum_smul_le_of_isStrictlyPositive hf hθ hC hD (PosDef.isStrictlyPositive ?_)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  exact ((hD j₀).smul (lt_of_le_of_ne (hθ j₀) (Ne.symm hj₀))).add_posSemidef
    (posSemidef_sum _ fun j _ ↦ (hD j).posSemidef.smul (hθ j))

/-- **The Effros–Ebadian–Nikoufar–Gharakhanlu theorem.** `f` is operator convex on `(0, ∞)` iff
its operator perspective `(C, D) ↦ D^(1/2) f(D^(-1/2) C D^(-1/2)) D^(1/2) = opMean f D C` is
jointly convex on pairs of positive definite matrices of every size. -/
theorem isOperatorConvexOn_Ioi_iff_opMean :
    IsOperatorConvexOn f (Ioi 0) ↔
      ∀ (n : ℕ) (C₀ C₁ D₀ D₁ : Matrix (Fin n) (Fin n) ℂ), C₀.PosDef → C₁.PosDef → D₀.PosDef →
        D₁.PosDef → ∀ t ∈ Icc (0 : ℝ) 1,
          opMean f ((1 - t) • D₀ + t • D₁) ((1 - t) • C₀ + t • C₁) ≤
            (1 - t) • opMean f D₀ C₀ + t • opMean f D₁ C₁ := by
  refine ⟨fun hf n C₀ C₁ D₀ D₁ hC₀ hC₁ hD₀ hD₁ t ht ↦ ?_, fun h ↦ isOperatorConvexOn_iff.2 fun n ↦
    isMatrixConvexOn_iff.2 fun A B hA hB hAI hBI t ht ↦ ?_⟩
  · simpa [Fin.sum_univ_two] using hf.opMean_sum_smul_le (θ := ![1 - t, t])
      (Fin.forall_fin_two.2 ⟨sub_nonneg.2 ht.2, ht.1⟩) (C := ![C₀, C₁]) (D := ![D₀, D₁])
      (Fin.forall_fin_two.2 ⟨hC₀, hC₁⟩) (Fin.forall_fin_two.2 ⟨hD₀, hD₁⟩)
  -- The converse at `D₀ = D₁ = 1`, where `opMean f 1 C = cfc f C`.
  have hpd {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) (hXI : spectrum ℝ X ⊆ Ioi 0) :
      X.PosDef :=
    ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos X hX.isSelfAdjoint).2 hXI).posDef
  simpa [← add_smul] using h n A B 1 1 (hpd hA hAI) (hpd hB hBI) PosDef.one PosDef.one t ht

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The operator perspective under positive maps.** For `f` operator convex on `(0, ∞)`, a
positive linear map `Φ` and positive definite `A`, `B` with `Φ A` positive definite,
`opMean f (Φ A) (Φ B) ≤ Φ (opMean f A B)`. -/
theorem opMean_map_le_map_opMean (hf : IsOperatorConvexOn f (Ioi 0))
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hΦ : ∀ X, X.PosSemidef → (Φ X).PosSemidef)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hΦA : (Φ A).PosDef) :
    opMean f (Φ A) (Φ B) ≤ Φ (opMean f A B) := by
  -- The square roots `a` of `A` and `s` of `Φ A`, with inverses `b` and `r`.
  set a := sqrt A
  set b := a⁻¹ʳ
  have hau : IsUnit a := hA.isStrictlyPositive.isUnit_cfcSqrt
  have haa : IsSelfAdjoint a := (IsStrictlyPositive.sqrt _ hA.isStrictlyPositive).isSelfAdjoint
  have hbs : IsSelfAdjoint b := (isSelfAdjoint_ringInverse_iff hau).2 haa
  have hab : a * b = 1 := Ring.mul_inverse_cancel a hau
  have hba : b * a = 1 := Ring.inverse_mul_cancel a hau
  have hA' : a * a = A := sqrt_mul_sqrt_self _ hA.isStrictlyPositive.nonneg
  set s := sqrt (Φ A)
  set r := s⁻¹ʳ
  have hsu : IsUnit s := hΦA.isStrictlyPositive.isUnit_cfcSqrt
  have hsa : IsSelfAdjoint s := (IsStrictlyPositive.sqrt _ hΦA.isStrictlyPositive).isSelfAdjoint
  have hra : IsSelfAdjoint r := (isSelfAdjoint_ringInverse_iff hsu).2 hsa
  have hsr : s * r = 1 := Ring.mul_inverse_cancel s hsu
  have hrs : r * s = 1 := Ring.inverse_mul_cancel s hsu
  have hss : s * s = Φ A := sqrt_mul_sqrt_self _ hΦA.isStrictlyPositive.nonneg
  -- The positive unital map `Ψ Y = r * Φ (a * Y * a) * r`.
  let Ψ₀ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ := (LinearMap.mulLeft ℂ r ∘ₗ LinearMap.mulRight ℂ r) ∘ₗ
    Φ ∘ₗ (LinearMap.mulLeft ℂ a ∘ₗ LinearMap.mulRight ℂ a)
  have hΨ₀ (Y : Matrix n n ℂ) : Ψ₀ Y = r * Φ (a * Y * a) * r := by
    simp [Ψ₀, mul_assoc]
  let Ψ : Matrix n n ℂ →ₚ[ℂ] Matrix m m ℂ := PositiveLinearMap.mk₀ Ψ₀ fun Y hY ↦ by
    rw [hΨ₀]
    exact hra.conjugate_nonneg (hΦ _ (nonneg_iff_posSemidef.1 (haa.conjugate_nonneg hY))).nonneg
  have hΨ (Y : Matrix n n ℂ) : Ψ Y = r * Φ (a * Y * a) * r := hΨ₀ Y
  have hΨ1 : Ψ 1 = 1 := by
    rw [hΨ, mul_one, hA', ← hss, ← mul_assoc r s s, hrs, one_mul, hsr]
  -- Choi–Davis–Jensen for `X = b * B * b`.
  have hX : IsStrictlyPositive (b * B * b) := by
    have h := (hau.ringInverse.isStrictlyPositive_star_right_conjugate_iff).2
      hB.isStrictlyPositive
    -- `a⁻¹ʳ` is `b` by definition.
    change IsStrictlyPositive (b * B * star b) at h
    rwa [hbs.star_eq] at h
  have h := hf.cfc_map_le_map_cfc Ψ hΨ1 hX.isSelfAdjoint.isHermitian fun x hx ↦ hX.spectrum_pos hx
  rw [hΨ, hΨ] at h
  have hB' : a * (b * B * b) * a = B := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hba, mul_one]
  rw [hB'] at h
  have h' := hsa.conjugate_le_conjugate h
  simp only [← mul_assoc] at h'
  rw [hsr, one_mul, mul_assoc _ r s, hrs, mul_one] at h'
  rw [opMean_eq_sqrt_mul_mul, opMean_eq_sqrt_mul_mul]
  exact h'

end TauCeti
