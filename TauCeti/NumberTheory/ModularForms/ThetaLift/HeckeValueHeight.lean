/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Heights of inverse ratios of Hecke values from test-form pairings

An untwisted norm height, a projected-pairing height, an auxiliary ramified-ratio height,
and two test-form pairing lower bounds give a height bound for the inverse ratio.
The inverse height of a squared product of main and ramified ratios follows by adding the
heights of the individual inverse ratios. Integral powers of coprime factors cost no height.

## References

The statements follow [ShortProof](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, in
`grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean`
(`New.Data.heightLe_inv_ratio`, `New.Data.heightLe_inv_heckeValueProd_div`).
-/

public noncomputable section

namespace TauCeti.ThetaLift

open TauCeti.PrimePadicIso

/-- Bounds on two individual denominator factors control the height of the ratio with
the product of those factors in its denominator. -/
theorem heightLe_sq_div_mul_of_norm_lower_bounds
    {P₁ P₂ r : PrimePadicIso → ℂ} {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    {c_arch c_fin : ℝ} {loss : ℕ → ℝ}
    (harch₁ : ∀ σ : ℂ ≃+* ℂ, ‖σ a₁‖ ≤ Real.exp c_arch)
    (harch₂ : ∀ σ : ℂ ≃+* ℂ, ‖σ a₂‖ ≤ Real.exp c_arch)
    (hP₁ : ∀ ι : PrimePadicIso,
      ‖ι.iso (a₁ * r ι)‖ * (ι.prime : ℝ) ^ (-loss ι.prime) ≤ ‖ι.iso (P₁ ι)‖)
    (hP₂ : ∀ ι : PrimePadicIso,
      ‖ι.iso (a₂ * r ι)‖ * (ι.prime : ℝ) ^ (-loss ι.prime) ≤ ‖ι.iso (P₂ ι)‖)
    (hfin : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
      2 * ∑ ℓ ∈ S, loss ℓ * Real.log ℓ ≤ c_fin) :
    HeightLe (fun ι ↦ (r ι) ^ 2 / (P₁ ι * P₂ ι)) (2 * c_arch + c_fin) := by
  have hhalf (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
      ∑ ℓ ∈ S, loss ℓ * Real.log ℓ ≤ c_fin / 2 := by linarith [hfin S hS]
  have h₁ := heightLe_div_of_norm_lower_bound ha₁ harch₁ hP₁ hhalf
  have h₂ := heightLe_div_of_norm_lower_bound ha₂ harch₂ hP₂ hhalf
  refine (h₁.mul h₂).mono (by linarith) fun ι ↦ ?_
  simp only [Pi.mul_apply, div_mul_div_comm, ← sq, le_refl]

/-- Four-factor height bound for an inverse ratio from two test-form pairings. The factors
control the untwisted norm, the projected pairing, the inverse auxiliary ramified ratio,
and the quotient of that ratio squared by the product of the test-form pairings. -/
theorem heightLe_inv_of_mul_eq_mul_of_norm_lower_bounds
    {N₀ a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    {ratio N P₁ P₂ Q r₂ : PrimePadicIso → ℂ}
    {Nm : PrimePadicIso → ℕ} {e : PrimePadicIso → ℤ}
    {S_p : ℕ → ℝ} {c_untw β_tot c_ram c_arch c_fin : ℝ}
    (hNm : ∀ ι : PrimePadicIso, ι.prime.Coprime (Nm ι))
    (hratio : ∀ ι, ratio ι = (Nm ι : ℂ) ^ (e ι) * (N ι / N₀))
    (hfactor : ∀ ι, N ι * Q ι = P₁ ι * P₂ ι)
    (hr₂ : ∀ ι, r₂ ι ≠ 0)
    (h_untw : HeightLe (fun _ ↦ N₀) c_untw)
    (hQ : HeightLe Q β_tot)
    (h_ram : HeightLe (fun ι ↦ (r₂ ι)⁻¹) c_ram)
    (harch₁ : ∀ σ : ℂ ≃+* ℂ, ‖σ a₁‖ ≤ Real.exp c_arch)
    (harch₂ : ∀ σ : ℂ ≃+* ℂ, ‖σ a₂‖ ≤ Real.exp c_arch)
    (hP₁ : ∀ ι : PrimePadicIso,
      ‖ι.iso (a₁ * r₂ ι)‖ * (ι.prime : ℝ) ^ (-S_p ι.prime) ≤ ‖ι.iso (P₁ ι)‖)
    (hP₂ : ∀ ι : PrimePadicIso,
      ‖ι.iso (a₂ * r₂ ι)‖ * (ι.prime : ℝ) ^ (-S_p ι.prime) ≤ ‖ι.iso (P₂ ι)‖)
    (hS : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) → 2 * ∑ ℓ ∈ S, S_p ℓ * Real.log ℓ ≤ c_fin) :
    HeightLe (fun ι ↦ (ratio ι)⁻¹) (c_untw + β_tot + 2 * c_ram + 2 * c_arch + c_fin) := by
  have hpair := heightLe_sq_div_mul_of_norm_lower_bounds ha₁ ha₂ harch₁ harch₂ hP₁ hP₂ hS
  have hprod := ((h_untw.mul hQ).mul (h_ram.pow 2)).mul hpair
  refine (hprod.rpow_mul Nm (fun ι ↦ (-e ι : ℤ)) hNm).mono (by push_cast; linarith) fun ι ↦ ?_
  have hpos : (0 : ℝ) < ι.prime := by exact_mod_cast ι.fact_prime.out.pos
  have hne {a P : ℂ} (ha : a ≠ 0)
      (hP : ‖ι.iso (a * r₂ ι)‖ * (ι.prime : ℝ) ^ (-S_p ι.prime) ≤ ‖ι.iso P‖) : P ≠ 0 := by
    have hnorm := norm_pos_iff.mpr ((map_ne_zero ι.iso).mpr (mul_ne_zero ha (hr₂ ι)))
    exact (map_ne_zero ι.iso).mp <| norm_pos_iff.mp <|
      (mul_pos hnorm (Real.rpow_pos_of_pos hpos _)).trans_le hP
  have hnonzero : N ι * Q ι ≠ 0 := by
    rw [hfactor ι]
    exact mul_ne_zero (hne ha₁ (hP₁ ι)) (hne ha₂ (hP₂ ι))
  have hEq : (ratio ι)⁻¹ = ((Nm ι : ℂ) ^ (e ι))⁻¹ *
      (N₀ * Q ι * (r₂ ι)⁻¹ ^ 2 * ((r₂ ι) ^ 2 / (P₁ ι * P₂ ι))) := by
    rw [hratio ι, mul_inv, inv_div, ← hfactor ι]
    congr 1
    field_simp [left_ne_zero_of_mul hnonzero, right_ne_zero_of_mul hnonzero, hr₂ ι]
  simp only [hEq, Rat.cast_intCast, Real.rpow_intCast, Complex.ofReal_inv, Complex.ofReal_zpow,
    Complex.ofReal_natCast, zpow_neg, Pi.mul_apply, Pi.pow_apply, le_refl]

/-- Inverse height bound for a squared product of main and ramified ratios up to coprime integer
powers. -/
theorem heightLe_inv_of_eq_zpow_mul_prod_sq {α β : Type*} [Fintype α] [Fintype β]
    {main : α → PrimePadicIso → ℂ} {ram : β → PrimePadicIso → ℂ}
    {Γ_ratio : PrimePadicIso → ℂ}
    {Nm : PrimePadicIso → ℕ} {e : PrimePadicIso → ℤ}
    {c_main c_ram : ℝ}
    (hNm : ∀ ι : PrimePadicIso, ι.prime.Coprime (Nm ι))
    (hΓ : ∀ ι, Γ_ratio ι = (Nm ι : ℂ) ^ (e ι) * ((∏ a, main a ι) * (∏ b, ram b ι)) ^ 2)
    (hmain : ∀ a, HeightLe (fun ι ↦ (main a ι)⁻¹) c_main)
    (hram : ∀ b, HeightLe (fun ι ↦ (ram b ι)⁻¹) c_ram) :
    HeightLe (fun ι ↦ (Γ_ratio ι)⁻¹)
      (2 * (Fintype.card β : ℝ) * c_ram + 2 * (Fintype.card α : ℝ) * c_main) := by
  have hM : HeightLe (∏ a : α, fun ι ↦ (main a ι)⁻¹) ((Fintype.card α : ℝ) * c_main) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      HeightLe.prod (s := (Finset.univ : Finset α)) fun a _ ↦ hmain a
  have hR : HeightLe (∏ b : β, fun ι ↦ (ram b ι)⁻¹) ((Fintype.card β : ℝ) * c_ram) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      HeightLe.prod (s := (Finset.univ : Finset β)) fun b _ ↦ hram b
  have hsq := (hR.mul hM).pow 2
  refine (hsq.rpow_mul Nm (fun ι ↦ (-e ι : ℤ)) hNm).mono (by push_cast; linarith) fun ι ↦ ?_
  have hinv : (((∏ a, main a ι) * (∏ b, ram b ι)) ^ 2)⁻¹ =
      ((∏ b, (ram b ι)⁻¹) * (∏ a, (main a ι)⁻¹)) ^ 2 := by
    simp [← inv_pow, Finset.prod_inv_distrib, mul_comm]
  rw [hΓ ι, mul_inv, hinv]
  simp only [Rat.cast_intCast, Real.rpow_intCast, Complex.ofReal_inv, Complex.ofReal_zpow,
    Complex.ofReal_natCast, zpow_neg, Pi.pow_apply, Pi.mul_apply, Finset.prod_apply, le_refl]

/-- In the product of the three exchange factors, split `r_star` at `z_cut` into ramified
and main factors. The factors `r_plus` and `r_minus` are wholly ramified. -/
theorem heightLe_inv_of_eq_zpow_mul_prod_sq_of_cutoff {z_cut z_star z_plus z_minus : ℕ}
    (hcut : z_cut ≤ z_star)
    {r_star : Fin z_star → PrimePadicIso → ℂ}
    {r_plus : Fin z_plus → PrimePadicIso → ℂ}
    {r_minus : Fin z_minus → PrimePadicIso → ℂ}
    {Γ_ratio : PrimePadicIso → ℂ}
    {Nm : PrimePadicIso → ℕ} {e : PrimePadicIso → ℤ}
    {c_main c_ram : ℝ}
    (hNm : ∀ ι : PrimePadicIso, ι.prime.Coprime (Nm ι))
    (hΓ : ∀ ι, Γ_ratio ι = (Nm ι : ℂ) ^ (e ι) *
      ((∏ i : Fin z_star, r_star i ι) * (∏ i : Fin z_plus, r_plus i ι) *
        (∏ i : Fin z_minus, r_minus i ι)) ^ 2)
    (hmain : ∀ i : Fin z_star, z_cut ≤ i.val → HeightLe (fun ι ↦ (r_star i ι)⁻¹) c_main)
    (hram_star : ∀ i : Fin z_star, i.val < z_cut → HeightLe (fun ι ↦ (r_star i ι)⁻¹) c_ram)
    (hram_plus : ∀ i : Fin z_plus, HeightLe (fun ι ↦ (r_plus i ι)⁻¹) c_ram)
    (hram_minus : ∀ i : Fin z_minus, HeightLe (fun ι ↦ (r_minus i ι)⁻¹) c_ram) :
    HeightLe (fun ι ↦ (Γ_ratio ι)⁻¹)
      (2 * ((z_cut + z_plus + z_minus : ℕ) : ℝ) * c_ram +
        2 * ((z_star - z_cut : ℕ) : ℝ) * c_main) := by
  have hlen : z_cut + (z_star - z_cut) = z_star := Nat.add_sub_of_le hcut
  let lo (i : Fin z_cut) : Fin z_star := (i.castAdd (z_star - z_cut)).cast hlen
  let hi (i : Fin (z_star - z_cut)) : Fin z_star := (i.natAdd z_cut).cast hlen
  let combine := Sum.elim (fun i ↦ r_star (lo i)) (Sum.elim r_plus r_minus)
  have hsplit (ι : PrimePadicIso) :
      ∏ i : Fin z_star, r_star i ι =
        (∏ i : Fin z_cut, r_star (lo i) ι) *
          ∏ i : Fin (z_star - z_cut), r_star (hi i) ι := by
    rw [← Fin.prod_congr' (fun i ↦ r_star i ι) hlen, Fin.prod_univ_add]
  have h := heightLe_inv_of_eq_zpow_mul_prod_sq
    (main := fun i ↦ r_star (hi i)) (ram := combine) (Γ_ratio := Γ_ratio) (e := e) hNm
    (fun ι ↦ by
      rw [hΓ ι, hsplit ι]
      simp [combine, Fintype.prod_sum_type, mul_assoc, mul_left_comm, mul_comm])
    (fun i ↦ hmain (hi i) (by simp [hi]))
    (fun i ↦ by
      rcases i with i | i | i
      · exact hram_star (lo i) i.isLt
      · exact hram_plus i
      · exact hram_minus i)
  simpa [add_assoc] using h

end TauCeti.ThetaLift
