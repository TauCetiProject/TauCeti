/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.NormalForm
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.RingTheory.PowerSeries.Exp.IntegralProduct

/-!
# Theta products in coupling normal form

`MvPowerSeries.HasNormalForm.of_mul_prod_subst_pow` gives the coupling normal form of a product
whose weighted sum of exponents is coefficientwise close to a coupling series. It combines
`MvPowerSeries.rescale_mul_prod_pow_factorization` with the integrality criterion
`MvPowerSeries.HasNormalForm.of_norm_coeff_sub_le`.

The product assembly follows `New.CMLattice.rescale_thetaProd_eq_mul_expSubst` and
`New.Parameters.exists_hasNormalForm` in `New/Derivatives/FormalGroup/ThetaProducts.lean`
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC,
commit `72fead1`).
-/

public section

namespace MvPowerSeries

open scoped PowerSeries

/-- Pull a one-variable exponential factorization back along integral linear series `L i`.
If the multiplicity-weighted sum of the pulled-back exponents is within `r` coefficientwise
of the coupling series, and the scaled error meets the exponential integrality threshold,
the product has coupling normal form. The exponent `G` has zero constant coefficient by its
type. An additional multiplier `H` must be integral after rescaling. -/
theorem HasNormalForm.of_mul_prod_subst_pow {p : ℕ} [Fact p.Prime] {K Φ c ι : Type*}
    [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K] [Fintype Φ] [Fintype c]
    {s : Finset ι} {m : ι → ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : K} {l : ℕ → ℕ → K}
    {r : ℝ} {H : MvPowerSeries (Φ × c) K} {L : ι → MvPowerSeries (Φ × c) K}
    {θ W : K⟦X⟧} {G : RingHom.ker (PowerSeries.constantCoeff : K⟦X⟧ →+* K)}
    (hθ : θ.rescale ϖ = W * (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • (G : K⟦X⟧)))
    (hW : ∀ n, ‖PowerSeries.coeff n W‖ ≤ 1)
    (hL : ∀ i ∈ s, ∀ d ∈ Function.support (L i), d.degree = 1)
    (hLint : ∀ i ∈ s, ∀ d, ‖coeff d (L i)‖ ≤ 1)
    (hH : ∀ d, ‖coeff d (H.rescale (fun _ ↦ ϖ))‖ ≤ 1)
    (hr : ‖ϖ ^ (p + 1) / p‖ * r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹))
    (hsub : ∀ d,
      ‖coeff d ((∑ i ∈ s, m i • (G : K⟦X⟧).subst (L i)) - couplingSum p S pr l)‖ ≤ r) :
    HasNormalForm p S pr ϖ l (H * ∏ i ∈ s, θ.subst (L i) ^ m i) := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hG : PowerSeries.constantCoeff (G : K⟦X⟧) = 0 := RingHom.mem_ker.mp G.property
  have hL₀ (i : ι) (hi : i ∈ s) : constantCoeff (L i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    by_contra hn
    simpa using hL i hi 0 (Function.mem_support.mpr hn)
  have hLs (i : ι) (hi : i ∈ s) : PowerSeries.HasSubst (L i) :=
    .of_constantCoeff_zero (hL₀ i hi)
  have hGsub (i : ι) (hi : i ∈ s) : constantCoeff ((G : K⟦X⟧).subst (L i)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (hL₀ i hi) _ hG
  have hGsum : constantCoeff (∑ i ∈ s, m i • (G : K⟦X⟧).subst (L i)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp only [map_nsmul, hGsub i hi, nsmul_zero]
  have hWsub (i : ι) (hi : i ∈ s) (d : (Φ × c) →₀ ℕ) :
      ‖coeff d (W.subst (L i))‖ ≤ 1 := by
    simpa [Finsupp.prod] using PowerSeries.norm_coeff_subst_mul_prod_le
      (c := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (hLs i hi) (n := d) (ρ := 1)
      (fun e _ ↦ by simpa [Finsupp.prod] using hLint i hi e)
      (fun n ↦ by simpa only [one_pow, mul_one] using hW n)
  have hfactor (i : ι) (hi : i ∈ s) :
      (θ.subst (L i)).rescale (fun _ ↦ ϖ) =
        W.subst (L i) * (PowerSeries.exp K).subst ((ϖ ^ (p + 1) / p) • (G : K⟦X⟧).subst (L i)) := by
    have hexp : PowerSeries.HasSubst ((ϖ ^ (p + 1) / p) • (G : K⟦X⟧)) :=
      (PowerSeries.HasSubst.of_constantCoeff_zero hG).smul' _
    have hrescale : (θ.subst (L i)).rescale (fun _ ↦ ϖ) = (θ.rescale ϖ).subst (L i) := by
      simpa only [Function.const_def] using
        (PowerSeries.subst_rescale_of_degree_eq_one ϖ (L i) (hL i hi) θ).symm
    rw [hrescale, hθ,
      PowerSeries.subst_mul (hLs i hi), PowerSeries.subst_comp_subst_apply hexp (hLs i hi),
      PowerSeries.subst_smul (hLs i hi)]
  obtain ⟨hV, hprod⟩ := rescale_mul_prod_pow_factorization (m := m)
    (fun _ ↦ ϖ) (ϖ ^ (p + 1) / p) hH hWsub
    (fun i hi ↦ .of_constantCoeff_zero (hGsub i hi)) hfactor
  exact HasNormalForm.of_norm_coeff_sub_le hr hV hGsum hsub hprod

end MvPowerSeries
