/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Algebra.BigOperators.Field

/-!
# Evaluation, logarithmic derivative and splitting of factorized rational functions

For a finitely supported exponent `d : 𝕜 → ℤ`, Mathlib's `Function.FactorizedRational` studies
the function `∏ᶠ u, (· - u) ^ d u`. This file adds four facts about it:

* `Function.FactorizedRational.finprod_apply_eq_prod`: its value at a point is the finite product
  `∏ u ∈ support d, (y - u) ^ d u`;
* `Function.FactorizedRational.logDeriv_eq_finsum`: at a point `z` with `d z = 0` its logarithmic
  derivative is `∑ᶠ u, d u / (z - u)`;
* `Function.FactorizedRational.logDeriv_sub_sum_eq`: a local factorization `f = P * g`
  identifies the logarithmic derivative remaining after subtracting the divisor contribution;
* `Function.FactorizedRational.finprod_eq_finprod_mul_finprod_sub`: if `d'` vanishes wherever `d`
  does, it is the product of the factorized rational functions with exponents `d'` and `d - d'`.

It also bounds the partial-fraction sums `∑ᶠ u, d u / (z - u)` occurring in these formulas:

* `TauCeti.norm_finsum_div_sub_sub_div_sub_le`: for nonnegative integer multiplicities indexed
  by complex points, the sum differs from its term at one point by at most the total
  multiplicity over the distance to the others.
-/

public section

namespace Function.FactorizedRational

open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {d : 𝕜 → ℤ}

/-- The value at `y` of the finitely supported product `∏ᶠ u, (· - u) ^ d u`, as a finite
product over the support of `d`. -/
theorem finprod_apply_eq_prod (hd : d.support.Finite) (y : 𝕜) :
    (∏ᶠ u, (· - u) ^ d u) y = ∏ u ∈ hd.toFinset, (y - u) ^ d u :=
  (congrFun (finprod_eq_fun hd) y).trans <|
    finprod_eq_prod_of_mulSupport_subset _ fun u hu ↦
      hd.mem_toFinset.2 fun h ↦ hu (by simp [h])

/-- **Logarithmic derivative of a factorized rational function.** If `d` has finite support,
then at a point `z` with `d z = 0` the logarithmic derivative of `∏ᶠ u, (· - u) ^ d u` is
`∑ᶠ u, d u / (z - u)`. -/
theorem logDeriv_eq_finsum (hd : d.support.Finite) {z : 𝕜} (hz : d z = 0) :
    logDeriv (∏ᶠ u, (· - u) ^ d u) z = ∑ᶠ u, (d u : 𝕜) / (z - u) := by
  classical
  have hzu (u : 𝕜) (hu : u ∈ hd.toFinset) : z - u ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hd.mem_toFinset.1 hu (h ▸ hz)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hd.toFinset)
      (by rw [mulSupport d, hd.coe_toFinset])]
  simp only [Pi.pow_def]
  rw [logDeriv_prod (f := fun u w ↦ (w - u) ^ d u) (fun u hu ↦ zpow_ne_zero _ (hzu u hu))
      fun u hu ↦ (differentiableAt_id.sub_const u).zpow (.inl (hzu u hu)),
    finsum_eq_sum_of_support_subset (s := hd.toFinset)]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [logDeriv_fun_zpow (f := fun w ↦ w - u) (by fun_prop)]
    simp [logDeriv_apply, div_eq_mul_inv]
  · exact fun u hu ↦ hd.mem_toFinset.2 fun h ↦ hu (by simp [h])

/-- A local factorization into a factorized rational function and a differentiable nonzero
cofactor identifies the remaining logarithmic derivative, with the same integer multiplicities
as the factorization. -/
theorem logDeriv_sub_sum_eq {f g : 𝕜 → 𝕜} (hd : d.support.Finite) {z : 𝕜}
    (hdz : d z = 0) (hg : DifferentiableAt 𝕜 g z) (hg₀ : g z ≠ 0)
    (hfg : f =ᶠ[𝓝 z] (∏ᶠ u, (· - u) ^ d u) * g) :
    logDeriv f z - ∑ u ∈ hd.toFinset, (d u : 𝕜) / (z - u) = logDeriv g z := by
  rw [(logDeriv_congr_nhds hfg).eq_of_nhds,
    logDeriv_mul (f := ∏ᶠ u, (· - u) ^ d u) z (ne_zero hdz) hg₀
      (analyticAt (by simp [hdz])).differentiableAt hg,
    logDeriv_eq_finsum hd hdz,
    finsum_eq_sum_of_support_subset _ (s := hd.toFinset)
      (fun u hu ↦ hd.mem_toFinset.mpr fun hzero ↦ hu (by simp [hzero]))]
  simp

/-- **Splitting a factorized rational function.** If `d` has finite support and `d'` vanishes
wherever `d` does, then `∏ᶠ u, (· - u) ^ d u` is the product of the factorized rational functions
with exponents `d'` and `d - d'`. -/
theorem finprod_eq_finprod_mul_finprod_sub {d' : 𝕜 → ℤ} (hd : d.support.Finite)
    (h : d'.support ⊆ d.support) :
    (∏ᶠ u, (· - u) ^ d u) = (∏ᶠ u, (· - u) ^ d' u) * ∏ᶠ u, (· - u) ^ (d u - d' u) := by
  have hfin {e : 𝕜 → ℤ} (he : e.support.Finite) :
      (fun u ↦ (· - u) ^ e u : 𝕜 → 𝕜 → 𝕜).HasFiniteMulSupport := by
    rw [Function.HasFiniteMulSupport, mulSupport]
    exact he
  -- `d'` vanishes wherever `d` does.
  have h' {u : 𝕜} (hdu : d u = 0) : d' u = 0 := notMem_support.1 fun hu ↦ h hu hdu
  have hsub : (fun u ↦ d u - d' u).support.Finite := hd.subset fun u hu hdu ↦
    hu <| by simp [hdu, h' hdu]
  rw [← finprod_mul_distrib (hfin (hd.subset h)) (hfin hsub)]
  refine finprod_congr fun u ↦ funext fun x ↦ ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [← zpow_add']
  · simp
  · by_cases hdu : d u = 0
    · exact .inr (.inr ⟨h' hdu, by simp [hdu, h' hdu]⟩)
    · exact .inr (.inl (by simpa using hdu))

end Function.FactorizedRational

namespace TauCeti

/-- **Separating one pole from a partial-fraction sum.** Let `D : ℂ → ℤ` be nonnegative with
finite support, such as the divisor of an analytic function on a closed disc, and let `δ > 0`
bound from below the distance from `z` to every point `ρ ≠ β` of the support. Then the sum of
`D ρ / (z - ρ)` differs from its term at `β` by at most the total multiplicity `∑ D ρ` divided
by `δ`. The term at `β` is `0` when `β` is off the support. -/
theorem norm_finsum_div_sub_sub_div_sub_le {D : ℂ → ℤ} (hD : ∀ ρ, 0 ≤ D ρ)
    (hfin : (Function.support D).Finite) {z β : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ ρ, D ρ ≠ 0 → ρ ≠ β → δ ≤ ‖z - ρ‖) :
    ‖∑ᶠ ρ, (D ρ : ℂ) / (z - ρ) - (D β : ℂ) / (z - β)‖ ≤ (∑ᶠ ρ, (D ρ : ℝ)) / δ := by
  classical
  set S := hfin.toFinset
  have hmem {ρ : ℂ} : ρ ∈ S ↔ D ρ ≠ 0 := by simp [S]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun ρ hρ ↦ hmem.2 fun h ↦ hρ (by simp [h]),
    finsum_eq_sum_of_support_subset _ (s := S) fun ρ hρ ↦ hmem.2 fun h ↦ hρ (by simp [h])]
  have herase : ∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ) - (D β : ℂ) / (z - β) =
      ∑ ρ ∈ S.erase β, (D ρ : ℂ) / (z - ρ) := by
    by_cases hβ : β ∈ S
    · rw [← Finset.add_sum_erase S _ hβ, add_sub_cancel_left]
    · rw [Finset.erase_eq_of_notMem hβ, not_ne_iff.mp (mt hmem.2 hβ), Int.cast_zero, zero_div,
        sub_zero]
  rw [herase, Finset.sum_div]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun ρ hρ ↦ ?_).trans <|
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset β S) fun ρ _ _ ↦
      div_nonneg (Int.cast_nonneg (hD ρ)) hδ.le
  rw [norm_div, Complex.norm_intCast, abs_of_nonneg (Int.cast_nonneg (hD ρ))]
  exact div_le_div_of_nonneg_left (Int.cast_nonneg (hD ρ)) hδ
    (hsep ρ (hmem.1 (Finset.mem_of_mem_erase hρ)) (Finset.ne_of_mem_erase hρ))

end TauCeti
