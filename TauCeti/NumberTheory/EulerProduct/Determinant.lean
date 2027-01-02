/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerProduct.NormSum
public import TauCeti.RepresentationTheory.Continuous.Character
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.SpecificLimits.NormalizedSum

/-!
# Character asymptotics from determinant Euler products

Following K. S. Kedlaya, *Notes on analytic number theory*, §§24.1–24.3, write each product
on `Re s > 1` as `(s - 1) ^ (-c) * M s`, with `M` analytic and nonzero on `Re s ≥ 1`.
The scalar product has a simple pole at one. For the determinant product,
`ContRepresentation.exists_character_eq_sum_and_det_eq_prod` gives the local roots for
`TauCeti.tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub`. This yields a character
asymptotic for arbitrary index sets. For sequences in norm order with bounded multiplicities,
dividing by the scalar counting asymptotic gives prefix averages tending to `c`.

On `Re s > 1` the determinant product needs no hypothesis beyond the scalar one: it converges to
a function analytic and nonvanishing there (`ContRepresentation.exists_analyticOnNhd_hasProd_det`).
-/

public section

open Filter Finset TauCeti
open scoped Topology BigOperators

namespace ContRepresentation

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The character sum up to norm `x` equals `c * x / log x + o(x / log x)`, where the
determinant Euler product has order `-c` at one and the scalar Euler product has a simple
pole. The indexing family need not be ordered. -/
theorem tendsto_finsum_character_mul_log_div_of_hasProd_det (π : ContRepresentation ℂ G V)
    (hπ : Continuous π) (hu : π.IsUnitary) {I : Type*} {x : I → G} {N : I → ℕ}
    (hN : ∀ i, N i ≠ 0)
    {M₀ : ℂ → ℂ} (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s)
    (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s))
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (LinearMap.det (1 - (N i : ℂ) ^ (-s) • (π (x i) : V →ₗ[ℂ] V)))⁻¹)
        ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun r : ℝ ↦ (∑ᶠ (i) (_ : (N i : ℝ) ≤ r), π.character hπ (x i)) *
      (Real.log r : ℂ) / r) atTop (𝓝 c) := by
  choose α hα hχ hdet using fun i ↦ π.exists_character_eq_sum_and_det_eq_prod hπ hu (x i)
  simp_rw [hχ]
  refine TauCeti.tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub hN
    (fun i j ↦ (hα i j).le) hM₀ hM₀0 hprod₀ hM hM0 ?_
  intro s hs
  simpa only [hdet] using hprod s hs

/-- Suppose the scalar Euler product over positive integers `N i` equals `(s - 1)⁻¹ M₀(s)` on
`Re s > 1`, with `M₀` nonvanishing on `Re s ≥ 1`. For a unitary representation, the determinant
Euler product `∏ᵢ det(1 - N i ^ (-s) π(x i))⁻¹` then converges on `Re s > 1` to a function
analytic and nonvanishing there. -/
theorem exists_analyticOnNhd_hasProd_det (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (hu : π.IsUnitary) {I : Type*} {x : I → G} {N : I → ℕ} (hN : ∀ i, N i ≠ 0)
    {M₀ : ℂ → ℂ} (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s)) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P {s | 1 < s.re} ∧ (∀ s, P s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (LinearMap.det (1 - (N i : ℂ) ^ (-s) • (π (x i) : V →ₗ[ℂ] V)))⁻¹)
        (P s) := by
  choose α hα _ hdet using fun i ↦ π.exists_character_eq_sum_and_det_eq_prod hπ hu (x i)
  simp_rw [hdet]
  exact TauCeti.exists_analyticOnNhd_hasProd_inv_prod_one_sub hN (fun i j ↦ (hα i j).le) hM₀0
    hprod₀

end ContRepresentation

variable {N : ℕ → ℕ} {B : ℕ} {M₀ : ℂ → ℂ}

/-- Suppose the scalar Euler product has a simple pole at one and the determinant product
has order `-c` there, with the remaining factors analytic and nonzero on `Re s ≥ 1`.
In nondecreasing norm order with bounded multiplicities, the prefix averages of the unitary
character converge to `c`. -/
theorem ContRepresentation.tendsto_expect_character_of_hasProd_det
    {G : Type*} [Monoid G] [TopologicalSpace G] {x : ℕ → G}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (hu : π.IsUnitary)
    (hmono : Monotone N) (hB : ∀ i, N i < N (i + B)) (hN : ∀ i, N i ≠ 0)
    (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s) (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s))
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (LinearMap.det (1 - (N i : ℂ) ^ (-s) • (π (x i) : V →ₗ[ℂ] V)))⁻¹)
        ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun n ↦ 𝔼 i ∈ range n, π.character hπ (x i)) atTop (𝓝 c) := by
  have hχ := hmono.tendsto_log_div_smul_sum_range hB
    (fun i ↦ π.norm_character_apply_le hπ hu (x i)) (c := (c : ℂ)) (by
      simpa only [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, mul_comm] using
        π.tendsto_finsum_character_mul_log_div_of_hasProd_det hπ hu hN hM₀ hM₀0 hprod₀ hM hM0 hprod)
  have hcount : Tendsto (fun n ↦ Real.log (N n) / N n * (n : ℝ)) atTop (𝓝 1) := by
    suffices Tendsto (fun r : ℝ ↦ (Real.log r / r) • ∑ᶠ _i ∈ {i | (N i : ℝ) ≤ r}, (1 : ℝ))
        atTop (𝓝 1) by
      simpa using hmono.tendsto_log_div_smul_sum_range hB (f := fun _ ↦ 1)
        (fun _ ↦ le_refl ‖(1 : ℝ)‖) this
    simpa only [Set.finsum_mem_const, nsmul_eq_mul, mul_one, smul_eq_mul, div_mul_eq_mul_div,
      mul_comm (Real.log _)] using
      tendsto_ncard_mul_log_div_of_hasProd_inv_one_sub hN hM₀ hM₀0 hprod₀
  have ht := (hcount.inv₀ one_ne_zero).smul hχ
  rw [inv_one, one_smul] at ht
  refine ht.congr' ?_
  filter_upwards [hcount.eventually_ne one_ne_zero] with n hn
  rw [← mul_smul, mul_inv_rev, inv_mul_cancel_right₀ (left_ne_zero_of_mul hn)]
  simp [Complex.real_smul, expect_eq_sum_div_card, div_eq_inv_mul]
