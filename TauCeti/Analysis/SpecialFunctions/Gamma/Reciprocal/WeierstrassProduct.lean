/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.CanonicalProduct.PrimaryProduct
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The Weierstrass product for the reciprocal Gamma function

For every complex `z`,

`Γ(z)⁻¹ = z e^{γ z} ∏_{n ≥ 1} (1 + z / n) e^{-z / n}`,

where `γ` is the Euler–Mascheroni constant (DLMF, eq. 5.8.2). Mathlib's inverse is total, so at
the poles `z = 0, -1, -2, …` of `Γ` both sides vanish: the left side is `0⁻¹ = 0`, and on the
right either `z = 0` or a factor `1 + z / n` vanishes.

The one-sided genus-one product `∏_{n ≥ 1} (1 + z / n) e^{-z / n}` converges locally uniformly
on `ℂ`, and its limit is an entire function with a simple zero at each negative integer and no
other zeros. Its factors are the genus-one primary factors `E₁(z / a_n)` with zeros
`a_n = -n`, and `∑ n⁻²` converges, so these facts are instances of the general primary-product
theory (`Complex.hasProdLocallyUniformlyOn_weierstrassFactor_div`,
`Complex.tprod_weierstrassFactor_div_eq_zero_iff`,
`Complex.analyticOrderAt_tprod_weierstrassFactor_div`).

The identity is the limit of Euler's finite product in Weierstrass form,
`GammaSeq z n⁻¹ = z (∏_{k ≤ n} E₁(-z / k)) e^{z (H_n - log n)}` (`Complex.inv_GammaSeq_eq`):
the partial products converge to the infinite product, `H_n - log n → γ`
(`Real.tendsto_harmonic_sub_log`), and `GammaSeq z n → Γ(z)` (`Complex.GammaSeq_tendsto_Gamma`),
which identifies the limit with `Γ(z)⁻¹` wherever `Γ(z) ≠ 0`.

## Main results

* `Complex.hasProdLocallyUniformly_one_add_div_mul_exp_neg`: the product
  `∏_{n ≥ 1} (1 + z / n) e^{-z / n}` converges locally uniformly on `ℂ`.
* `Complex.differentiable_tprod_one_add_div_mul_exp_neg`: its limit is entire.
* `Complex.tprod_one_add_div_mul_exp_neg_eq_zero_iff`,
  `Complex.analyticOrderAt_tprod_one_add_div_mul_exp_neg`: its zeros are exactly the negative
  integers, and they are simple.
* `Complex.inv_Gamma_eq_mul_tprod`: the Weierstrass product formula for `Γ(z)⁻¹`, for every `z`.
* `Complex.tendstoLocallyUniformly_inv_Gamma_prod`, `Complex.tendsto_inv_Gamma_prod`: the
  normalized partial products `z e^{γ z} ∏_{n ≤ N} (1 + z / n) e^{-z / n}` converge to `Γ(z)⁻¹`,
  locally uniformly on `ℂ`.

## References

* [NIST DLMF, equation 5.8.2](https://dlmf.nist.gov/5.8.E2).
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §12.1.
-/

public section

open Filter Finset Topology

namespace Complex

/-- The `n`th factor `(1 + z / (n + 1)) e^{-z / (n + 1)}` is the genus-one primary factor with
zero at `-(n + 1)`. -/
private theorem one_add_div_mul_exp_neg_eq_weierstrassFactor (n : ℕ) (z : ℂ) :
    (1 + z / (n + 1)) * exp (-(z / (n + 1))) = weierstrassFactor 1 (z / -((n : ℂ) + 1)) := by
  rw [div_neg, weierstrassFactor_one_left, sub_neg_eq_add]

/-- The zeros `-(n + 1)` satisfy the genus-one summability hypothesis of the primary-product
theory: `∑ (R / (n + 1))²` converges for every `R`. -/
private theorem summable_div_norm_neg_natCast_add_one_sq (R : ℝ) :
    Summable fun n : ℕ ↦ (R / ‖-((n : ℂ) + 1)‖) ^ (1 + 1) := by
  have h : Summable fun n : ℕ ↦ R ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  refine h.congr fun n ↦ ?_
  rw [norm_neg, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  ring

/-- **The one-sided genus-one product converges locally uniformly.** The infinite product
`∏_{n ≥ 1} (1 + z / n) e^{-z / n}` converges locally uniformly on `ℂ`. -/
theorem hasProdLocallyUniformly_one_add_div_mul_exp_neg :
    HasProdLocallyUniformly (fun (n : ℕ) (z : ℂ) ↦ (1 + z / (n + 1)) * exp (-(z / (n + 1))))
      (fun z ↦ ∏' n : ℕ, (1 + z / (n + 1)) * exp (-(z / (n + 1)))) := by
  simp_rw [one_add_div_mul_exp_neg_eq_weierstrassFactor]
  exact hasProdLocallyUniformly_of_forall_compact fun _ hK ↦
    hasProdUniformlyOn_weierstrassFactor_div (p := fun _ ↦ 1)
      (fun R _ ↦ summable_div_norm_neg_natCast_add_one_sq R) hK

/-- The one-sided genus-one product `∏_{n ≥ 1} (1 + z / n) e^{-z / n}` is an entire function. -/
theorem differentiable_tprod_one_add_div_mul_exp_neg :
    Differentiable ℂ fun z ↦ ∏' n : ℕ, (1 + z / (n + 1)) * exp (-(z / (n + 1))) := by
  simp_rw [one_add_div_mul_exp_neg_eq_weierstrassFactor]
  exact differentiable_tprod_weierstrassFactor_div (p := fun _ ↦ 1)
    fun R _ ↦ summable_div_norm_neg_natCast_add_one_sq R

/-- The one-sided genus-one product `∏_{n ≥ 1} (1 + z / n) e^{-z / n}` vanishes exactly at the
negative integers. -/
theorem tprod_one_add_div_mul_exp_neg_eq_zero_iff (z : ℂ) :
    ∏' n : ℕ, (1 + z / (n + 1)) * exp (-(z / (n + 1))) = 0 ↔ ∃ n : ℕ, z = -((n : ℂ) + 1) := by
  simp_rw [one_add_div_mul_exp_neg_eq_weierstrassFactor]
  rw [tprod_weierstrassFactor_div_eq_zero_iff (p := fun _ ↦ 1)
    fun R _ ↦ summable_div_norm_neg_natCast_add_one_sq R]
  refine exists_congr fun n ↦ ⟨fun h ↦ h.2.symm, fun h ↦ ⟨?_, h.symm⟩⟩
  exact neg_ne_zero.mpr (Nat.cast_add_one_ne_zero n)

open scoped Classical in
/-- The zeros of the one-sided genus-one product `∏_{n ≥ 1} (1 + z / n) e^{-z / n}` are simple:
its analytic order is `1` at each negative integer and `0` elsewhere. -/
theorem analyticOrderAt_tprod_one_add_div_mul_exp_neg (z : ℂ) :
    analyticOrderAt (fun w ↦ ∏' n : ℕ, (1 + w / (n + 1)) * exp (-(w / (n + 1)))) z =
      if ∃ n : ℕ, z = -((n : ℂ) + 1) then 1 else 0 := by
  simp_rw [one_add_div_mul_exp_neg_eq_weierstrassFactor]
  rw [analyticOrderAt_tprod_weierstrassFactor_div (p := fun _ ↦ 1)
    fun R _ ↦ summable_div_norm_neg_natCast_add_one_sq R]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have hset : {n : ℕ | -((n : ℂ) + 1) ≠ 0 ∧ -((n : ℂ) + 1) = -((m : ℂ) + 1)} = {m} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, neg_inj, add_left_inj, Nat.cast_inj,
        and_iff_right_iff_imp]
      exact fun _ ↦ neg_ne_zero.mpr (Nat.cast_add_one_ne_zero (R := ℂ) n)
    rw [hset, Set.ncard_singleton, Nat.cast_one]
  · have hset : {n : ℕ | -((n : ℂ) + 1) ≠ 0 ∧ -((n : ℂ) + 1) = z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ h ⟨n, hn.2.symm⟩
    rw [hset, Set.ncard_empty, Nat.cast_zero]

/-- **The Weierstrass product for the reciprocal Gamma function** (DLMF 5.8.2). For every
complex `z`, `Γ(z)⁻¹ = z e^{γ z} ∏_{n ≥ 1} (1 + z / n) e^{-z / n}`, where `γ` is the
Euler–Mascheroni constant. At the poles of `Γ` both sides are `0`. -/
theorem inv_Gamma_eq_mul_tprod (z : ℂ) :
    (Gamma z)⁻¹ = z * exp (Real.eulerMascheroniConstant * z) *
      ∏' n : ℕ, (1 + z / (n + 1)) * exp (-(z / (n + 1))) := by
  set P : ℂ := ∏' n : ℕ, (1 + z / (n + 1)) * exp (-(z / (n + 1)))
  by_cases hΓ : Gamma z = 0
  · -- At a pole `z = -m`, either `z = 0` or the factor with index `m - 1` vanishes.
    obtain ⟨m, rfl⟩ := (Gamma_eq_zero_iff z).mp hΓ
    rw [hΓ, inv_zero]
    rcases m with _ | m
    · simp
    · have hP : P = 0 := (tprod_one_add_div_mul_exp_neg_eq_zero_iff _).mpr ⟨m, by push_cast; ring⟩
      rw [hP, mul_zero]
  -- Elsewhere, compare the limits of Euler's finite products.
  have hprod : Tendsto (fun n ↦ ∏ j ∈ range n, (1 + z / (j + 1)) * exp (-(z / (j + 1)))) atTop
      (𝓝 P) :=
    hasProdLocallyUniformly_one_add_div_mul_exp_neg.hasProd.tendsto_prod_nat
  have hexp : Tendsto (fun n : ℕ ↦ exp (z * ((harmonic n : ℂ) - Real.log n))) atTop
      (𝓝 (exp (Real.eulerMascheroniConstant * z))) := by
    have h := ((continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log).const_mul z
    rw [mul_comm z] at h
    refine ((continuous_exp.tendsto _).comp h).congr fun n ↦ ?_
    simp
  have hlim : Tendsto (fun n ↦ (GammaSeq z n)⁻¹) atTop
      (𝓝 (z * P * exp (Real.eulerMascheroniConstant * z))) := by
    refine ((hprod.const_mul z).mul hexp).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [inv_GammaSeq_eq z hn]
    simp_rw [neg_div, weierstrassFactor_one_left, sub_neg_eq_add]
  rw [tendsto_nhds_unique ((GammaSeq_tendsto_Gamma z).inv₀ hΓ) hlim]
  ring

/-- **Locally uniform convergence to the reciprocal Gamma function.** The normalized partial
products `z e^{γ z} ∏_{n ≤ N} (1 + z / n) e^{-z / n}` converge to `Γ(z)⁻¹` locally uniformly
on `ℂ`. -/
theorem tendstoLocallyUniformly_inv_Gamma_prod :
    TendstoLocallyUniformly
      (fun (N : ℕ) (z : ℂ) ↦ z * exp (Real.eulerMascheroniConstant * z) *
        ∏ n ∈ range N, (1 + z / (n + 1)) * exp (-(z / (n + 1))))
      (fun z ↦ (Gamma z)⁻¹) atTop := by
  set c : ℂ → ℂ := fun z ↦ z * exp (Real.eulerMascheroniConstant * z)
  have hc : Continuous c := by fun_prop
  have h := (TauCeti.tendstoLocallyUniformly_const c).fun_mul₀
    hasProdLocallyUniformly_one_add_div_mul_exp_neg.tendstoLocallyUniformly_finsetRange hc
    differentiable_tprod_one_add_div_mul_exp_neg.continuous
  rwa [show (fun z ↦ (Gamma z)⁻¹) = fun z ↦ c z * ∏' n : ℕ, (1 + z / (n + 1)) *
    exp (-(z / (n + 1))) from funext inv_Gamma_eq_mul_tprod]

/-- The normalized partial products `z e^{γ z} ∏_{n ≤ N} (1 + z / n) e^{-z / n}` converge to
`Γ(z)⁻¹` for every complex `z`. -/
theorem tendsto_inv_Gamma_prod (z : ℂ) :
    Tendsto (fun N : ℕ ↦ z * exp (Real.eulerMascheroniConstant * z) *
      ∏ n ∈ range N, (1 + z / (n + 1)) * exp (-(z / (n + 1)))) atTop (𝓝 (Gamma z)⁻¹) :=
  tendstoLocallyUniformly_inv_Gamma_prod.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ z)

end Complex
