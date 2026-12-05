/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.ModularUnit
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LogarithmicOrder
import TauCeti.Data.Int.Cast.Divisibility

/-!
# Orders of Siegel modular units at cusps

The logarithmic q-order of `g_r` at the cusp represented by `γ ∞` is
`B₂({(r γ)₁})/2`, with row-vector multiplication by `γ`. For a finite product
`∏ g_{aᵢ/N}^{mᵢ}` satisfying the Kubert–Lang conditions, multiplying the sum of these
orders by the cusp width `N` gives its integer order on `X(N)`. This identifies the order of
the existing meromorphic function, rather than introducing a separate notion of order.

The logarithmic limits also hold for arbitrary real parameters outside `ℤ²`, at every cusp
`γ ∞`, and for finite products with integral exponents. At `γ ∞` the logarithmic order is
`B₂({(r γ)₁})/2`, since the root of unity in the transformation law has norm one.

## References

* D. S. Kubert, S. Lang, *Modular Units*, Chapter 2, §1.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Proposition 2.3(i).
-/

public noncomputable section

open Complex Filter Matrix UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped Real Topology MatrixGroups

namespace TauCeti.ModularForm

/-- Right multiplication by `γ ∈ SL(2, ℤ)` keeps a real row vector outside `ℤ²`:
multiplying back by `γ⁻¹` would otherwise put the original vector in `ℤ²`. -/
private lemma vecMul_map_ne_intCast {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (γ : SL(2, ℤ)) (s : Fin 2 → ℤ) :
    r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) ≠ fun i ↦ (s i : ℝ) := by
  intro hs
  apply hr (s ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
  have h := congrArg
    (fun v ↦ v ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) hs
  have hcancel := SpecialLinearGroup.vecMul_map_inv_vecMul_map (Int.castRingHom ℝ) r γ⁻¹
  rw [inv_inv] at hcancel
  rw [hcancel] at h
  exact h.trans (funext fun j ↦ ((Int.castRingHom ℝ).map_vecMul _ s j).symm)

/-- The logarithmic q-order at the cusp `γ ∞` is `B₂({(r γ)₁})/2`.
The root of unity in the transformation law has norm one and contributes no order. -/
theorem tendsto_log_norm_siegelFunction_smul_div_log_norm_q {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (γ : SL(2, ℤ)) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖siegelFunction r ↑(γ • τ)‖ /
      Real.log ‖cexp (2 * π * I * (τ : ℂ))‖) atImInfty
      (𝓝 (bernoulliFun 2
        (Int.fract ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) / 2)) := by
  obtain ⟨ε, hε, htrans⟩ := exists_siegelFunction_smul_eq_mul γ
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hε (by norm_num)
  apply (tendsto_log_norm_siegelFunction_div_log_norm_q_fract (vecMul_map_ne_intCast hr γ)).congr
  exact fun τ ↦ by rw [htrans, norm_mul, hnorm, one_mul]

/-- Logarithmic q-orders add for finite products of integral powers, at every cusp.
Negative exponents are allowed, and only parameters with nonzero exponent need lie outside `ℤ²`. -/
theorem tendsto_log_norm_prod_siegelFunction_zpow_smul_div_log_norm_q
    {ι : Type*} (s : Finset ι) (r : ι → Fin 2 → ℝ) (m : ι → ℤ)
    (hr : ∀ i ∈ s, m i ≠ 0 → ∀ t : Fin 2 → ℤ, r i ≠ fun j ↦ (t j : ℝ))
    (γ : SL(2, ℤ)) :
    Tendsto (fun τ : ℍ ↦ Real.log ‖∏ i ∈ s, siegelFunction (r i) ↑(γ • τ) ^ m i‖ /
      Real.log ‖cexp (2 * π * I * (τ : ℂ))‖) atImInfty
      (𝓝 (∑ i ∈ s, (m i : ℝ) * (bernoulliFun 2
        (Int.fract ((r i ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) / 2))) := by
  have hterm (i : ι) (hi : i ∈ s) :
      Tendsto (fun τ : ℍ ↦ (m i : ℝ) * (Real.log ‖siegelFunction (r i) ↑(γ • τ)‖ /
        Real.log ‖cexp (2 * π * I * (τ : ℂ))‖)) atImInfty
        (𝓝 ((m i : ℝ) * (bernoulliFun 2
          (Int.fract ((r i ᵥ*
            (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) / 2))) := by
    by_cases hm : m i = 0
    · simp only [hm, Int.cast_zero, zero_mul]
      exact tendsto_const_nhds
    · exact (tendsto_log_norm_siegelFunction_smul_div_log_norm_q (hr i hi hm) γ).const_mul
        (m i : ℝ)
  have h := tendsto_finsetSum s hterm
  apply h.congr
  intro τ
  rw [norm_prod]
  simp_rw [norm_zpow]
  rw [Real.log_prod (fun i hi ↦ ?_)]
  swap
  · by_cases hm : m i = 0
    · simp [hm]
    · exact zpow_ne_zero _ (norm_ne_zero_iff.mpr
        (siegelFunction_ne_zero (hr i hi hm) (γ • τ).im_pos))
  simp only [Real.log_zpow, Finset.sum_div, mul_div_assoc]

/-- The integer order of a Siegel modular unit at the cusp represented by `γ ∞` is
`N ∑ mᵢ B₂({((aᵢ/N) γ)₁})/2`. The order is finite by nonvanishing of the modular unit;
`untop₀` lets the formula be expressed as a real equality without rounding its right side. -/
theorem order_siegelMeromorphicFunction_ofCusp {N : ℕ} [NeZero N]
    {ι : Type*} {s : Finset ι} {a : ι → Fin 2 → ℤ} {m : ι → ℤ}
    (h : IsSiegelUnitData N s a m) (γ : SL(2, ℤ)) :
    ((MeromorphicFunction.order
      (ofCusp ((CongruenceSubgroup.Gamma N).cuspOrbitOfSL2Z γ))
      (siegelMeromorphicFunction N s a m)).untop₀ : ℝ) =
      (N : ℝ) * ∑ i ∈ s, (m i : ℝ) * (bernoulliFun 2 (Int.fract
        (((fun j ↦ (a i j : ℝ) / N) ᵥ*
          (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) / 2) := by
  let F := siegelMeromorphicFunction N s a m
  let D := (cuspDatumInftyGamma N).conj (conjAct_sl2zToPSL2R_smul_map_Gamma γ)
  have hD : D.cuspOrbit = (CongruenceSubgroup.Gamma N).cuspOrbitOfSL2Z γ := by
    apply Subtype.ext
    rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val,
      Subgroup.CuspDatum.conj_cusp, cuspDatumInftyGamma_cusp]
  have hF : F ≠ 0 := siegelMeromorphicFunction_ne_zero h
  have hn : MeromorphicFunction.order (ofCusp D.cuspOrbit) F =
      ((MeromorphicFunction.order (ofCusp D.cuspOrbit) F).untop₀ : ℤ) :=
    (WithTop.coe_untop₀_of_ne_top ((MeromorphicFunction.order _).ne_top_iff.mpr hF)).symm
  have hlim := tendsto_log_norm_finitePart_div_log_norm_qParam D F hn
  have hprod := tendsto_log_norm_prod_siegelFunction_zpow_smul_div_log_norm_q s
    (fun i j ↦ (a i j : ℝ) / N) m
    (fun i hi _ ↦ Int.fun_cast_div_natCast_ne_fun_cast (h.not_dvd i hi)) γ
  -- In the cusp coordinate of `D`, points are moved by `γ` and the q-parameter has width `N`.
  have hscaling (τ : ℍ) : D.scaling⁻¹ • τ = γ • τ := by
    rw [Subgroup.CuspDatum.conj_scaling, cuspDatumInftyGamma_scaling, one_mul, inv_inv,
      UpperHalfPlane.sl2zToPSL2R_smul]
  have hwidth : D.width = N := by
    rw [Subgroup.CuspDatum.conj_width, cuspDatumInftyGamma_width]
  have hq (τ : ℍ) : Real.log ‖Function.Periodic.qParam D.width τ‖ =
      Real.log ‖cexp (2 * π * I * (τ : ℂ))‖ / N := by
    rw [hwidth, Function.Periodic.norm_qParam, Complex.norm_exp_two_pi_mul_I_mul,
      Real.log_exp, Real.log_exp]
    ring
  have hnorm (τ : ℍ) :
      Real.log ‖F.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • τ)))‖ /
          Real.log ‖Function.Periodic.qParam D.width τ‖ / N =
        Real.log ‖∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i‖ /
          Real.log ‖cexp (2 * π * I * (τ : ℂ))‖ := by
    rw [hscaling, finitePart_siegelMeromorphicFunction_ofQuotient_mk h, hq]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
  have heq := tendsto_nhds_unique ((hlim.div_const (N : ℝ)).congr hnorm) hprod
  rw [hD] at heq
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne N))).mp heq |>.trans (mul_comm _ _)

end TauCeti.ModularForm
