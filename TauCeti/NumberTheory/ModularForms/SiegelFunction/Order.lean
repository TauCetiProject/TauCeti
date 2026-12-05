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

The logarithmic limits for arbitrary real parameters outside `ℤ²` are in
`TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics`.

## References

* D. S. Kubert, S. Lang, *Modular Units*, Chapter 2, §1.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Proposition 2.3(i).
-/

public noncomputable section

open Complex Filter Matrix UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open scoped Real Topology MatrixGroups

namespace TauCeti.ModularForm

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
  have hnorm (τ : ℍ) :
      Real.log ‖F.finitePart (ofQuotient (Quotient.mk _ (D.scaling⁻¹ • τ)))‖ /
          Real.log ‖Function.Periodic.qParam D.width τ‖ / N =
        Real.log ‖∏ i ∈ s, siegelFunction (fun j ↦ (a i j : ℝ) / N) ↑(γ • τ) ^ m i‖ /
          Real.log ‖cexp (2 * π * I * (τ : ℂ))‖ := by
    simp only [D, Subgroup.CuspDatum.conj_scaling, cuspDatumInftyGamma_scaling,
      one_mul, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul, F,
      finitePart_siegelMeromorphicFunction_ofQuotient_mk h,
      Subgroup.CuspDatum.conj_width, cuspDatumInftyGamma_width,
      Function.Periodic.norm_qParam, Complex.norm_exp_two_pi_mul_I_mul,
      Real.log_exp]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
  have heq := tendsto_nhds_unique ((hlim.div_const (N : ℝ)).congr hnorm) hprod
  rw [hD] at heq
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne N))).mp heq |>.trans (mul_comm _ _)

end TauCeti.ModularForm
