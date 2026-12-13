/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.LFunction.Residue
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Complex
import TauCeti.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.LSeries.Divisor.PowerSum
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic
import TauCeti.NumberTheory.ModularForms.LFunction.Abscissa
import TauCeti.NumberTheory.ModularForms.LFunction.Basic

/-!
# Checks for the abscissa of convergence

The `q`-expansion coefficients `240 σ₃(n)` of the Eisenstein series `E₄` give the L-series
`240 ζ(s) ζ(s - 3)` on `Re s > 4`. It converges absolutely exactly there, so its abscissa of
absolute convergence is `4`: the bound `k` of
`TauCeti.ModularFormClass.abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le` is attained in
weight `4`. As real `x ↓ 4`, `(x - 4) L(E₄, x) → 240 ζ(4) = 8π⁴/3`, where `L(E₄, x)` is
Mathlib's `LSeries` of the coefficients. The continued modular L-function has an exact
simple pole at `4` with the same residue. Its continuation agrees with the zeta product
away from `1` and `4`; at `1` its value is `240 ζ′(-2)`. `E₄` is not a cusp form: its constant
coefficient is `1`.

* For `Δ` the cusp bound `(k + 1) / 2 = 13 / 2` (`CuspForm.abscissaOfAbsConv_qExpansion_coeff_le`)
  gives the safe bound `7`, and the bound `k = 12` of
  `TauCeti.ModularFormClass.abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le` also holds. The
  abscissa of `Δ` is not `12`: that bound is not attained, and it does not replace the cusp bound.
* In weight one the bound is `1`.
* The zero form, and every form of weight `0`, has abscissa `⊥ = -∞`, which satisfies every upper
  bound.
-/

public section

open Complex Filter Topology UpperHalfPlane ModularForm EisensteinSeries
open TauCeti.ArithmeticFunction TauCeti.LSeries
open scoped LSeries.notation ArithmeticFunction.sigma Real MatrixGroups

namespace TauCeti.Examples.EisensteinAbscissa

private theorem coeff_E₄_eq {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 E₄).coeff n = ((240 : ℂ) • ↗(sigmaC 3)) n := by
  rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn, Pi.smul_apply, smul_eq_mul,
    (Nat.cast_ofNat : ((3 : ℕ) : ℂ) = 3).symm, sigmaC_natCast]
  simp

/-- `L(E₄, s) = 240 ζ(s) ζ(s - 3)` for `Re s > 4`. -/
theorem LSeries_E₄ {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n ↦ (qExpansion 1 E₄).coeff n) s =
      240 * (riemannZeta s * riemannZeta (s - 3)) := by
  rw [LSeries_congr (fun hn ↦ coeff_E₄_eq hn) s, LSeries_smul,
    LSeries_sigmaC (by norm_num; linarith)]

/-- The L-series of `E₄` converges absolutely exactly on `Re s > 4`. -/
theorem LSeriesSummable_E₄_iff {s : ℂ} :
    LSeriesSummable (fun n ↦ (qExpansion 1 E₄).coeff n) s ↔ 4 < s.re := by
  rw [LSeriesSummable_congr s (fun hn ↦ coeff_E₄_eq hn), LSeriesSummable.smul_iff (by norm_num),
    LSeriesSummable_sigmaC_iff]
  norm_num

/-- The abscissa of absolute convergence of `L(E₄, s)` is `4`. -/
theorem abscissaOfAbsConv_E₄ :
    LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 E₄).coeff n) = 4 := by
  have h := TauCeti.LSeries.abscissaOfAbsConv_eq_of_LSeriesSummable_iff
    (f := fun n ↦ (qExpansion 1 E₄).coeff n) (a := 4) fun _ ↦ LSeriesSummable_E₄_iff
  exact_mod_cast h

/-- `(x - 4) L(E₄, x) → 240 ζ(4) = 8π⁴/3` as real `x ↓ 4`, where `L(E₄, x)` is Mathlib's
`LSeries` of the coefficients. -/
theorem tendsto_sub_four_mul_LSeries_E₄ :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) - 4) * LSeries (fun n ↦ (qExpansion 1 E₄).coeff n) x)
      (𝓝[>] 4) (𝓝 (8 * (π : ℂ) ^ 4 / 3)) := by
  have hshift : Tendsto (fun x : ℝ ↦ x - 3) (𝓝[>] 4) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right 3).tendsto' 4 1 (by norm_num)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 4 < x)
    exact Set.mem_Ioi.mpr (by linarith)
  have hres := TauCeti.tendsto_sub_one_mul_riemannZeta_nhdsGT.comp hshift
  have hζ : Tendsto (fun x : ℝ ↦ riemannZeta x) (𝓝[>] 4) (𝓝 (riemannZeta 4)) := by
    have := (differentiableAt_riemannZeta (by norm_num : (4 : ℂ) ≠ 1)).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.tendsto 4)
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := (hζ.const_mul 240).mul hres
  rw [riemannZeta_four, mul_one] at hlim
  convert hlim.congr' ?_ using 2
  · ring
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 4 < x)
    rw [Function.comp_apply, LSeries_E₄ (by simpa using hx)]
    push_cast
    ring

/-- The meromorphic germ of the ordinary L-function of E₄ is the zeta product everywhere,
including at the removable singularity at `1` and the pole at `4`. -/
theorem L_E₄_eventuallyEq (s : ℂ) :
    ModularForm.L (by decide : (0 : ℤ) < 4) E₄ =ᶠ[𝓝[≠] s]
      fun z ↦ 240 * (riemannZeta z * riemannZeta (z - 3)) := by
  have hshift : Meromorphic (fun z : ℂ ↦ riemannZeta (z - 3)) := by
    simpa using TauCeti.meromorphic_riemannZeta
  have hprod := (Meromorphic.const (240 : ℂ)).mul (TauCeti.meromorphic_riemannZeta.mul hshift)
  apply (meromorphic_L (by decide : (0 : ℤ) < 4) E₄).meromorphicOn.eventuallyEq_of_isPreconnected
    hprod.meromorphicOn isPreconnected_univ (Set.mem_univ (6 : ℂ)) (Set.mem_univ s)
  have h6 : (5 : ℝ) < (6 : ℂ).re := by norm_num
  have hσ := Complex.continuous_re.continuousAt.tendsto.eventually (lt_mem_nhds h6)
  filter_upwards [hσ.filter_mono nhdsWithin_le_nhds] with z (hz : 5 < z.re)
  have h := ModularForm.LSeries_qExpansion_coeff_eq (by decide : (0 : ℤ) < 4) E₄
    (s := z) (by norm_num; exact hz)
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  simpa using h.symm.trans (LSeries_E₄ (by linarith))

/-- Away from `1` and `4`, the native continuation of E₄ is the ordinary zeta product. -/
theorem L_E₄_eq {s : ℂ} (h₁ : s ≠ 1) (h₄ : s ≠ 4) :
    ModularForm.L (by decide : (0 : ℤ) < 4) E₄ s =
      240 * (riemannZeta s * riemannZeta (s - 3)) := by
  have hL := ((analyticAt_L_iff (by decide : (0 : ℤ) < 4) E₄ s).2
    (Or.inl (by simpa using h₄))).continuousAt
  have hζ := (differentiableAt_riemannZeta h₁).continuousAt
  have hshift : ContinuousAt (fun z : ℂ ↦ riemannZeta (z - 3)) s := by
    apply ContinuousAt.comp (f := fun z : ℂ ↦ z - 3) (g := riemannZeta)
    · apply DifferentiableAt.continuousAt (differentiableAt_riemannZeta ?_)
      exact fun h ↦ h₄ (by linear_combination h)
    · fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq (hL.tendsto.mono_left nhdsWithin_le_nhds)
    (((hζ.mul hshift).const_mul 240).tendsto.mono_left nhdsWithin_le_nhds)
    (L_E₄_eventuallyEq s)

/-- At `1`, the trivial zero at `−2` cancels the pole of zeta. -/
theorem L_E₄_one :
    ModularForm.L (by decide : (0 : ℤ) < 4) E₄ 1 = 240 * deriv riemannZeta (-2) := by
  have hzero : riemannZeta (1 - 3) = 0 := by
    convert riemannZeta_neg_two_mul_nat_add_one 0 using 1
    norm_num
  have hd := (differentiableAt_riemannZeta (s := (1 : ℂ) - 3) (by norm_num)).hasDerivAt.comp
    1 ((hasDerivAt_id (1 : ℂ)).sub_const 3)
  have hd' : HasDerivAt (fun z : ℂ ↦ riemannZeta (z - 3)) (deriv riemannZeta (-2)) 1 := by
    simpa [Function.comp_def, show (1 - 3 : ℂ) = -2 by norm_num] using hd
  have h := ((riemannZeta_residue_one.mul hd'.tendsto_slope).const_mul 240)
  rw [one_mul] at h
  have hL := ((analyticAt_L_iff (by decide : (0 : ℤ) < 4) E₄ 1).2
    (Or.inl (by norm_num))).continuousAt
  refine tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds) (h.congr' ?_)
  filter_upwards [L_E₄_eventuallyEq 1, self_mem_nhdsWithin] with z hEq (hz : z ≠ 1)
  rw [hEq, slope_def_field, hzero, sub_zero]
  field_simp

private theorem valueAtInfty_translate_E {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    valueAtInfty (translate (E hk) ModularGroup.S) = 1 := by
  rw [coe_translate]
  refine (congrArg valueAtInfty ?_).trans (tendsto_E_atImInfty hk he).limUnder_eq
  exact SlashInvariantFormClass.slash_action_eq (Γ := 𝒮ℒ) (E hk) _ ⟨ModularGroup.S, rfl⟩

/-- The continued L-function of E₄ has residue `8π⁴/3` at `4` in the complex plane. -/
theorem residue_L_E₄ : TauCeti.Contour.residue (ModularForm.L (by decide : (0 : ℤ) < 4) E₄) 4 =
    8 * (π : ℂ) ^ 4 / 3 := by
  have hΓ := Complex.Gammaℂ_natCast_add_one 3
  norm_num [Nat.factorial] at hΓ
  have h := residue_L_weight (by decide : (0 : ℤ) < 4) E₄
  rw [valueAtInfty_translate_E _ (by decide : Even 4)] at h
  norm_num [hΓ] at h
  rw [h, div_div_eq_mul_div]
  ring

/-- The continuation of E₄ has a simple pole at weight four. -/
example : meromorphicOrderAt (ModularForm.L (by decide : (0 : ℤ) < 4) E₄) 4 = -1 := by
  apply meromorphicOrderAt_L_weight (by decide : (0 : ℤ) < 4) E₄
  rw [valueAtInfty_translate_E _ (by decide : Even 4)]
  exact one_ne_zero

/-- `E₄` is not a cusp form: its constant coefficient is `1`. -/
example (f : CuspForm 𝒮ℒ 4) : ⇑f ≠ ⇑E₄ := fun h ↦ by
  have h0 := CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
  rw [h, E_qExpansion_coeff_zero _ (by decide)] at h0
  exact one_ne_zero h0

end TauCeti.Examples.EisensteinAbscissa

namespace TauCeti.Examples.CuspAbscissa

open CongruenceSubgroup Matrix.SpecialLinearGroup _root_.LSeries

/-- For `Δ` the cusp bound gives abscissa at most `13 / 2 ≤ 7`, the bound `k = 12` holds as well,
and the abscissa is not `12`. -/
example : abscissaOfAbsConv (fun n ↦ (qExpansion 1 CuspForm.discriminant).coeff n) ≤
      ((7 : ℝ) : EReal) ∧
    abscissaOfAbsConv (fun n ↦ (qExpansion 1 CuspForm.discriminant).coeff n) ≤
      ((12 : ℝ) : EReal) ∧
    abscissaOfAbsConv (fun n ↦ (qExpansion 1 CuspForm.discriminant).coeff n) ≠
      ((12 : ℝ) : EReal) := by
  have h := CuspForm.abscissaOfAbsConv_qExpansion_coeff_le CuspForm.discriminant
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  have h₁₂ := TauCeti.ModularFormClass.abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le (N := 1)
    (Subgroup.map_le_range _ _) CuspForm.discriminant
  refine ⟨h.trans (EReal.coe_le_coe_iff.mpr (by norm_num)), by simpa using h₁₂,
    (h.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))).ne⟩

/-- In weight one the bound is `1`. -/
example {N : ℕ} [NeZero N] (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) :
    abscissaOfAbsConv (fun n ↦ (qExpansion 1 f).coeff n) ≤ ((1 : ℝ) : EReal) := by
  simpa using TauCeti.ModularFormClass.abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le le_rfl f

/-- The zero form, and every form of weight `0`, has abscissa `⊥`. -/
example {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 0) :
    abscissaOfAbsConv
        (fun n ↦ (qExpansion 1 (0 : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff n) = ⊥ ∧
      abscissaOfAbsConv (fun n ↦ (qExpansion 1 f).coeff n) = ⊥ := by
  refine ⟨?_, ModularForm.abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos le_rfl f⟩
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero]
  exact eq_bot_iff.mpr (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun _ _ ↦
    LSeriesSummable_zero)

end TauCeti.Examples.CuspAbscissa
