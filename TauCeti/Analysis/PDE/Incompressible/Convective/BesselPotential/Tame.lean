/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.BesselPotential
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv
import TauCeti.Analysis.Sobolev.BesselPotential.TameProduct

/-!
# The tame estimate for the convective term in `Hˢ`

Let `s > d / 2`, where `d` is the dimension of `E`. For real fields `w ∈ Hˢ` and `y ∈ H^{s+1}`
with real continuous representatives `W` and `V`, the convective term
`(w · ∇) y = ∑ᵢ wᵢ ∂ᵢ y` (`BesselPotentialSpace.convectiveCLM`) satisfies the tame estimate
`‖(w · ∇) y‖_{Hˢ} ≤ C (‖W‖_∞ ‖y‖_{H^{s+1}} + ‖w‖_{Hˢ} ‖∇V‖_∞)`
(`BesselPotentialSpace.exists_norm_convectiveCLM_le`). Each summand `wᵢ ∂ᵢ y` is a product of
two `Hˢ ∩ L^∞` functions, bounded by the tame product estimate
`BesselPotentialSpace.exists_norm_toBesselPotentialSpace_smul_le`: the sup norms enter linearly,
so only one factor carries the high Sobolev norm.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory Module WithLp TemperedDistribution
open scoped BesselPotentialSpace InnerProductSpace ENNReal Real

namespace BesselPotentialSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-- The `L^∞` function of a field `u ∈ Hˢ` with a bounded continuous representative `U`. -/
private theorem exists_lp_top_ae_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {r : ℝ} (hr : 0 ≤ r) {u : H^{r}(E, F)} {U : E → F} (hUc : Continuous U)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M)
    (hu : ⇑(inclusionLp (p := 2) hr u) =ᵐ[volume] U) :
    ∃ g : Lp F ∞ (volume : Measure E), ⇑(inclusionLp (p := 2) hr u) =ᵐ[volume] g ∧ ‖g‖ ≤ M := by
  have hm : MemLp U ∞ volume := memLp_top_of_bound hUc.aestronglyMeasurable M (.of_forall hUM)
  refine ⟨hm.toLp U, hu.trans hm.coeFn_toLp.symm, Lp.norm_le_of_ae_bound_top hM ?_⟩
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]
  exact hUM x

/-- The `L^∞` function of the component `wᵢ` of a real field `w ∈ Hˢ` bounded by `A`. -/
private theorem exists_lp_top_componentCLM (hs : (finrank ℝ E : ℝ) < 2 * s)
    (i : Fin (finrank ℝ E)) {w : H^{s}(E, E_ℂ)} {W : E → E} {A : ℝ}
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ E (W x)) (hWA : ∀ x, ‖W x‖ ≤ A) :
    ∃ f : Lp ℂ ∞ (volume : Measure E), ⇑(inclusionLp (p := 2)
      (nonneg_of_finrank_lt_two_mul hs) (componentCLM s i w)) =ᵐ[volume] f ∧ ‖f‖ ≤ A := by
  have h0 := nonneg_of_finrank_lt_two_mul hs
  set b := stdOrthonormalBasis ℝ E
  have hWc : Continuous W := (contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs (k := 0)
    (by push_cast; linarith) hw).continuous
  have hc : ⇑(inclusionLp h0 (componentCLM s i w)) =ᵐ[volume]
      fun x ↦ ((⟪b i, W x⟫_ℝ : ℝ) : ℂ) := by
    filter_upwards [coeFn_inclusionLp_componentCLM h0 i w,
      coeFn_inclusionLp_ae_eq_complexificationOfReal hs hw] with x h₁ h₂
    rw [h₁, h₂, complexificationOfRealₗᵢ_apply, complexification_inner_toLp_ofReal]
  exact exists_lp_top_ae_eq h0 (by fun_prop) ((norm_nonneg _).trans (hWA 0)) (fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [b.norm_eq_one, one_mul]; exact hWA x)) hc

/-- The `L^∞` function of the derivative `∂ᵢ y` of a real field `y ∈ H^{s+1}` with
`‖∇y‖ ≤ B`. -/
private theorem exists_lp_top_lineDerivCLM (hs : (finrank ℝ E : ℝ) < 2 * s)
    (i : Fin (finrank ℝ E)) {y : H^{s + 1}(E, E_ℂ)} {V : E → E} {B : ℝ}
    (hy : ∀ x, toZeroAtInfty (by linarith) y x = complexificationOfRealₗᵢ E (V x))
    (hVB : ∀ x, ‖fderiv ℝ V x‖ ≤ B) :
    ∃ g : Lp E_ℂ ∞ (volume : Measure E), ⇑(inclusionLp (p := 2)
      (nonneg_of_finrank_lt_two_mul hs)
        (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (stdOrthonormalBasis ℝ E i) y))
        =ᵐ[volume] g ∧ ‖g‖ ≤ B := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs
  set b := stdOrthonormalBasis ℝ E
  have hVc : ContDiff ℝ 1 V :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal (s := s + 1) (by linarith)
      (by push_cast; linarith) hy
  have hd : ⇑(inclusionLp h0 (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) y))
      =ᵐ[volume] fun x ↦ complexificationOfRealₗᵢ E (fderiv ℝ V x (b i)) := by
    refine Filter.EventuallyEq.trans ?_
      (coeFn_inclusionLp_lineDerivCLM_ae_eq_of_toZeroAtInfty_eq_complexificationOfReal
        (s := s + 1) (by linarith) (by linarith) hy (b i))
    exact (toDistr_eq_toDistr_iff_inclusionLp_ae_eq h0 _).1 (by
      rw [toDistr_lineDerivCLM, toDistr_lineDerivCLM, toDistr_inclusion])
  exact exists_lp_top_ae_eq (U := fun x ↦ complexificationOfRealₗᵢ E (fderiv ℝ V x (b i))) h0
    ((complexificationOfRealₗᵢ E).continuous.comp
      ((hVc.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      ((norm_nonneg _).trans (hVB 0)) (fun x ↦ by
      rw [LinearIsometry.norm_map]
      exact ((fderiv ℝ V x).le_opNorm _).trans (by rw [b.norm_eq_one, mul_one]; exact hVB x)) hd

/-- **One summand of the tame estimate for the convective term.** -/
private theorem exists_norm_smulCLM_componentCLM_lineDerivCLM_le
    (hs : (finrank ℝ E : ℝ) < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ (i : Fin (finrank ℝ E)) {w : H^{s}(E, E_ℂ)} {y : H^{s + 1}(E, E_ℂ)}
      {W V : E → E} {A B : ℝ},
      (∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ E (W x)) →
      (∀ x, toZeroAtInfty (by linarith) y x = complexificationOfRealₗᵢ E (V x)) →
      (∀ x, ‖W x‖ ≤ A) → (∀ x, ‖fderiv ℝ V x‖ ≤ B) →
      ‖smulCLM E_ℂ (by linarith) (componentCLM s i w)
        (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (stdOrthonormalBasis ℝ E i) y)‖ ≤
        C * (A * ‖y‖ + ‖w‖ * B) := by
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  have h0 := hpos.le
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨C, hC, h⟩ := exists_norm_toBesselPotentialSpace_smul_le (E := E) (H := E_ℂ) hpos
  set K := ∑ j, ‖componentCLM (E := E) s j‖
  refine ⟨C * (2 * π + K + 1), by positivity, fun i {w y W V A B} hw hy hWA hVB ↦ ?_⟩
  have hA : 0 ≤ A := (norm_nonneg _).trans (hWA 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hVB 0)
  -- The component `wᵢ = ⟪bᵢ, W⟫` is bounded by `A`, the derivative `∂ᵢ y` by `B`.
  obtain ⟨f, hf, hfA⟩ := exists_lp_top_componentCLM hs i hw hWA
  obtain ⟨g, hg, hgB⟩ := exists_lp_top_lineDerivCLM hs i hy hVB
  set hu := memSobolev_inclusionLp h0 (componentCLM s i w)
  set hv := memSobolev_inclusionLp h0
    (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) y)
  have hprod : smulCLM E_ℂ (by linarith) (componentCLM s i w)
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) y) =
        (hu.smul_of_ae_eq hpos hv hf hg).toBesselPotentialSpace := by
    refine ext ?_
    rw [MemSobolev.toBesselPotentialSpace_toDistr, ← toTemperedDistribution_inclusionLp h0,
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [coeFn_inclusionLp_smulCLM hs h0 (componentCLM s i w)
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) y),
      Lp.coeFn_lpSMul (r := 2) (inclusionLp h0 (componentCLM s i w)) g, hg] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply', h₃]
  rw [hprod]
  refine (h hu hv hf hg).trans ?_
  rw [toBesselPotentialSpace_memSobolev_inclusionLp, toBesselPotentialSpace_memSobolev_inclusionLp]
  have hD : ‖lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) y‖ ≤ 2 * π * ‖y‖ := by
    simpa [b.norm_eq_one] using norm_lineDerivCLM_apply_le (b i) y
  have hW : ‖componentCLM s i w‖ ≤ K * ‖w‖ :=
    ((componentCLM s i).le_opNorm w).trans (by
      gcongr
      exact Finset.single_le_sum (f := fun j ↦ ‖componentCLM (E := E) s j‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i))
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  have h₁ : ‖f‖ * ‖lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) y‖ ≤
      (2 * π + K + 1) * (A * ‖y‖) :=
    (mul_le_mul hfA hD (norm_nonneg _) hA).trans (by nlinarith [mul_nonneg hA (norm_nonneg y)])
  have h₂ : ‖componentCLM s i w‖ * ‖g‖ ≤ (2 * π + K + 1) * (‖w‖ * B) :=
    (mul_le_mul hW hgB (norm_nonneg _) (by positivity)).trans (by
      nlinarith [mul_nonneg (norm_nonneg w) hB, Real.pi_pos])
  rw [mul_assoc C]
  gcongr
  linarith

/-- **The tame estimate for the convective term.** Let `s > d / 2`. There is `C` such that for
real fields `w ∈ Hˢ` and `y ∈ H^{s+1}`, with real continuous representatives `W` and `V`,
`‖(w · ∇) y‖_{Hˢ} ≤ C (A ‖y‖_{H^{s+1}} + ‖w‖_{Hˢ} B)` whenever `‖W‖ ≤ A` and `‖∇V‖ ≤ B`. -/
theorem exists_norm_convectiveCLM_le (hs : (finrank ℝ E : ℝ) < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {w : H^{s}(E, E_ℂ)} {y : H^{s + 1}(E, E_ℂ)} {W V : E → E} {A B : ℝ},
      (∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ E (W x)) →
      (∀ x, toZeroAtInfty (by linarith) y x = complexificationOfRealₗᵢ E (V x)) →
      (∀ x, ‖W x‖ ≤ A) → (∀ x, ‖fderiv ℝ V x‖ ≤ B) →
      ‖convectiveCLM (by linarith) w y‖ ≤ C * (A * ‖y‖ + ‖w‖ * B) := by
  obtain ⟨C, hC, h⟩ := exists_norm_smulCLM_componentCLM_lineDerivCLM_le hs
  refine ⟨finrank ℝ E * C, by positivity, fun {w y W V A B} hw hy hWA hVB ↦ ?_⟩
  rw [convectiveCLM_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ h i hw hy hWA hVB).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end BesselPotentialSpace
