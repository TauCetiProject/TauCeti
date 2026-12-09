/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Truncated.Solution
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation.BandLimited
import TauCeti.Analysis.Calculus.Deriv.Norm.Sq
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.Incompressible.EnergyEstimate
import TauCeti.Analysis.PDE.Incompressible.EulerHsSolution
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv
import TauCeti.Analysis.Sobolev.BesselPotential.TameProduct
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Stability of the Fourier-truncated Navier–Stokes equations

Let `s > d / 2 + 1`. This file compares two solutions `x`, `y` of the Fourier-truncated
Navier–Stokes equations `u' = -P_N ℙ ((u · ∇) P_N u) + ν Δ_N u`
(`TauCeti.IsTruncatedNavierStokesSolution`), with constants that depend only on `s` and `E`: not on
the truncation levels or the viscosities.

* In `L²` the two solutions may have different levels `n ≤ n'` and viscosities `ν`, `ν'`:
  `‖x(t) - y(t)‖_{L²} ≤ (‖x(0) - y(0)‖_{L²} + c t) e^{C R t}`, where `R` bounds `‖y‖_{Hˢ}` and `c`
  bounds the remainder `‖(P_{n'} - P_n) ℙ ((x · ∇) P_n x)‖ + |ν - ν'| ‖Δ_n x‖` in `L²`
  (`TauCeti.exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution`). The convective term
  is antisymmetric on solenoidal fields, so only `‖∇y‖_∞ ≲ ‖y‖_{Hˢ}` enters.
* In `Hˢ`, at the same level, the difference of the convective terms splits into a commutator
  term, bounded by the commutator estimate
  (`BesselPotentialSpace.exists_abs_re_inner_convectiveCLM_truncationCLM_le`), and a term that loses
  one derivative on `x - y`, bounded by the tame estimate
  (`BesselPotentialSpace.exists_norm_convectiveCLM_le`). This gives
  `‖x(t) - y(t)‖_{Hˢ} ≤ (‖x(0) - y(0)‖_{Hˢ} + C c t) e^{C R t}`, where `c` bounds
  `‖x - y‖_{H^{s-1}} ‖P_N y‖_{H^{s+1}}`
  (`TauCeti.exists_norm_sub_le_of_isTruncatedNavierStokesSolution`).

These are the two estimates of the Bona–Smith argument in
`TauCeti.Analysis.PDE.Incompressible.Truncated.Convergence`.

## Main declarations

* `BesselPotentialSpace.exists_abs_re_inner_convectiveCLM_truncationCLM_le`: the commutator
  estimate `|Re ⟪(u · ∇) P_N w, w⟫_{Hˢ}| ≤ C ‖u‖ ‖w‖²` for band-limited real solenoidal fields.
* `BesselPotentialSpace.exists_norm_convectiveCLM_le`: the tame estimate for `(w · ∇) y`.
* `TauCeti.exists_re_inner_inclusion_sub_truncatedNavierStokesField_le`,
  `TauCeti.exists_re_inner_sub_truncatedNavierStokesField_le`: the energy inequalities for a
  difference in `L²` and in `Hˢ`.
* `TauCeti.exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution`,
  `TauCeti.exists_norm_sub_le_of_isTruncatedNavierStokesSolution`: their integrated forms.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. **9** (1972),
  296–305.
* T. Kato, *Quasi-linear equations of evolution, with applications to partial differential
  equations*, Lecture Notes in Math. **448**, Springer, 1975, 25–70.
* J. L. Bona and R. Smith, *The initial-value problem for the Korteweg–de Vries equation*, Philos.
  Trans. Roy. Soc. London Ser. A **278** (1975), 555–601 (the regularized data `P_m b`).
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 3.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations*, Graduate Studies in Math. **225**, AMS, 2022, Chapter 4.
-/

public section

noncomputable section

open MeasureTheory Module Set Filter Topology WithLp TemperedDistribution
open scoped BesselPotentialSpace Gradient InnerProductSpace NNReal ENNReal Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

namespace BesselPotentialSpace

open TauCeti

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### Band-limited real solenoidal fields -/

/-- On real solenoidal fields the projection `S_N` is the truncation `P_N`. -/
theorem truncatedSolenoidalRealProjectionCLM_eq_truncationCLM {N : ℝ} {u : H^{s}(E, E_ℂ)}
    (hP : lerayProjectionCLM s u = u) (hc : complexConjCLM E s u = u) :
    truncatedSolenoidalRealProjectionCLM N s u = truncationCLM N s s u := by
  rw [truncatedSolenoidalRealProjectionCLM_apply, complexRealPartCLM_eq_self_iff.2 hc, hP]

/-- A band-limited real solenoidal field at level `M` is one at every level `N ≥ M`. -/
theorem truncatedSolenoidalRealProjectionCLM_eq_of_le {M N : ℝ} (h : M ≤ N)
    {u : H^{s}(E, E_ℂ)} (hu : truncatedSolenoidalRealProjectionCLM M s u = u) :
    truncatedSolenoidalRealProjectionCLM N s u = u := by
  obtain ⟨hM, hP, hc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  exact truncatedSolenoidalRealProjectionCLM_eq_self_iff.2 ⟨truncationCLM_eq_of_le h hM, hP, hc⟩

/-- A real field `u ∈ Hˢ` with real continuous representative `U`, read in `L^∞`. -/
private theorem toDistr_eq_compLp_of_toZeroAtInfty_eq (hs : (finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E, E_ℂ)} {U : E → E}
    (hU : ∀ x, toZeroAtInfty hs u x = complexificationOfRealₗᵢ E (U x)) (hUi : MemLp U ∞ volume) :
    u.toDistr = ((complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp (hUi.toLp U) :
      Lp E_ℂ ∞ (volume : Measure E)) := by
  have hU2 := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs hU
  rw [← toTemperedDistribution_inclusionLp (nonneg_of_finrank_lt_two_mul hs),
    inclusionLp_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal hs hU,
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  filter_upwards [(complexificationOfRealₗᵢ E).toContinuousLinearMap.coeFn_compLp (hU2.toLp U),
    (complexificationOfRealₗᵢ E).toContinuousLinearMap.coeFn_compLp (hUi.toLp U),
    hU2.coeFn_toLp, hUi.coeFn_toLp] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

/-- A real field `u ∈ Hˢ` with real continuous representative `U`, read in `L²`. -/
private theorem toDistr_eq_toLp_of_toZeroAtInfty_eq (hs : (finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E, E_ℂ)} {U : E → E}
    (hU : ∀ x, toZeroAtInfty hs u x = complexificationOfRealₗᵢ E (U x))
    (hv : MemLp (fun x ↦ complexificationOfRealₗᵢ E (U x)) 2 volume) :
    u.toDistr = (hv.toLp _ : Lp E_ℂ 2 (volume : Measure E)) := by
  have hU2 := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs hU
  rw [← toTemperedDistribution_inclusionLp (nonneg_of_finrank_lt_two_mul hs),
    inclusionLp_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal hs hU,
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  filter_upwards [(complexificationOfRealₗᵢ E).toContinuousLinearMap.coeFn_compLp (hU2.toLp U),
    hU2.coeFn_toLp, hv.coeFn_toLp] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

/-! ### The convective term of two fields -/

/-- The complexification of a `C¹` field has the complexified derivative as weak derivative. -/
private theorem hasWeakFDerivOn_complexificationOfReal {V : E → E} (hVc : ContDiff ℝ 1 V) :
    HasWeakFDerivOn volume ⊤ (fun x ↦ (complexificationOfRealₗᵢ E).toContinuousLinearMap (V x))
      (fun x ↦ (complexificationOfRealₗᵢ E).toContinuousLinearMap ∘L fderiv ℝ V x) := by
  set κ := (complexificationOfRealₗᵢ E).toContinuousLinearMap
  have hd : (fun x ↦ κ ∘L fderiv ℝ V x) = fderiv ℝ (κ ∘ V) := funext fun x ↦
    ((κ.hasFDerivAt.comp x (hVc.differentiable one_ne_zero x).hasFDerivAt).fderiv).symm
  rw [hd]
  exact (κ.contDiff.comp hVc).contDiffOn.hasWeakFDerivOn_fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Complexifying a real linear map does not increase its norm. -/
private theorem norm_complexificationOfReal_comp_le (L : E →L[ℝ] E) :
    ‖(complexificationOfRealₗᵢ E).toContinuousLinearMap ∘L L‖ ≤ ‖L‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa using mul_le_mul (complexificationOfRealₗᵢ E).norm_toContinuousLinearMap_le le_rfl
      (norm_nonneg _) zero_le_one)

/-- The complexified derivative `∇V · U` of bounded fields is essentially bounded. -/
private theorem memLp_top_fderiv_apply {U V : E → E} (hUc : Continuous U) (hVc : ContDiff ℝ 1 V)
    {A B : ℝ} (hA : ∀ x, ‖U x‖ ≤ A) (hB : ∀ x, ‖fderiv ℝ V x‖ ≤ B) (hB0 : 0 ≤ B) :
    MemLp (fun x ↦ (complexificationOfRealₗᵢ E).toContinuousLinearMap (fderiv ℝ V x (U x))) ∞
      volume := by
  refine memLp_top_of_bound (((complexificationOfRealₗᵢ E).toContinuousLinearMap.continuous.comp
    ((hVc.continuous_fderiv one_ne_zero).clm_apply hUc)).aestronglyMeasurable) (B * A)
    (.of_forall fun x ↦ ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (complexificationOfRealₗᵢ E).norm_toContinuousLinearMap_le).trans ?_
  exact ((fderiv ℝ V x).le_opNorm _).trans (mul_le_mul (hB x) (hA x) (norm_nonneg _) hB0)

/-- **The commutator estimate for two band-limited real solenoidal fields.** Let `s > d / 2 + 1`.
There is `C` such that `|Re ⟪(u · ∇) P_N w, w⟫_{Hˢ}| ≤ C ‖u‖ ‖w‖²` for every `N` and all
band-limited real solenoidal `u, w ∈ Hˢ`. -/
theorem exists_abs_re_inner_convectiveCLM_truncationCLM_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {N : ℝ} {u w : H^{s}(E, E_ℂ)}, truncatedSolenoidalRealProjectionCLM N s u = u →
      truncatedSolenoidalRealProjectionCLM N s w = w →
      |(⟪convectiveCLM (by linarith) u (truncationCLM N (s + 1) s w), w⟫_ℂ).re| ≤
        C * ‖u‖ * ‖w‖ ^ 2 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  obtain ⟨C, hC, h⟩ := TauCeti.exists_toDistr_eq_and_abs_re_inner_le (E := E) (H := E_ℂ) hpos
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := E) hs
  refine ⟨2 * C * C₂, by positivity, fun {N u w} hu hw ↦ ?_⟩
  obtain ⟨-, hPu, hcu⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  obtain ⟨hNw, -, hcw⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hw
  have hU := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hcu
  have hV := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hcw
  set U : E → E := fun x ↦ complexificationReCLM E (toZeroAtInfty hs0 u x)
  set V : E → E := fun x ↦ complexificationReCLM E (toZeroAtInfty hs0 w x)
  let κ : E →L[ℝ] E_ℂ := (complexificationOfRealₗᵢ E).toContinuousLinearMap
  have hUc : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (by push_cast; linarith) hU
  have hVc : ContDiff ℝ 1 V :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (by push_cast; linarith) hV
  have hUi : MemLp U ∞ volume := memLp_top_of_bound hUc.continuous.aestronglyMeasurable
    ‖toZeroAtInfty hs0 u‖ (.of_forall (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hU))
  have hv : MemLp (fun x ↦ κ (V x)) 2 volume :=
    κ.comp_memLp' (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hV)
  have hL : ∀ᵐ x, ‖κ ∘L fderiv ℝ V x‖ ≤ (C₂ * ‖w‖).toNNReal := .of_forall fun x ↦
    (norm_complexificationOfReal_comp_le _).trans ((h₂ hV x).trans (Real.le_coe_toNNReal _))
  have hK : LipschitzWith (C₂ * ‖u‖).toNNReal U :=
    lipschitzWith_of_nnNorm_fderiv_le (hUc.differentiable one_ne_zero) fun x ↦
      (h₂ hU x).trans (Real.le_coe_toNNReal _)
  have hsol : IsSolenoidalOn volume ⊤ U := hUc.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦
    trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs hU hPu x
  set f : E → E_ℂ := fun x ↦ κ (fderiv ℝ V x (U x))
  have hf : MemLp f ∞ volume := memLp_top_fderiv_apply hUc.continuous hVc
    (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hU) (h₂ hV) (by positivity)
  have hwu : (truncationCLM N (s + 1) s w).toDistr = w.toDistr := toDistr_truncationCLM_eq_of_eq hNw
  obtain ⟨w', hw'N, hb⟩ := h hUi hv hK hsol (hasWeakFDerivOn_complexificationOfReal hVc) hL
    hf.coeFn_toLp (toDistr_eq_compLp_of_toZeroAtInfty_eq hs0 hU hUi)
    (toDistr_eq_toLp_of_toZeroAtInfty_eq hs0 hV hv)
    (hwu ▸ (truncationCLM N (s + 1) s w).memSobolev_toDistr)
  have hPw (x : E) : toZeroAtInfty (s := s + 1) (by linarith) (truncationCLM N (s + 1) s w) x =
      complexificationOfRealₗᵢ E (V x) := by
    rw [toZeroAtInfty_truncationCLM_of_eq hNw hs0, hV]
  have hB : convectiveCLM (by linarith) u (truncationCLM N (s + 1) s w) = w' := by
    refine ext ?_
    rw [hw'N, ← toTemperedDistribution_inclusionLp (nonneg_of_finrank_lt_two_mul hs0),
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [coeFn_inclusionLp_convectiveCLM_ae_eq hs0 hU hPw, hf.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  rw [hB]
  refine hb.trans ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  nlinarith [norm_nonneg u, norm_nonneg w, mul_nonneg hC hC₂]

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
private theorem exists_lp_top_componentCLM (hs : (finrank ℝ E : ℝ) + 2 < 2 * s)
    (i : Fin (finrank ℝ E)) {w : H^{s}(E, E_ℂ)} {W : E → E} {A : ℝ}
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ E (W x)) (hA : 0 ≤ A)
    (hWA : ∀ x, ‖W x‖ ≤ A) :
    ∃ f : Lp ℂ ∞ (volume : Measure E), ⇑(inclusionLp (p := 2)
      (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (componentCLM s i w)) =ᵐ[volume] f ∧
        ‖f‖ ≤ A := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 := nonneg_of_finrank_lt_two_mul hs0
  set b := stdOrthonormalBasis ℝ E
  have hWc : Continuous W := (contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (k := 1)
    (by push_cast; linarith) hw).continuous
  have hc : ⇑(inclusionLp h0 (componentCLM s i w)) =ᵐ[volume]
      fun x ↦ ((⟪b i, W x⟫_ℝ : ℝ) : ℂ) := by
    filter_upwards [coeFn_inclusionLp_componentCLM h0 i w,
      coeFn_inclusionLp_ae_eq_complexificationOfReal hs0 hw] with x h₁ h₂
    rw [h₁, h₂, complexificationOfRealₗᵢ_apply, complexification_inner_toLp_ofReal]
  exact exists_lp_top_ae_eq h0 (by fun_prop) hA (fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [b.norm_eq_one, one_mul]; exact hWA x)) hc

/-- The `L^∞` function of the derivative `∂ᵢ y` of a real field `y ∈ H^{s+1}` with
`‖∇y‖ ≤ B`. -/
private theorem exists_lp_top_lineDerivCLM (hs : (finrank ℝ E : ℝ) + 2 < 2 * s)
    (i : Fin (finrank ℝ E)) {y : H^{s + 1}(E, E_ℂ)} {V : E → E} {B : ℝ}
    (hy : ∀ x, toZeroAtInfty (by linarith) y x = complexificationOfRealₗᵢ E (V x)) (hB : 0 ≤ B)
    (hVB : ∀ x, ‖fderiv ℝ V x‖ ≤ B) :
    ∃ g : Lp E_ℂ ∞ (volume : Measure E), ⇑(inclusionLp (p := 2)
      (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
        (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (stdOrthonormalBasis ℝ E i) y))
        =ᵐ[volume] g ∧ ‖g‖ ≤ B := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul (E := E) (by linarith)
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
      ((hVc.continuous_fderiv one_ne_zero).clm_apply continuous_const)) hB (fun x ↦ by
      rw [LinearIsometry.norm_map]
      exact ((fderiv ℝ V x).le_opNorm _).trans (by rw [b.norm_eq_one, mul_one]; exact hVB x)) hd

/-- **One summand of the tame estimate for the convective term.** -/
private theorem exists_norm_smulCLM_componentCLM_lineDerivCLM_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ (i : Fin (finrank ℝ E)) {w : H^{s}(E, E_ℂ)} {y : H^{s + 1}(E, E_ℂ)}
      {W V : E → E} {A B : ℝ},
      (∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ E (W x)) →
      (∀ x, toZeroAtInfty (by linarith) y x = complexificationOfRealₗᵢ E (V x)) →
      0 ≤ A → (∀ x, ‖W x‖ ≤ A) → 0 ≤ B → (∀ x, ‖fderiv ℝ V x‖ ≤ B) →
      ‖smulCLM E_ℂ (by linarith) (componentCLM s i w)
        (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (stdOrthonormalBasis ℝ E i) y)‖ ≤
        C * (A * ‖y‖ + ‖w‖ * B) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  have h0 := hpos.le
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨C, hC, h⟩ := exists_norm_toBesselPotentialSpace_smul_le (E := E) (H := E_ℂ) hpos
  set K := ∑ j, ‖componentCLM (E := E) s j‖
  refine ⟨C * (2 * π + K + 1), by positivity, fun i {w y W V A B} hw hy hA hWA hB hVB ↦ ?_⟩
  -- The component `wᵢ = ⟪bᵢ, W⟫` is bounded by `A`, the derivative `∂ᵢ y` by `B`.
  obtain ⟨f, hf, hfA⟩ := exists_lp_top_componentCLM hs i hw hA hWA
  obtain ⟨g, hg, hgB⟩ := exists_lp_top_lineDerivCLM hs i hy hB hVB
  set hu := memSobolev_inclusionLp h0 (componentCLM s i w)
  set hv := memSobolev_inclusionLp h0
    (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) y)
  have hprod : smulCLM E_ℂ (by linarith) (componentCLM s i w)
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) y) =
        (hu.smul_of_ae_eq hpos hv hf hg).toBesselPotentialSpace := by
    refine ext ?_
    rw [MemSobolev.toBesselPotentialSpace_toDistr, ← toTemperedDistribution_inclusionLp h0,
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [coeFn_inclusionLp_smulCLM hs0 h0 (componentCLM s i w)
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

/-- **The tame estimate for the convective term.** Let `s > d / 2 + 1`. There is `C` such that for
real fields `w ∈ Hˢ` and `y ∈ H^{s+1}`, with real continuous representatives `W` and `V`,
`‖(w · ∇) y‖_{Hˢ} ≤ C (A ‖y‖_{H^{s+1}} + ‖w‖_{Hˢ} B)` whenever `‖W‖ ≤ A` and `‖∇V‖ ≤ B`. -/
theorem exists_norm_convectiveCLM_le (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {w : H^{s}(E, E_ℂ)} {y : H^{s + 1}(E, E_ℂ)} {W V : E → E} {A B : ℝ},
      (∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ E (W x)) →
      (∀ x, toZeroAtInfty (by linarith) y x = complexificationOfRealₗᵢ E (V x)) →
      0 ≤ A → (∀ x, ‖W x‖ ≤ A) → 0 ≤ B → (∀ x, ‖fderiv ℝ V x‖ ≤ B) →
      ‖convectiveCLM (by linarith) w y‖ ≤ C * (A * ‖y‖ + ‖w‖ * B) := by
  obtain ⟨C, hC, h⟩ := exists_norm_smulCLM_componentCLM_lineDerivCLM_le hs
  refine ⟨finrank ℝ E * C, by positivity, fun {w y W V A B} hw hy hA hWA hB hVB ↦ ?_⟩
  rw [convectiveCLM_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ h i hw hy hA hWA hB hVB).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The continuous representative of the convective term `(u · ∇) v` of two real fields. -/
theorem toZeroAtInfty_convectiveCLM (hs : (finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E, E_ℂ)} {v : H^{s + 1}(E, E_ℂ)} {U V : E → E}
    (hu : ∀ x, toZeroAtInfty hs u x = complexificationOfRealₗᵢ E (U x))
    (hv : ∀ x, toZeroAtInfty (by linarith) v x = complexificationOfRealₗᵢ E (V x)) (x : E) :
    toZeroAtInfty hs (convectiveCLM hs u v) x =
      complexificationOfRealₗᵢ E (fderiv ℝ V x (U x)) := by
  have hUc : Continuous U := (contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs (k := 0)
    (by push_cast; linarith) hu).continuous
  have hVc : ContDiff ℝ 1 V := contDiff_of_toZeroAtInfty_eq_complexificationOfReal (s := s + 1)
    (by linarith) (by push_cast; linarith) hv
  refine congrFun ((Continuous.ae_eq_iff_eq (μ := volume) (toZeroAtInfty hs _).continuous
    ((complexificationOfRealₗᵢ E).continuous.comp
      ((hVc.continuous_fderiv one_ne_zero).clm_apply hUc))).1 ?_) x
  exact (coeFn_inclusionLp_ae_eq_toZeroAtInfty (nonneg_of_finrank_lt_two_mul hs) _).symm.trans
    (coeFn_inclusionLp_convectiveCLM_ae_eq hs hu hv)

end BesselPotentialSpace

namespace TauCeti

open BesselPotentialSpace

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### The `L²` estimate for a difference -/

/-- The continuous representative of `-(w · ∇) P_N w` for a band-limited real solenoidal `w`, in
the form of the nonlinear term of `TauCeti.IsNavierStokesHsSolution` with zero pressure. -/
private theorem toZeroAtInfty_neg_inclusion_convectiveCLM (hs : (finrank ℝ E : ℝ) + 2 < 2 * s)
    {N : ℝ} {w : H^{s}(E, E_ℂ)} {W : E → E} (hw : truncatedSolenoidalRealProjectionCLM N s w = w)
    (hW : ∀ z, toZeroAtInfty (by linarith) w z = complexificationOfRealₗᵢ E (W z)) (z : E) :
    toZeroAtInfty (s := s - 1) (by linarith)
      (-inclusion (by linarith : s - 1 ≤ s)
        (convectiveCLM (by linarith) w (truncationCLM N (s + 1) s w))) z =
      complexificationOfRealₗᵢ E (-(fderiv ℝ W z (W z) + ∇ (fun _ ↦ (0 : ℝ)) z)) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s + 1) := by linarith
  have hL (z : E) : toZeroAtInfty hs₁ (truncationCLM N (s + 1) s w) z =
      complexificationOfRealₗᵢ E (W z) := by
    rw [toZeroAtInfty_truncationCLM_of_truncatedSolenoidalRealProjectionCLM_eq hs0 hs₁ hw,
      ← hW, ← toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0
        (truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hw).2.2]
  rw [map_neg, toZeroAtInfty_inclusion (hs := hs0), neg_apply,
    toZeroAtInfty_convectiveCLM hs0 hW hL, gradient_fun_const, add_zero, map_neg]

/-- The transport and stretching terms of the `L²` energy inequality for a difference of two
band-limited real solenoidal fields: `Re ⟪x - y, -((x · ∇) x - (y · ∇) y)⟫_{L²} ≤ C ‖y‖ ‖x - y‖²`,
the transport term `⟪x - y, (x · ∇)(x - y)⟫` integrating to zero. -/
private theorem exists_re_inner_inclusionLp_neg_convectiveCLM_sub_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {n n' : ℝ} {x y : H^{s}(E, E_ℂ)},
      truncatedSolenoidalRealProjectionCLM n s x = x →
      truncatedSolenoidalRealProjectionCLM n' s y = y →
      (⟪inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x - y),
        inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
          (-(convectiveCLM (by linarith) x (truncationCLM n (s + 1) s x) -
            convectiveCLM (by linarith) y (truncationCLM n' (s + 1) s y)))⟫_ℂ).re ≤
        C * ‖y‖ * ‖inclusionLp (p := 2)
          (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x - y)‖ ^ 2 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs' : (finrank ℝ E : ℝ) / 2 + 1 < s := by linarith
  obtain ⟨C, hC, h⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := E) hs
  refine ⟨C, hC, fun {n n' x y} hx hy ↦ ?_⟩
  obtain ⟨-, hPx, hcx⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hx
  obtain ⟨-, hPy, hcy⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hy
  have hX := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hcx
  have hY := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hcy
  have hN := inner_inclusionLp_sub_eq_neg_integral_inner hs' hX hY
    (toZeroAtInfty_neg_inclusion_convectiveCLM hs hx hX)
    (toZeroAtInfty_neg_inclusion_convectiveCLM hs hy hY)
    (trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs hX hPx)
    (trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs hY hPy)
    (differentiable_const _) (differentiable_const _)
  rw [neg_sub_neg, ← map_sub, inclusionLp_inclusion] at hN
  rw [neg_sub]
  set X : E → E := fun z ↦ complexificationReCLM E (toZeroAtInfty hs0 x z)
  set Y : E → E := fun z ↦ complexificationReCLM E (toZeroAtInfty hs0 y z)
  set g := inclusionLp (p := 2) (nonneg_of_finrank_lt_two_mul (E := E) hs0) (x - y)
  have hrxy (z : E) : toZeroAtInfty hs0 (x - y) z = complexificationOfRealₗᵢ E ((X - Y) z) :=
    toZeroAtInfty_sub_eq_complexificationOfReal hs0 hX hY z
  have hg2 : ‖g‖ ^ 2 = ∫ z, ‖X z - Y z‖ ^ 2 := by
    have h₁ : ⟪g, g⟫_ℂ = _ := inner_inclusionLp_eq_integral_inner hs0
      (coeFn_inclusionLp_ae_eq_complexificationOfReal hs0 hrxy) hrxy
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h₁]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Pi.sub_apply, real_inner_self_eq_norm_sq]
  have hW2 : MemLp (fun z ↦ X z - Y z) 2 volume :=
    (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hX).sub
      (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hY)
  have hA := abs_integral_inner_apply_le hW2
    (memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal hs hY)
  have hL : lpNorm (fderiv ℝ Y) ∞ volume ≤ C * ‖y‖ := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top]
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        (eLpNormEssSup_le_of_ae_bound (.of_forall (h hY)))
    · exact (memLp_top_fderiv_of_toZeroAtInfty_eq_complexificationOfReal hs hY).aestronglyMeasurable
  rw [hN, Complex.ofReal_re, hg2]
  have hI : 0 ≤ ∫ z, ‖X z - Y z‖ ^ 2 := integral_nonneg fun z ↦ by positivity
  nlinarith [neg_le_abs (∫ z, ⟪X z - Y z, fderiv ℝ Y z (X z - Y z)⟫_ℝ),
    mul_le_mul_of_nonneg_right hL hI]

/-- For a band-limited solenoidal `e` at level `N`, the projection `P_N ℙ` drops out of the `L²`
pairing with `e`. -/
private theorem inner_inclusion_truncationCLM_lerayProjectionCLM {N : ℝ} (h0 : 0 ≤ s)
    {e : H^{s}(E, E_ℂ)} (hN : truncationCLM N s s e = e) (hP : lerayProjectionCLM s e = e)
    (V : H^{s}(E, E_ℂ)) :
    ⟪inclusion h0 e, inclusion h0 (truncationCLM N s s (lerayProjectionCLM s V))⟫_ℂ =
      ⟪inclusion h0 e, inclusion h0 V⟫_ℂ := by
  have hNG : truncationCLM N 0 0 (inclusion h0 e) = inclusion h0 e := by
    rw [truncationCLM_inclusion, ← inclusion_truncationCLM h0, hN]
  have hPG : lerayProjectionCLM 0 (inclusion h0 e) = inclusion h0 e := by
    rw [lerayProjectionCLM_inclusion, hP]
  rw [inclusion_truncationCLM, ← truncationCLM_inclusion h0, ← inner_truncationCLM_left, hNG,
    ← lerayProjectionCLM_inclusion, ← inner_lerayProjectionCLM_left, hPG]

/-- `Re ⟪u, v⟫ ≤ ‖v‖ ‖u‖`. -/
private theorem re_inner_le_norm_mul_norm' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (u v : F) : (⟪u, v⟫_ℂ).re ≤ ‖v‖ * ‖u‖ :=
  (Complex.re_le_norm _).trans ((norm_inner_le_norm u v).trans_eq (mul_comm _ _))

/-- `Re ⟪G, c V⟫ ≤ |c| ‖V‖ ‖G‖` for real `c`. -/
private theorem re_inner_ofReal_smul_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (c : ℝ) (G V : F) : (⟪G, (c : ℂ) • V⟫_ℂ).re ≤ |c| * ‖V‖ * ‖G‖ := by
  rw [inner_smul_right, Complex.re_ofReal_mul]
  calc _ ≤ |c * (⟪G, V⟫_ℂ).re| := le_abs_self _
    _ = |c| * |(⟪G, V⟫_ℂ).re| := abs_mul _ _
    _ ≤ |c| * (‖V‖ * ‖G‖) := by
        gcongr
        exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _))
    _ = _ := by ring

/-- The viscous term `ν Δ_N e` is dissipative in `L²`: `Re ⟪e, ν Δ_N e⟫ ≤ 0` for `ν ≥ 0`. -/
private theorem re_inner_inclusion_smul_laplacianTruncationCLM_nonpos (h0 : 0 ≤ s) {ν : ℝ}
    (hν : 0 ≤ ν) (N : ℝ) (e : H^{s}(E, E_ℂ)) :
    (⟪inclusion h0 e, inclusion h0 ((ν : ℂ) • laplacianTruncationCLM N s e)⟫_ℂ).re ≤ 0 := by
  rw [map_smul, inner_smul_right, Complex.re_ofReal_mul, inclusion_laplacianTruncationCLM,
    ← inner_conj_symm, Complex.conj_re]
  exact mul_nonpos_of_nonneg_of_nonpos hν (re_inner_laplacianTruncationCLM_self_nonpos _ _)

/-- **The `L²` energy inequality for a difference of truncated fields.** Let `s > d / 2 + 1`. There
is `C` such that for `n ≤ n'`, `ν' ≥ 0`, a band-limited real solenoidal field `x` at level `n` and
`y` at level `n'`, with `G = x - y` read in `L²` and `F` the truncated fields,

`Re ⟪G, F_n^ν(x) - F_{n'}^{ν'}(y)⟫ ≤ C ‖y‖_{Hˢ} ‖G‖² + (‖(P_{n'} - P_n) W‖ + |ν - ν'| ‖Δ_n x‖) ‖G‖`

in `L²`, where `W = ℙ ((x · ∇) P_n x)`. -/
theorem exists_re_inner_inclusion_sub_truncatedNavierStokesField_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν ν' n n' : ℝ} {x y : H^{s}(E, E_ℂ)}, 0 ≤ ν' → n ≤ n' →
      truncatedSolenoidalRealProjectionCLM n s x = x →
      truncatedSolenoidalRealProjectionCLM n' s y = y →
      (⟪inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x - y),
        inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
          (truncatedNavierStokesField (by linarith) ν n x -
            truncatedNavierStokesField (by linarith) ν' n' y)⟫_ℂ).re ≤
        C * ‖y‖ * ‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x - y)‖ ^ 2 +
          (‖truncationCLM n' 0 s (lerayProjectionCLM s (convectiveCLM (by linarith) x
              (truncationCLM n (s + 1) s x))) - truncationCLM n 0 s (lerayProjectionCLM s
                (convectiveCLM (by linarith) x (truncationCLM n (s + 1) s x)))‖ +
            |ν - ν'| * ‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
              (laplacianTruncationCLM n s x)‖) *
          ‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x - y)‖ := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  obtain ⟨C, hC, h⟩ := exists_re_inner_inclusionLp_neg_convectiveCLM_sub_le hs
  refine ⟨C, hC, fun {ν ν' n n' x y} hν' hn hx hy ↦ ?_⟩
  have he : truncatedSolenoidalRealProjectionCLM n' s (x - y) = x - y := by
    rw [map_sub, truncatedSolenoidalRealProjectionCLM_eq_of_le hn hx, hy]
  obtain ⟨hNe, hPe, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 he
  obtain ⟨hNx, -, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hx
  set G := inclusion h0 (x - y) with hGd
  set Zx := convectiveCLM hs0 x (truncationCLM n (s + 1) s x)
  set Zy := convectiveCLM hs0 y (truncationCLM n' (s + 1) s y)
  have hF : truncatedNavierStokesField hs0 ν n x - truncatedNavierStokesField hs0 ν' n' y =
      -truncationCLM n' s s (lerayProjectionCLM s (Zx - Zy)) +
        (truncationCLM n' s s (lerayProjectionCLM s Zx) -
          truncationCLM n s s (lerayProjectionCLM s Zx)) +
        (ν' : ℂ) • laplacianTruncationCLM n' s (x - y) +
        ((ν - ν' : ℝ) : ℂ) • laplacianTruncationCLM n s x := by
    rw [truncatedNavierStokesField_def, truncatedNavierStokesField_def]
    simp only [map_sub, laplacianTruncationCLM_eq_of_truncationCLM_eq hn hNx]
    push_cast
    module
  -- The convective terms.
  have h₁ : (⟪G, inclusion h0 (-truncationCLM n' s s (lerayProjectionCLM s (Zx - Zy)))⟫_ℂ).re ≤
      C * ‖y‖ * ‖G‖ ^ 2 := by
    rw [hGd, map_neg, inner_neg_right, inner_inclusion_truncationCLM_lerayProjectionCLM h0 hNe hPe,
      ← inner_neg_right, ← map_neg, ← inner_toLp_toLp, toLp_inclusion, toLp_inclusion]
    have hG : ‖G‖ = ‖inclusionLp (p := 2) h0 (x - y)‖ := by
      rw [hGd, ← toLp_inclusion, norm_toLp_eq]
    rw [hG]
    exact h hx hy
  -- The remainder.
  have h₂ : (⟪G, inclusion h0 (truncationCLM n' s s (lerayProjectionCLM s Zx) -
      truncationCLM n s s (lerayProjectionCLM s Zx))⟫_ℂ).re ≤
      ‖truncationCLM n' 0 s (lerayProjectionCLM s Zx) -
        truncationCLM n 0 s (lerayProjectionCLM s Zx)‖ * ‖G‖ := by
    rw [map_sub, inclusion_truncationCLM, inclusion_truncationCLM]
    exact re_inner_le_norm_mul_norm' _ _
  -- The viscous terms.
  have h₃ : (⟪G, inclusion h0 ((ν' : ℂ) • laplacianTruncationCLM n' s (x - y))⟫_ℂ).re ≤ 0 :=
    re_inner_inclusion_smul_laplacianTruncationCLM_nonpos h0 hν' n' (x - y)
  have h₄ : (⟪G, inclusion h0 (((ν - ν' : ℝ) : ℂ) • laplacianTruncationCLM n s x)⟫_ℂ).re ≤
      |ν - ν'| * ‖inclusion h0 (laplacianTruncationCLM n s x)‖ * ‖G‖ := by
    rw [map_smul]
    exact re_inner_ofReal_smul_le _ _ _
  rw [hF, map_add, map_add, map_add, inner_add_right, inner_add_right, inner_add_right,
    Complex.add_re, Complex.add_re, Complex.add_re]
  calc _ ≤ C * ‖y‖ * ‖G‖ ^ 2 + ‖truncationCLM n' 0 s (lerayProjectionCLM s Zx) -
        truncationCLM n 0 s (lerayProjectionCLM s Zx)‖ * ‖G‖ + 0 +
          |ν - ν'| * ‖inclusion h0 (laplacianTruncationCLM n s x)‖ * ‖G‖ := by linarith
    _ = _ := by ring

/-! ### The `Hˢ` estimate for a difference -/

/-- **The `Hˢ` energy inequality for a difference of truncated fields.** Let `s > d / 2 + 1`. There
is `C` such that for `ν ≥ 0` and band-limited real solenoidal fields `x, y` at level `N`,

`Re ⟪x - y, F(x) - F(y)⟫ ≤ C (‖x‖ + ‖y‖) ‖x - y‖² + C ‖x - y‖_{s-1} ‖P_N y‖_{s+1} ‖x - y‖`

in `Hˢ`, where `F` is the truncated field. The difference `(x · ∇) P_N x - (y · ∇) P_N y` splits
into the commutator term `(x · ∇) P_N (x - y)` and the term `((x - y) · ∇) P_N y`, which loses only
one derivative on `x - y`. -/
theorem exists_re_inner_sub_truncatedNavierStokesField_le (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν N : ℝ} {x y : H^{s}(E, E_ℂ)}, 0 ≤ ν →
      truncatedSolenoidalRealProjectionCLM N s x = x →
      truncatedSolenoidalRealProjectionCLM N s y = y →
      (⟪x - y, truncatedNavierStokesField (by linarith) ν N x -
          truncatedNavierStokesField (by linarith) ν N y⟫_ℂ).re ≤
        C * (‖x‖ + ‖y‖) * ‖x - y‖ ^ 2 + C * ‖inclusion (by linarith : s - 1 ≤ s) (x - y)‖ *
          ‖truncationCLM N (s + 1) s y‖ * ‖x - y‖ := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s + 1) := by linarith
  have hs' : (finrank ℝ E : ℝ) < 2 * (s - 1) := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_re_inner_convectiveCLM_truncationCLM_le hs
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_convectiveCLM_le hs
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := E) hs
  set C₄ := ‖(toZeroAtInfty hs' : H^{s - 1}(E, E_ℂ) →L[ℂ] _)‖
  refine ⟨C₁ + C₂ * C₃ + C₂ * C₄, by positivity, fun {ν N x y} hν hx hy ↦ ?_⟩
  have he : truncatedSolenoidalRealProjectionCLM N s (x - y) = x - y := by rw [map_sub, hx, hy]
  obtain ⟨hNe, hPe, hce⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 he
  obtain ⟨-, -, hcy⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hy
  set e := x - y with hed
  set B := convectiveCLM hs0
  set P := truncationCLM (E := E) (F := E_ℂ) N (s + 1) s
  have hF : truncatedNavierStokesField hs0 ν N x - truncatedNavierStokesField hs0 ν N y =
      -truncationCLM N s s (lerayProjectionCLM s (B x (P e) + B e (P y))) +
        (ν : ℂ) • laplacianTruncationCLM N s e := by
    rw [truncatedNavierStokesField_def, truncatedNavierStokesField_def, hed]
    simp only [map_sub, map_add, sub_apply]
    module
  -- The commutator term.
  have hA : -(⟪e, B x (P e)⟫_ℂ).re ≤ C₁ * ‖x‖ * ‖e‖ ^ 2 := by
    rw [← inner_conj_symm, Complex.conj_re]
    exact (neg_le_abs _).trans (h₁ hx he)
  -- The term losing one derivative.
  have hW := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hce
  have hY := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hcy
  have hPY := toZeroAtInfty_truncationCLM_of_truncatedSolenoidalRealProjectionCLM_eq hs0 hs₁ hy
  have hWA (z : E) : ‖complexificationReCLM E (toZeroAtInfty hs0 e z)‖ ≤
      C₄ * ‖inclusion (by linarith : s - 1 ≤ s) e‖ := by
    refine (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hW z).trans ?_
    rw [← toZeroAtInfty_inclusion (hr := hs') (by linarith : s - 1 ≤ s)]
    exact (toZeroAtInfty (F := E_ℂ) hs').le_opNorm _
  have hB : -(⟪e, B e (P y)⟫_ℂ).re ≤
      C₂ * (C₄ * ‖inclusion (by linarith : s - 1 ≤ s) e‖ * ‖P y‖ + ‖e‖ * (C₃ * ‖y‖)) * ‖e‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h₂ hW hPY (by positivity) hWA
        (by positivity) (h₃ hY)) (norm_nonneg _))))
  -- The viscous term is dissipative.
  have hΔ : (⟪e, ((ν : ℂ) • laplacianTruncationCLM N s e)⟫_ℂ).re ≤ 0 := by
    rw [inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]
    exact mul_nonpos_of_nonneg_of_nonpos hν (re_inner_laplacianTruncationCLM_self_nonpos _ _)
  rw [hF, inner_add_right, inner_neg_right, ← inner_truncationCLM_left, hNe,
    ← inner_lerayProjectionCLM_left, hPe, inner_add_right, Complex.add_re, Complex.neg_re,
    Complex.add_re]
  have h₅ : 0 ≤ C₁ * ‖y‖ * ‖e‖ ^ 2 + C₂ * C₃ * ‖x‖ * ‖e‖ ^ 2 +
      C₂ * C₄ * (‖x‖ + ‖y‖) * ‖e‖ ^ 2 +
      (C₁ + C₂ * C₃) * ‖inclusion (by linarith : s - 1 ≤ s) e‖ * ‖P y‖ * ‖e‖ := by positivity
  nlinarith
/-! ### The integrated estimates -/

/-- **`L²` stability of truncated solutions.** Let `s > d / 2 + 1`. There is `C ≥ 0` such that for
`n ≤ n'`, `ν' ≥ 0`, solutions `x` and `y` on `[0, T]` of the truncated equations at levels `n`, `n'`
with viscosities `ν`, `ν'`, `‖y‖_{Hˢ} ≤ R`, and `c` bounding the remainder
`‖(P_{n'} - P_n) ℙ ((x · ∇) P_n x)‖ + |ν - ν'| ‖Δ_n x‖` in `L²`,
`‖x(t) - y(t)‖_{L²} ≤ (‖x(0) - y(0)‖_{L²} + c t) e^{C R t}` on `[0, T]`. -/
theorem exists_norm_inclusion_sub_le_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν ν' n n' T R c : ℝ} {x y : ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν' → n ≤ n' →
      IsTruncatedNavierStokesSolution (by linarith) ν n T x →
      IsTruncatedNavierStokesSolution (by linarith) ν' n' T y → (∀ t ∈ Icc 0 T, ‖y t‖ ≤ R) →
      (∀ t ∈ Icc 0 T, ‖truncationCLM n' 0 s (lerayProjectionCLM s (convectiveCLM (by linarith)
          (x t) (truncationCLM n (s + 1) s (x t)))) - truncationCLM n 0 s (lerayProjectionCLM s
            (convectiveCLM (by linarith) (x t) (truncationCLM n (s + 1) s (x t))))‖ +
          |ν - ν'| * ‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith))
            (laplacianTruncationCLM n s (x t))‖ ≤ c) →
      ∀ t ∈ Icc 0 T,
        ‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x t - y t)‖ ≤
          (‖inclusion (nonneg_of_finrank_lt_two_mul (E := E) (by linarith)) (x 0 - y 0)‖ +
            c * t) * Real.exp (C * R * t) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  obtain ⟨C, hC, h⟩ := exists_re_inner_inclusion_sub_truncatedNavierStokesField_le hs
  refine ⟨C, hC, fun {ν ν' n n' T R c x y} hν' hn hx hy hR hc t ht ↦ ?_⟩
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 hT)
  have hc0 : 0 ≤ c :=
    (add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans (hc 0 hT)
  set L := (inclusion h0 : H^{s}(E, E_ℂ) →L[ℂ] H^{0}(E, E_ℂ)).restrictScalars ℝ
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hd (τ : ℝ) (hτ : τ ∈ Icc 0 T) : HasDerivWithinAt (fun τ ↦ ‖L (x τ - y τ)‖ ^ 2)
      (2 * (⟪L (x τ - y τ), L (truncatedNavierStokesField hs0 ν n (x τ) -
        truncatedNavierStokesField hs0 ν' n' (y τ))⟫_ℂ).re) (Icc 0 T) τ :=
    (L.hasFDerivAt.comp_hasDerivWithinAt τ
      ((hx.hasDerivWithinAt τ hτ).sub (hy.hasDerivWithinAt τ hτ))).norm_sq_re_inner ℂ
  have h' := le_mul_exp_integral_of_deriv_sq_le (K := fun _ ↦ C * R) (c := c) ht.1
    (fun τ _ ↦ norm_nonneg _) continuousOn_const (fun _ _ ↦ by positivity) hc0
    (fun τ hτ ↦ (hd τ (hsub hτ)).mono hsub) (fun τ hτ ↦ by
      have hτ' := hsub hτ
      have h₁ := h (ν := ν) hν' hn (hx.truncatedSolenoidalRealProjectionCLM_eq τ hτ')
        (hy.truncatedSolenoidalRealProjectionCLM_eq τ hτ')
      have h₂ : C * ‖y τ‖ * ‖L (x τ - y τ)‖ ^ 2 ≤ C * R * ‖L (x τ - y τ)‖ ^ 2 := by
        gcongr
        exact hR τ hτ'
      have h₃ := mul_le_mul_of_nonneg_right (hc τ hτ') (norm_nonneg (L (x τ - y τ)))
      exact (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) zero_le_two).trans_eq
        (by ring))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t] at h'
  exact h'

/-- **`Hˢ` stability of truncated solutions.** Let `s > d / 2 + 1`. There is `C ≥ 0` such that for
`ν ≥ 0` and solutions `x, y` on `[0, T]` of the truncated equations at the same level `N` with
`‖x‖_{Hˢ}, ‖y‖_{Hˢ} ≤ R`, and `c` bounding `‖x - y‖_{H^{s-1}} ‖P_N y‖_{H^{s+1}}`,
`‖x(t) - y(t)‖_{Hˢ} ≤ (‖x(0) - y(0)‖_{Hˢ} + C c t) e^{C R t}` on `[0, T]`. -/
theorem exists_norm_sub_le_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν N T R c : ℝ} {x y : ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν →
      IsTruncatedNavierStokesSolution (by linarith) ν N T x →
      IsTruncatedNavierStokesSolution (by linarith) ν N T y →
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ R ∧ ‖y t‖ ≤ R) →
      (∀ t ∈ Icc 0 T, ‖inclusion (by linarith : s - 1 ≤ s) (x t - y t)‖ *
        ‖truncationCLM N (s + 1) s (y t)‖ ≤ c) →
      ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ (‖x 0 - y 0‖ + C * c * t) * Real.exp (C * R * t) := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C, hC, h⟩ := exists_re_inner_sub_truncatedNavierStokesField_le hs
  refine ⟨2 * C, by positivity, fun {ν N T R c x y} hν hx hy hR hc t ht ↦ ?_⟩
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 hT).1
  have hc0 : 0 ≤ c := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hc 0 hT)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hd (τ : ℝ) (hτ : τ ∈ Icc 0 T) : HasDerivWithinAt (fun τ ↦ ‖x τ - y τ‖ ^ 2)
      (2 * (⟪x τ - y τ, truncatedNavierStokesField hs0 ν N (x τ) -
        truncatedNavierStokesField hs0 ν N (y τ)⟫_ℂ).re) (Icc 0 T) τ :=
    ((hx.hasDerivWithinAt τ hτ).sub (hy.hasDerivWithinAt τ hτ)).norm_sq_re_inner ℂ
  have h' := le_mul_exp_integral_of_deriv_sq_le (K := fun _ ↦ 2 * C * R) (c := C * c) ht.1
    (fun τ _ ↦ norm_nonneg _) continuousOn_const (fun _ _ ↦ by positivity) (by positivity)
    (fun τ hτ ↦ (hd τ (hsub hτ)).mono hsub) (fun τ hτ ↦ by
      have hτ' := hsub hτ
      have h₁ := h hν (hx.truncatedSolenoidalRealProjectionCLM_eq τ hτ')
        (hy.truncatedSolenoidalRealProjectionCLM_eq τ hτ')
      have h₂ : C * (‖x τ‖ + ‖y τ‖) * ‖x τ - y τ‖ ^ 2 ≤ 2 * C * R * ‖x τ - y τ‖ ^ 2 := by
        have := add_le_add (hR τ hτ').1 (hR τ hτ').2
        have : C * (‖x τ‖ + ‖y τ‖) ≤ C * (2 * R) := by gcongr; linarith
        nlinarith [sq_nonneg ‖x τ - y τ‖]
      have h₃ : C * ‖inclusion (by linarith : s - 1 ≤ s) (x τ - y τ)‖ *
          ‖truncationCLM N (s + 1) s (y τ)‖ * ‖x τ - y τ‖ ≤ C * c * ‖x τ - y τ‖ := by
        rw [mul_assoc C]
        gcongr
        exact hc τ hτ'
      linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h'
  refine h'.trans ?_
  rw [show t * (2 * C * R) = 2 * C * R * t by ring]
  have : C * c * t ≤ 2 * C * c * t := by nlinarith [mul_nonneg (mul_nonneg hC hc0) ht.1]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end TauCeti
