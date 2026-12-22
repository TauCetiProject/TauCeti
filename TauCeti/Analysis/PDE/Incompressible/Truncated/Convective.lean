/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.BesselPotential
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.BesselPotential
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.Incompressible.EnergyEstimate

/-!
# The energy and commutator estimates for band-limited fields in `Hˢ`

Velocity fields `u : E → E` are handled in the Hilbert Bessel-potential spaces `Hˢ(E; E_ℂ)` of
their complexifications, `E_ℂ = WithLp 2 (Complexification E)`, and `(u · ∇) v` is the convective
term `BesselPotentialSpace.convectiveCLM`. For a real band-limited field `u ∈ Hˢ`, `s > d / 2 + 1`,
with continuous representative `U` that is divergence-free and has `‖∇U‖ ≤ K`, the lift
`P_N u ∈ H^{s+1}` of `u` and the Kato–Ponce commutator estimate give
`|Re ⟪(u · ∇) P_N u, u⟫_{Hˢ}| ≤ C K ‖u‖²_{Hˢ}` with `C` independent of `N`
(`BesselPotentialSpace.exists_abs_re_inner_convectiveCLM_le`).

For two fields, a real solenoidal `u ∈ Hˢ` and a real `w ∈ Hˢ` band-limited at level `N`, the
commutator estimate gives `|Re ⟪(u · ∇) P_N w, w⟫_{Hˢ}| ≤ C ‖u‖ ‖w‖²` with `C` independent of `N`
(`BesselPotentialSpace.exists_abs_re_inner_convectiveCLM_truncationCLM_le`).

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2.
-/

public section

noncomputable section

open MeasureTheory Module WithLp TemperedDistribution
open scoped BesselPotentialSpace InnerProductSpace ENNReal

namespace BesselPotentialSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-- **The energy estimate for band-limited fields.** Let `s > d / 2 + 1`. There is `C` such that
for every band-limited field `u ∈ Hˢ`, `P_N u = u`, whose continuous representative is the
complexification of a divergence-free field `U` with `‖∇U‖ ≤ K`,
`|Re ⟪(u · ∇) P_N u, u⟫_{Hˢ}| ≤ C K ‖u‖²`, where `P_N u ∈ H^{s+1}` is the lift of `u`. -/
theorem exists_abs_re_inner_convectiveCLM_le (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {N K : ℝ} {u : H^{s}(E, E_ℂ)} {U : E → E},
      truncationCLM N s s u = u →
      (∀ x, toZeroAtInfty (by linarith) u x = complexificationOfRealₗᵢ E (U x)) →
      (∀ x, ‖fderiv ℝ U x‖ ≤ K) → (∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0) →
      |(⟪convectiveCLM (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) < 2 * s)) u
        (truncationCLM N (s + 1) s u), u⟫_ℂ).re| ≤ C * K * ‖u‖ ^ 2 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  have h0 : 0 ≤ s := hpos.le
  obtain ⟨C, hC, h⟩ := TauCeti.exists_toDistr_eq_and_abs_re_inner_le_of_contDiff (E := E) hpos
  refine ⟨C, hC, fun {N K u U} hN hu hK hdiv ↦ ?_⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hU : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (by push_cast; linarith) hu
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu
  have hUi : MemLp U ∞ volume := memLp_top_of_bound hU.continuous.aestronglyMeasurable
    ‖toZeroAtInfty hs0 u‖ (.of_forall (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu))
  set w := truncationCLM N (s + 1) s u
  have hwu : w.toDistr = u.toDistr := toDistr_truncationCLM_eq_of_eq hN
  have hw (x : E) : toZeroAtInfty (s := s + 1) (by linarith) w x =
      complexificationOfRealₗᵢ E (U x) := by
    rw [toZeroAtInfty_truncationCLM_of_eq hN hs0, hu]
  set f : E → E_ℂ := fun x ↦ complexificationOfRealₗᵢ E (fderiv ℝ U x (U x))
  have hf : MemLp f ∞ volume := by
    refine memLp_top_of_bound (((complexificationOfRealₗᵢ E).continuous.comp
      ((hU.continuous_fderiv one_ne_zero).clm_apply hU.continuous)).aestronglyMeasurable)
      (K * ‖toZeroAtInfty hs0 u‖) (.of_forall fun x ↦ ?_)
    rw [LinearIsometry.norm_map]
    exact ((fderiv ℝ U x).le_opNorm _).trans (mul_le_mul (hK x)
      (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu x) (norm_nonneg _) hK0)
  obtain ⟨w', hw'N, hbound⟩ := h hU2 (W := u) (N := hf.toLp f) hU
    (fun x ↦ (hK x).trans (Real.le_coe_toNNReal K)) hdiv hUi hf.coeFn_toLp
    (by rw [← toTemperedDistribution_inclusionLp h0 u,
      inclusionLp_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu])
    (hwu ▸ w.memSobolev_toDistr)
  have hB : convectiveCLM (by exact_mod_cast hs0) u w = w' := by
    refine ext ?_
    rw [hw'N, ← toTemperedDistribution_inclusionLp h0,
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [coeFn_inclusionLp_convectiveCLM_ae_eq hs0 hu hw, hf.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  rw [hB, ← Real.coe_toNNReal K hK0]
  exact hbound

/-! ### The convective term of two fields -/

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

/-- **The commutator estimate.** Let `s > d / 2 + 1`. There is `C` such that
`|Re ⟪(u · ∇) P_N w, w⟫_{Hˢ}| ≤ C ‖u‖ ‖w‖²` for every `N`, every real solenoidal `u ∈ Hˢ` and
every real `w ∈ Hˢ` band-limited at level `N`. -/
theorem exists_abs_re_inner_convectiveCLM_truncationCLM_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {N : ℝ} {u w : H^{s}(E, E_ℂ)}, lerayProjectionCLM s u = u →
      complexConjCLM E s u = u → truncationCLM N s s w = w → complexConjCLM E s w = w →
      |(⟪convectiveCLM (by linarith) u (truncationCLM N (s + 1) s w), w⟫_ℂ).re| ≤
        C * ‖u‖ * ‖w‖ ^ 2 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  obtain ⟨C, hC, h⟩ := TauCeti.exists_toDistr_eq_and_abs_re_inner_le (E := E) (H := E_ℂ) hpos
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := E) hs
  refine ⟨2 * C * C₂, by positivity, fun {N u w} hPu hcu hNw hcw ↦ ?_⟩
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
    (complexificationOfRealₗᵢ E).norm_toContinuousLinearMap_comp.trans_le
      ((h₂ hV x).trans (Real.le_coe_toNNReal _))
  have hK : LipschitzWith (C₂ * ‖u‖).toNNReal U :=
    lipschitzWith_of_nnNorm_fderiv_le (hUc.differentiable one_ne_zero) fun x ↦
      (h₂ hU x).trans (Real.le_coe_toNNReal _)
  have hsol : IsSolenoidalOn volume ⊤ U := hUc.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦
    trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs hU hPu x
  set f : E → E_ℂ := fun x ↦ κ (fderiv ℝ V x (U x))
  have hf : MemLp f ∞ volume := memLp_top_fderiv_apply hUc.continuous hVc
    (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hU) (h₂ hV) (by positivity)
  obtain ⟨w', hw'N, hb⟩ := h hUi hv hK hsol (hVc.contDiffOn.hasWeakFDerivOn_fderiv.clm_comp κ) hL
    hf.coeFn_toLp (toDistr_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal hs0 hU hUi)
    (toDistr_eq_toLp_of_toZeroAtInfty_eq_complexificationOfReal hs0 hV hv)
    (toDistr_truncationCLM_eq_of_eq hNw ▸ (truncationCLM N (s + 1) s w).memSobolev_toDistr)
  have hPw (x : E) : toZeroAtInfty (s := s + 1) (by linarith) (truncationCLM N (s + 1) s w) x =
      complexificationOfRealₗᵢ E (V x) := by
    rw [toZeroAtInfty_truncationCLM_of_eq hNw hs0, hV]
  have hB : convectiveCLM (by linarith) u (truncationCLM N (s + 1) s w) = w' := by
    refine ext ?_
    rw [hw'N, ← toTemperedDistribution_inclusionLp (nonneg_of_finrank_lt_two_mul hs0),
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [coeFn_inclusionLp_convectiveCLM_ae_eq hs0 hU hPw, hf.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
    simp only [f, κ, U, LinearIsometry.coe_toContinuousLinearMap]
  rw [hB]
  refine hb.trans ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  nlinarith [norm_nonneg u, norm_nonneg w, mul_nonneg hC hC₂]

end BesselPotentialSpace
