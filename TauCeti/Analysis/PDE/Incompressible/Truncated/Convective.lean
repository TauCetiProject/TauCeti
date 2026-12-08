/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.BesselPotential
public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra.Smul
public import TauCeti.Analysis.Sobolev.BesselPotential.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.Incompressible.EnergyEstimate

/-!
# The convective term and the energy estimate in `Hˢ`

Velocity fields `u : E → E` are handled in the Hilbert Bessel-potential spaces `Hˢ(E; E_ℂ)` of
their complexifications, `E_ℂ = WithLp 2 (Complexification E)`. This file provides the operators of
the Fourier-truncated Euler and Navier–Stokes equations that are not Fourier multipliers.

**Real fields.** The real fields are the fixed points of the conjugation
`BesselPotentialSpace.complexConjCLM`. The Fourier truncations and the truncated Laplacian commute
with it (`BesselPotentialSpace.truncationCLM_complexConjCLM`,
`BesselPotentialSpace.laplacianTruncationCLM_complexConjCLM`).

**The convective term.** For `s > d / 2`, `(u · ∇) v = ∑ᵢ uᵢ ∂ᵢ v` is a continuous bilinear map
`Hˢ × H^{s+1} → Hˢ` (`BesselPotentialSpace.convectiveCLM`). For real fields with continuous
representatives `U` and `V` it is the complexification of `x ↦ ∇V(x) U(x)`
(`BesselPotentialSpace.coeFn_inclusionLp_convectiveCLM_ae_eq`), so it is real
(`BesselPotentialSpace.complexConjCLM_convectiveCLM`).

**The energy estimate.** For a real band-limited field `u ∈ Hˢ`, `s > d / 2 + 1`, with continuous
representative `U` that is divergence-free and has `‖∇U‖ ≤ K`, the lift `P_N u ∈ H^{s+1}` of `u` and
the Kato–Ponce commutator estimate give
`|Re ⟪(u · ∇) P_N u, u⟫_{Hˢ}| ≤ C K ‖u‖²_{Hˢ}` with `C` independent of `N`
(`BesselPotentialSpace.exists_abs_re_inner_convectiveCLM_le`).

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2.
-/

public section

noncomputable section

open MeasureTheory Module WithLp TemperedDistribution
open scoped BesselPotentialSpace InnerProductSpace ENNReal NNReal

namespace BesselPotentialSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r s : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### Truncations and conjugation -/

theorem truncationCLM_complexConjCLM (N : ℝ) (u : H^{s}(E, E_ℂ)) :
    truncationCLM N r s (complexConjCLM E s u) = complexConjCLM E r (truncationCLM N r s u) := by
  rw [complexConjCLM_apply, complexConjCLM_apply]
  exact truncationCLM_conjPostcomp N _ u

theorem laplacianTruncationCLM_complexConjCLM (N : ℝ) (u : H^{s}(E, E_ℂ)) :
    laplacianTruncationCLM N s (complexConjCLM E s u) =
      complexConjCLM E s (laplacianTruncationCLM N s u) := by
  rw [complexConjCLM_apply, complexConjCLM_apply]
  exact laplacianTruncationCLM_conjPostcomp N _ u

/-! ### The convective term -/

/-- The component `uᵢ = ⟪bᵢ, u⟫` of a field along the `i`-th vector of the standard orthonormal
basis `(bᵢ)` of `E`. -/
def componentCLM (s : ℝ) (i : Fin (finrank ℝ E)) : H^{s}(E, E_ℂ) →L[ℂ] H^{s}(E) :=
  postcomp E s 2
    (innerSL ℂ (WithLp.toLp 2 (Complexification.ofReal (stdOrthonormalBasis ℝ E i))))

theorem componentCLM_apply (s : ℝ) (i : Fin (finrank ℝ E)) (u : H^{s}(E, E_ℂ)) :
    componentCLM s i u = postcomp E s 2
      (innerSL ℂ (WithLp.toLp 2 (Complexification.ofReal (stdOrthonormalBasis ℝ E i)))) u :=
  (rfl)

/-- For `s ≥ 0`, the `L²` function of the component `uᵢ` is `x ↦ ⟪bᵢ, u(x)⟫`. -/
theorem coeFn_inclusionLp_componentCLM (hs : 0 ≤ s) (i : Fin (finrank ℝ E)) (u : H^{s}(E, E_ℂ)) :
    ⇑(inclusionLp hs (componentCLM s i u)) =ᵐ[volume] fun x ↦ ⟪WithLp.toLp 2
      (Complexification.ofReal (stdOrthonormalBasis ℝ E i)), inclusionLp hs u x⟫_ℂ := by
  rw [componentCLM_apply, inclusionLp_postcomp]
  filter_upwards [(innerSL ℂ (WithLp.toLp 2 (Complexification.ofReal
    (stdOrthonormalBasis ℝ E i)))).coeFn_compLp (inclusionLp hs u)] with x h
  rw [h, innerSL_apply_apply]

/-- **The convective term** `(u · ∇) v = ∑ᵢ uᵢ ∂ᵢ v` of `u ∈ Hˢ(E; E_ℂ)` and
`v ∈ H^{s+1}(E; E_ℂ)`, `s > d / 2`, where `uᵢ` are the components of `u` along the standard
orthonormal basis `(bᵢ)` of `E`: a continuous bilinear map with values in `Hˢ`. For real fields it
is the complexification of `x ↦ ∇V(x) U(x)`
(`BesselPotentialSpace.coeFn_inclusionLp_convectiveCLM_ae_eq`). -/
def convectiveCLM (hs : finrank ℝ E < 2 * s) :
    H^{s}(E, E_ℂ) →L[ℂ] H^{s + 1}(E, E_ℂ) →L[ℂ] H^{s}(E, E_ℂ) :=
  ∑ i, (smulCLM E_ℂ hs).bilinearComp (componentCLM s i)
    (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (stdOrthonormalBasis ℝ E i))

theorem convectiveCLM_apply (hs : finrank ℝ E < 2 * s) (u : H^{s}(E, E_ℂ))
    (v : H^{s + 1}(E, E_ℂ)) :
    convectiveCLM hs u v = ∑ i, smulCLM E_ℂ hs (componentCLM s i u)
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (stdOrthonormalBasis ℝ E i) v) := by
  simp [convectiveCLM]

/-- **The convective term of real fields.** If the continuous representatives of `u ∈ Hˢ` and
`v ∈ H^{s+1}` are the complexifications of real fields `U` and `V`, then `(u · ∇) v` is the
complexification of `x ↦ ∇V(x) U(x)`. -/
theorem coeFn_inclusionLp_convectiveCLM_ae_eq (hs : (finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E, E_ℂ)} {v : H^{s + 1}(E, E_ℂ)} {U V : E → E}
    (hu : ∀ x, toZeroAtInfty hs u x = complexificationOfRealₗᵢ E (U x))
    (hv : ∀ x, toZeroAtInfty (by linarith) v x = complexificationOfRealₗᵢ E (V x)) :
    ⇑(inclusionLp (nonneg_of_finrank_lt_two_mul hs) (convectiveCLM hs u v)) =ᵐ[volume]
      fun x ↦ complexificationOfRealₗᵢ E (fderiv ℝ V x (U x)) := by
  set b := stdOrthonormalBasis ℝ E
  have h0 := nonneg_of_finrank_lt_two_mul hs
  have hd (i) : ⇑(inclusionLp h0 (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) v))
      =ᵐ[volume] fun x ↦ complexificationOfRealₗᵢ E (fderiv ℝ V x (b i)) := by
    refine Filter.EventuallyEq.trans ?_
      (coeFn_inclusionLp_lineDerivCLM_ae_eq_of_toZeroAtInfty_eq_complexificationOfReal
        (s := s + 1) (by linarith) (by linarith) hv (b i))
    exact (toDistr_eq_toDistr_iff_inclusionLp_ae_eq h0 _).1 (by
      rw [toDistr_lineDerivCLM, toDistr_lineDerivCLM, toDistr_inclusion])
  have hc (i) : ⇑(inclusionLp h0 (componentCLM s i u)) =ᵐ[volume]
      fun x ↦ ((⟪b i, U x⟫_ℝ : ℝ) : ℂ) := by
    filter_upwards [coeFn_inclusionLp_componentCLM h0 i u,
      coeFn_inclusionLp_ae_eq_complexificationOfReal hs hu] with x h₁ h₂
    rw [h₁, h₂, complexificationOfRealₗᵢ_apply, complexification_inner_toLp_ofReal]
  have hi (i) : ⇑(inclusionLp h0 (smulCLM E_ℂ hs (componentCLM s i u)
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) v))) =ᵐ[volume]
        fun x ↦ ((⟪b i, U x⟫_ℝ : ℝ) : ℂ) • complexificationOfRealₗᵢ E (fderiv ℝ V x (b i)) := by
    filter_upwards [coeFn_inclusionLp_smulCLM hs h0 (componentCLM s i u)
        (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i) v), hc i, hd i]
      with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [convectiveCLM_apply]
  filter_upwards [coeFn_inclusionLp_sum_ae_eq h0 Finset.univ fun i _ ↦ hi i] with x hx
  rw [hx]
  conv_rhs => rw [← b.sum_repr' (U x)]
  simp only [map_sum, map_smul, Complex.coe_smul]

/-- **The convective term of real fields is real.** -/
theorem complexConjCLM_convectiveCLM (hs : (finrank ℝ E : ℝ) < 2 * s) {u : H^{s}(E, E_ℂ)}
    {v : H^{s + 1}(E, E_ℂ)} (hu : complexConjCLM E s u = u)
    (hv : complexConjCLM E (s + 1) v = v) :
    complexConjCLM E s (convectiveCLM hs u v) = convectiveCLM hs u v := by
  have h0 := nonneg_of_finrank_lt_two_mul hs
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s + 1) := by linarith
  have hB := coeFn_inclusionLp_convectiveCLM_ae_eq hs
    (toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs hu)
    (toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs₁ hv)
  refine inclusionLp_injective h0 (Lp.ext ?_)
  rw [inclusionLp_complexConjCLM]
  filter_upwards [(complexificationConj E).coeFn_compLp (inclusionLp h0 (convectiveCLM hs u v)),
    hB] with x h₁ h₂
  rw [h₁, h₂, complexificationOfRealₗᵢ_apply, complexificationConj_toLp_ofReal]

/-- **The energy estimate for band-limited fields.** Let `s > d / 2 + 1`. There is `C` such that
for every band-limited field `u ∈ Hˢ`, `P_N u = u`, whose continuous representative is the
complexification of a divergence-free field `U` with `‖∇U‖ ≤ K`,
`|Re ⟪(u · ∇) P_N u, u⟫_{Hˢ}| ≤ C K ‖u‖²`, where `P_N u ∈ H^{s+1}` is the lift of `u`. -/
theorem exists_abs_re_inner_convectiveCLM_le (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {N : ℝ} {K : ℝ≥0} {u : H^{s}(E, E_ℂ)} {U : E → E},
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
      (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu x) (norm_nonneg _)
      K.coe_nonneg)
  obtain ⟨w', hw'N, hbound⟩ := h hU2 (W := u) (N := hf.toLp f) hU hK hdiv hUi hf.coeFn_toLp
    (by
      rw [← toTemperedDistribution_inclusionLp h0 u]
      congr 1
      refine Lp.ext ?_
      filter_upwards [coeFn_inclusionLp_ae_eq_complexificationOfReal hs0 hu,
        (complexificationOfRealₗᵢ E).toContinuousLinearMap.coeFn_compLp (hU2.toLp U),
        hU2.coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃, LinearIsometry.coe_toContinuousLinearMap])
    (hwu ▸ w.memSobolev_toDistr)
  have hB : convectiveCLM (by exact_mod_cast hs0) u w = w' := by
    refine ext ?_
    rw [hw'N, ← toTemperedDistribution_inclusionLp h0,
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [coeFn_inclusionLp_convectiveCLM_ae_eq hs0 hu hw, hf.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  rw [hB]
  exact hbound

end BesselPotentialSpace
