/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra.Smul
public import TauCeti.Analysis.Sobolev.BesselPotential.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty

/-!
# The convective term in `Hˢ`

Velocity fields `u : E → E` are handled in the Hilbert Bessel-potential spaces `Hˢ(E; E_ℂ)` of
their complexifications, `E_ℂ = WithLp 2 (Complexification E)`. For `s > d / 2`, the convective
term `(u · ∇) v = ∑ᵢ uᵢ ∂ᵢ v` is a continuous bilinear map `Hˢ × H^{s+1} → Hˢ`
(`BesselPotentialSpace.convectiveCLM`), where `uᵢ` are the components of `u` along the standard
orthonormal basis of `E` (`BesselPotentialSpace.componentCLM`). For real fields with continuous
representatives `U` and `V` it is the complexification of `x ↦ ∇V(x) U(x)`
(`BesselPotentialSpace.coeFn_inclusionLp_convectiveCLM_ae_eq`), and its continuous representative is
`x ↦ ∇V(x) U(x)` (`BesselPotentialSpace.toZeroAtInfty_convectiveCLM`), so it is real
(`BesselPotentialSpace.complexConjCLM_convectiveCLM`). The tame estimate for `(w · ∇) y` is in
`TauCeti.Analysis.PDE.Incompressible.Convective.BesselPotential.Tame`.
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

end BesselPotentialSpace
