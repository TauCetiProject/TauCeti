/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Helmholtz.Kernel
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.IsolatedSingularity

/-!
# The Helmholtz kernel at the source

`TauCeti.tendsto_helmholtzKernel_nhds_zero` gives the two limits needed to shrink the
inner sphere in Green's formula. In dimension `d ≥ 2`, multiplying by `r^(d-1)` makes the
kernel tend to zero and its outward radial derivative tend to the negative reciprocal of
the area of the unit sphere. Both the kernel and its derivative are locally integrable.

The Wronskian avoids separate treatments of the logarithmic and power singularities.
Write `J_ν(kr) = r^ν A(r)` with `A(r) = (k/2)^ν Ω_d(k, r) / Γ(d/2)`, where the zonal
Bessel function `TauCeti.besselZonal` is smooth and equals one at zero. For
`Q = H⁽¹⁾_ν(kr) / J_ν(kr)`, DLMF 10.5.3 (`Complex.hasDerivAt_hankelH1_div_besselJ`)
gives `r^(d-1) Q' = 2i / (π A²)`.
Consequently `r^(d-1) Q → 0` by l'Hôpital's rule, and in the derivative of `A Q` only
the term `A Q'` contributes to the limiting flux.

## References

* NIST Digital Library of Mathematical Functions, <https://dlmf.nist.gov/10.5.E3>.
-/

public section

open Filter Topology Module Complex MeasureTheory Set
open scoped Real

namespace TauCeti

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def regularFactor (k r : ℝ) : ℂ :=
  (((k / 2) ^ besselIndex V / Real.Gamma (finrank ℝ V / 2) : ℝ) : ℂ) *
    besselZonal (finrank ℝ V) k r

private noncomputable def hankelQuotient (k r : ℝ) : ℂ :=
  hankelH1 (besselIndex V) (k * r) / besselJ (besselIndex V) (k * r)

private theorem contDiff_regularFactor (k : ℝ) : ContDiff ℝ 1 (regularFactor V k) :=
  contDiff_const.mul ((contDiff_besselZonal _ _).of_le le_top)

variable {V} {k : ℝ}

-- Keep the factorization and nonvanishing together, including the value at the endpoint.
private theorem eventually_regularFactor (hd : 1 ≤ finrank ℝ V) (hk : 0 < k) :
    ∀ᶠ r in 𝓝[≥] (0 : ℝ), regularFactor V k r ≠ 0 ∧
      besselJ (besselIndex V) (k * r) = ((r ^ besselIndex V : ℝ) : ℂ) * regularFactor V k r := by
  have hΓ := Real.Gamma_pos_of_pos (half_pos (Nat.cast_pos (α := ℝ) |>.2 hd))
  have hA : regularFactor V k 0 ≠ 0 := by
    simp only [regularFactor, besselZonal_zero_right hd, mul_one, ofReal_ne_zero]
    exact div_ne_zero (by positivity) hΓ.ne'
  have hc := (contDiff_regularFactor V k).continuous.continuousAt.eventually_ne hA
  filter_upwards [self_mem_nhdsWithin, hc.filter_mono nhdsWithin_le_nhds] with r hr hne
  refine ⟨hne, ?_⟩
  have hν : (finrank ℝ V : ℂ) / 2 - 1 = (besselIndex V : ℂ) := by
    simp only [besselIndex_def, ofReal_div, ofReal_sub, ofReal_natCast, ofReal_ofNat]
    ring
  have he : ((k : ℂ) * r / 2) ^ (besselIndex V : ℂ) =
      ((r ^ besselIndex V : ℝ) : ℂ) * (((k / 2) ^ besselIndex V : ℝ) : ℂ) := by
    rw [← ofReal_mul (r ^ besselIndex V), ← Real.mul_rpow hr (by positivity),
      ofReal_cpow (mul_nonneg hr (by positivity))]
    push_cast
    ring_nf
  have hJ := cpow_mul_besselZonal_eq_gamma_mul_besselJ (finrank ℝ V) k r
  have hG : Gamma (finrank ℝ V / 2) = (Real.Gamma (finrank ℝ V / 2) : ℂ) := by
    simpa using Gamma_ofReal (finrank ℝ V / 2)
  rw [hν, he, hG] at hJ
  apply mul_left_cancel₀ (ofReal_ne_zero.2 hΓ.ne')
  rw [← hJ, regularFactor, ofReal_div]
  field_simp

private theorem pow_finrank_sub_one_eq_mul_sq_rpow_besselIndex (hd : 1 ≤ finrank ℝ V)
    {r : ℝ} (hr : 0 < r) : r ^ (finrank ℝ V - 1) = r * (r ^ besselIndex V) ^ 2 := by
  have he : ((finrank ℝ V - 1 : ℕ) : ℝ) = besselIndex V * (2 : ℕ) + 1 := by
    simpa only [Nat.cast_sub hd, Nat.cast_one, Nat.cast_ofNat, mul_comm] using
      (two_mul_besselIndex_add_one V).symm
  rw [← Real.rpow_natCast, he]
  simp only [Real.rpow_add_one hr.ne', Real.rpow_mul_natCast hr.le, mul_comm _ r]

private theorem eventually_hasDerivAt_hankelQuotient (hd : 1 ≤ finrank ℝ V) (hk : 0 < k) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt (hankelQuotient V k)
      (2 * I / (π * regularFactor V k r ^ 2) / (r : ℂ) ^ (finrank ℝ V - 1)) r := by
  have he := (eventually_regularFactor hd hk).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  filter_upwards [self_mem_nhdsWithin, he] with r hr hA
  have hr : 0 < r := hr
  have hz : (k : ℂ) * r ∈ slitPlane := by
    rw [← ofReal_mul, ofReal_mem_slitPlane]
    positivity
  have hpow : ((r ^ besselIndex V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hJ : besselJ (besselIndex V) (k * r) ≠ 0 := hA.2.symm ▸ mul_ne_zero hpow hA.1
  have hder := (hasDerivAt_hankelH1_div_besselJ _ hz hJ).comp
    (r : ℂ) (hasDerivAt_id' (r : ℂ) |>.const_mul (k : ℂ))
  refine hder.comp_ofReal.congr_deriv ?_
  rw [hA.2, ← ofReal_pow, pow_finrank_sub_one_eq_mul_sq_rpow_besselIndex hd hr]
  simp only [ofReal_mul, ofReal_pow]
  field_simp

private theorem tendsto_hankelQuotient (hd : 2 ≤ finrank ℝ V) (hk : 0 < k) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (finrank ℝ V - 1) * hankelQuotient V k r)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (finrank ℝ V - 1) * deriv (hankelQuotient V k) r)
      (𝓝[>] 0) (𝓝 (2 * I / (π * regularFactor V k 0 ^ 2))) := by
  have hd' : 1 ≤ finrank ℝ V := by omega
  have hA := ((eventually_regularFactor hd' hk).self_of_nhdsWithin le_rfl).1
  have hAc := (contDiff_regularFactor V k).continuous.continuousAt (x := 0)
  have he := eventually_hasDerivAt_hankelQuotient hd' hk
  have ht : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (finrank ℝ V - 1) * deriv (hankelQuotient V k) r)
      (𝓝[>] 0) (𝓝 (2 * I / (π * regularFactor V k 0 ^ 2))) := by
    refine (tendsto_const_nhds.div (tendsto_const_nhds.mul
      ((hAc.tendsto.mono_left nhdsWithin_le_nhds).pow 2))
        (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (pow_ne_zero 2 hA))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, he] with r hr hder
    rw [Pi.div_apply, hder.deriv,
      mul_div_cancel₀ _ (pow_ne_zero _ (ofReal_ne_zero.2 (ne_of_gt hr)))]
  refine ⟨?_, ht⟩
  have hf : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      HasDerivAt (hankelQuotient V k) (deriv (hankelQuotient V k) r) r :=
    he.mono fun _ hder ↦ hder.differentiableAt.hasDerivAt
  have hzero := (ofRealCLM.continuous.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul ht
  have hlim := tendsto_pow_smul_nhdsGT_zero_of_hasDerivAt
    (n := finrank ℝ V - 1) (by omega) hf (by
      simpa only [real_smul, ofReal_pow, ofReal_mul, pow_succ', mul_assoc, ofRealCLM_apply,
        ofReal_zero, zero_mul] using hzero)
  simpa only [real_smul, ofReal_pow] using hlim

variable (V) in
private noncomputable def sourceProfile (k r : ℝ) : ℂ :=
  I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) *
    (regularFactor V k r * hankelQuotient V k r)

-- Near the source, `J_ν(kr)` has no zeros on the punctured interval, so the profile
-- `c A Q` represents both the kernel and its derivative.
private theorem eventually_helmholtzKernel_eq_sourceProfile (hd : 1 ≤ finrank ℝ V) (hk : 0 < k) :
    ∀ᶠ x in 𝓝[≠] (0 : V), helmholtzKernel V k x = sourceProfile V k ‖x‖ ∧
      HasFDerivAt (helmholtzKernel V k)
        ((‖x‖⁻¹ • innerSL ℝ x).smulRight (deriv (sourceProfile V k) ‖x‖)) x := by
  have hn := tendsto_norm_nhdsNE_zero (E := V)
  have heq : helmholtzKernel V k =ᶠ[𝓝[≠] 0] sourceProfile V k ∘ norm := by
    have hA := (eventually_regularFactor hd hk).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin, hn.eventually hA] with y hy h
    have hr := norm_pos_iff.2 hy
    have hpow : ((‖y‖ ^ besselIndex V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have hkπ : 0 ≤ k / (2 * π) := by positivity
    have hratio := Real.div_rpow hkπ hr.le (besselIndex V)
    simp only [helmholtzKernel_of_ne_zero k hy, div_mul_eq_div_div k (2 * π), hratio,
      ofReal_div, Function.comp_apply, sourceProfile, hankelQuotient, h.2]
    field_simp [h.1]
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 heq,
    hn.eventually (eventually_hasDerivAt_hankelQuotient hd hk)] with x hx he hQ
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hx)] at he
  have hp : DifferentiableAt ℝ (sourceProfile V k) ‖x‖ :=
    (((contDiff_regularFactor V k).differentiable one_ne_zero _).mul
      hQ.differentiableAt).const_mul _
  refine ⟨he.self_of_nhds, ((hp.hasDerivAt.hasFDerivAt.comp x
    (hasFDerivAt_norm_of_ne hx)).congr_fderiv ?_).congr_of_eventuallyEq he⟩
  ext v
  simp [mul_assoc]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

variable (V) in
private theorem source_flux (hk : 0 < k) :
    I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) *
      (regularFactor V k 0 * (2 * I / (π * regularFactor V k 0 ^ 2))) =
      -(((volume : Measure V).toSphere.real univ : ℂ)⁻¹) := by
  rcases (finrank ℝ V).eq_zero_or_pos with hd | hd
  · simp [regularFactor, measureReal_def, hd, Real.Gamma_zero]
  have hΓ := Real.Gamma_pos_of_pos (half_pos (Nat.cast_pos (α := ℝ) |>.2 hd))
  have hp : π ^ ((finrank ℝ V : ℝ) / 2) = π ^ besselIndex V * π := by
    rw [← Real.rpow_add_one Real.pi_ne_zero, besselIndex_def]
    congr 1
    ring
  have hkπ : (k / (2 * π)) ^ besselIndex V = (k / 2) ^ besselIndex V / π ^ besselIndex V := by
    rw [div_mul_eq_div_div, Real.div_rpow (by positivity) Real.pi_pos.le]
  rw [measureReal_def, toSphere_volume_apply_univ,
    ENNReal.toReal_ofReal (div_nonneg (by positivity) hΓ.le)]
  simp only [hp, hkπ, regularFactor, besselZonal_zero_right hd, mul_one]
  push_cast
  have hpow : (((k / 2) ^ besselIndex V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hpi : ((π ^ besselIndex V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  field_simp
  rw [I_sq]
  ring

private theorem tendsto_sourceProfile (hd : 2 ≤ finrank ℝ V) (hk : 0 < k) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (finrank ℝ V - 1) * sourceProfile V k r)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (finrank ℝ V - 1) * deriv (sourceProfile V k) r)
      (𝓝[>] 0) (𝓝 (-(((volume : Measure V).toSphere.real univ : ℂ)⁻¹))) := by
  let c := I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ)
  obtain ⟨hQ, hQ'⟩ := tendsto_hankelQuotient hd hk
  obtain ⟨hA, hA'⟩ := contDiff_one_iff_deriv.mp (contDiff_regularFactor V k)
  have hAt := hA.continuous.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  constructor
  · have h := (hAt.mul hQ).const_mul c
    rw [mul_zero, mul_zero] at h
    exact h.congr fun r ↦ by unfold sourceProfile c; ring
  have h := (((hA'.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul hQ).add
    (hAt.mul hQ')).const_mul c
  rw [mul_zero, zero_add, source_flux V hk] at h
  refine h.congr' ?_
  filter_upwards [eventually_hasDerivAt_hankelQuotient (V := V) (by omega) hk] with r hdQ
  have hder := (((hA r).hasDerivAt.mul hdQ.differentiableAt.hasDerivAt).const_mul c).deriv
  simp only [Pi.mul_apply, c] at hder
  unfold sourceProfile c
  rw [hder]
  ring

/-- **Behaviour at the source of the outgoing Helmholtz kernel.** With `r = ‖x‖` and
`d = finrank ℝ V ≥ 2`, `r^(d-1) Φ_k → 0` and `r^(d-1) ∂_r Φ_k → -1/|S^(d-1)|`.
The kernel and its full Fréchet derivative are locally integrable. -/
theorem tendsto_helmholtzKernel_nhds_zero (hd : 2 ≤ finrank ℝ V) (hk : 0 < k) :
    Tendsto (fun x : V ↦ (‖x‖ : ℂ) ^ (finrank ℝ V - 1) * helmholtzKernel V k x)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun x : V ↦ (‖x‖ : ℂ) ^ (finrank ℝ V - 1) *
      fderiv ℝ (helmholtzKernel V k) x (‖x‖⁻¹ • x)) (𝓝[≠] 0)
        (𝓝 (-(((volume : Measure V).toSphere.real univ : ℂ)⁻¹))) ∧
    LocallyIntegrable (helmholtzKernel V k) ∧
    LocallyIntegrable (fderiv ℝ (helmholtzKernel V k)) := by
  obtain ⟨hf, hf'⟩ := tendsto_sourceProfile hd hk
  have he := eventually_helmholtzKernel_eq_sourceProfile (V := V) (by omega) hk
  have hs : ((finrank ℝ V - 1 : ℕ) : ℝ) < finrank ℝ V := by gcongr; omega
  have ht := (hf.comp (tendsto_norm_nhdsNE_zero (E := V))).congr'
    (he.mono fun x hx ↦ congrArg ((‖x‖ : ℂ) ^ (finrank ℝ V - 1) * ·) hx.1.symm)
  refine ⟨ht, (hf'.comp tendsto_norm_nhdsNE_zero).congr' ?_, ?_, ?_⟩
  · filter_upwards [he, self_mem_nhdsWithin] with x hx hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hunit : (‖x‖⁻¹ • innerSL ℝ x) (‖x‖⁻¹ • x) = 1 := by
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, smul_eq_mul, pow_two, inv_mul_cancel_left₀ hpos.ne',
        inv_mul_cancel₀ hpos.ne']
    simp only [Function.comp_apply, hx.2.fderiv, ContinuousLinearMap.smulRight_apply,
      hunit, one_smul]
  · have hc := (contDiffOn_helmholtzKernel (V := V) (n := 1) hk).continuousOn
    apply hc.locallyIntegrable_of_isBoundedUnder_norm_rpow_mul_norm hs
    simpa using ht.norm.isBoundedUnder_le
  · have hc : ContinuousOn (fderiv ℝ (helmholtzKernel V k)) {0}ᶜ := fun x hx ↦
      ((contDiffAt_helmholtzKernel (n := 1) hk hx).continuousAt_fderiv
        one_ne_zero).continuousWithinAt
    apply hc.locallyIntegrable_of_isBoundedUnder_norm_rpow_mul_norm hs
    refine ((hf'.comp (tendsto_norm_nhdsNE_zero (E := V))).norm.congr' ?_).isBoundedUnder_le
    filter_upwards [he, self_mem_nhdsWithin] with x hx hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    simp [hx.2.fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm,
      hpos.ne']

end TauCeti
