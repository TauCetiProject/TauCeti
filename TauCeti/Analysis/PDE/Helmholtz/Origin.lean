/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Helmholtz.Kernel
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Calculus.Deriv.PowerGrowth
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.IsolatedSingularity

/-!
# The Helmholtz kernel at the source

`TauCeti.tendsto_helmholtzKernel_nhds_zero` gives the two limits needed to shrink the
inner sphere in Green's formula. In dimension `d ≥ 2`, multiplying by `r^(d-1)` makes the
kernel tend to zero and its outward radial derivative tend to the negative reciprocal of
the area of the unit sphere. Both the kernel and its derivative are locally integrable.

The Wronskian avoids separate treatments of the logarithmic and power singularities.
Write `J_ν(kr) = r^ν A(r)` using `Complex.besselJ_def`, so `A` is regular and nonzero
at zero. For `Q = H⁽¹⁾_ν(kr) / J_ν(kr)`, DLMF 10.5.3
(`Complex.besselJ_mul_deriv_hankelH1_sub`) gives `r^(d-1) Q' = 2i / (π A²)`.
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
  (((k / 2) ^ besselIndex V : ℝ) : ℂ) *
    regularizedHGFun 0 {(besselIndex V : ℂ) + 1} (-((k : ℂ) * r / 2) ^ 2)

private noncomputable def hankelQuotient (k r : ℝ) : ℂ :=
  hankelH1 (besselIndex V) (k * r) / besselJ (besselIndex V) (k * r)

private theorem contDiff_regularFactor (k : ℝ) : ContDiff ℝ 1 (regularFactor V k) := by
  have ha : ContDiff ℂ 1 (regularizedHGFun 0 {(besselIndex V : ℂ) + 1}) :=
    contDiff_iff_contDiffAt.2 fun z ↦ (analyticAt_regularizedHGFun_zero z).contDiffAt
  have hc : ContDiff ℝ 1 (fun r : ℝ ↦ -((k : ℂ) * ofRealCLM r / 2) ^ 2) := by fun_prop
  exact contDiff_const.mul ((ha.restrict_scalars ℝ).comp hc)

private theorem regularFactor_zero (k : ℝ) :
    regularFactor V k 0 = (((k / 2) ^ besselIndex V /
      Real.Gamma (finrank ℝ V / 2) : ℝ) : ℂ) := by
  have he : (besselIndex V : ℂ) + 1 = ((finrank ℝ V / 2 : ℝ) : ℂ) := by
    rw [besselIndex_def]
    push_cast
    ring
  rw [regularFactor, he, ofReal_zero, mul_zero, zero_div, zero_pow two_ne_zero, neg_zero,
    regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton, Nat.cast_zero, add_zero,
    Gamma_ofReal]
  simp [div_eq_mul_inv]

private theorem besselJ_eq_mul_regularFactor {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) :
    besselJ (besselIndex V) (k * r) = ((r ^ besselIndex V : ℝ) : ℂ) * regularFactor V k r := by
  have he : ((k : ℂ) * r / 2) ^ (besselIndex V : ℂ) =
      ((r ^ besselIndex V : ℝ) : ℂ) * (((k / 2) ^ besselIndex V : ℝ) : ℂ) := by
    rw [← ofReal_mul (r ^ besselIndex V), ← Real.mul_rpow hr (by positivity),
      ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  simp only [besselJ_def, he, regularFactor, mul_assoc]

variable {V} {k r : ℝ}

private theorem hasDerivAt_hankelQuotient (hd : 1 ≤ finrank ℝ V) (hk : 0 < k) (hr : 0 < r)
    (hA : regularFactor V k r ≠ 0) :
    HasDerivAt (hankelQuotient V k)
      (2 * I / (π * regularFactor V k r ^ 2) / (r : ℂ) ^ (finrank ℝ V - 1)) r := by
  have hz : (k : ℂ) * r ∈ slitPlane := by
    rw [← ofReal_mul, ofReal_mem_slitPlane]
    positivity
  have hJ : besselJ (besselIndex V) (k * r) ≠ 0 := by
    rw [besselJ_eq_mul_regularFactor V hk.le hr.le]
    exact mul_ne_zero (ofReal_ne_zero.2 (by positivity)) hA
  have hder := ((analyticOnNhd_hankelH1 (besselIndex V) _ hz).differentiableAt.hasDerivAt.div
    (analyticOnNhd_besselJ (besselIndex V) _ hz).differentiableAt.hasDerivAt hJ).comp
    (r : ℂ) (hasDerivAt_id' (r : ℂ) |>.const_mul (k : ℂ))
  refine hder.comp_ofReal.congr_deriv ?_
  rw [mul_comm (deriv (hankelH1 _) _), mul_comm (hankelH1 _ _),
    besselJ_mul_deriv_hankelH1_sub _ hz]
  have he : r ^ (finrank ℝ V - 1) = r * (r ^ besselIndex V) ^ 2 := by
    rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← two_mul_besselIndex_add_one,
      Real.rpow_add_one hr.ne', ← Real.rpow_mul_natCast hr.le]
    push_cast
    ring_nf
  rw [besselJ_eq_mul_regularFactor V hk.le hr.le,
    ← ofReal_pow, he, ofReal_mul, ofReal_pow]
  have hpow : ((r ^ besselIndex V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  field_simp

private theorem regularFactor_zero_ne (hd : 0 < finrank ℝ V) (hk : 0 < k) :
    regularFactor V k 0 ≠ 0 := by
  rw [regularFactor_zero, ofReal_ne_zero]
  exact div_ne_zero (by positivity) (Real.Gamma_pos_of_pos
    (half_pos (Nat.cast_pos.2 hd))).ne'

private theorem tendsto_hankelQuotient (hd : 2 ≤ finrank ℝ V) (hk : 0 < k) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (finrank ℝ V - 1) * hankelQuotient V k r)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (finrank ℝ V - 1) * deriv (hankelQuotient V k) r)
      (𝓝[>] 0) (𝓝 (2 * I / (π * regularFactor V k 0 ^ 2))) := by
  have hA := regularFactor_zero_ne (V := V) (by omega) hk
  have hAc := (contDiff_regularFactor V k).continuous.continuousAt (x := 0)
  have he := (hAc.eventually_ne hA).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have ht : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (finrank ℝ V - 1) * deriv (hankelQuotient V k) r)
      (𝓝[>] 0) (𝓝 (2 * I / (π * regularFactor V k 0 ^ 2))) := by
    refine (tendsto_const_nhds.div (tendsto_const_nhds.mul
      ((hAc.tendsto.mono_left nhdsWithin_le_nhds).pow 2))
        (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (pow_ne_zero 2 hA))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, he] with r hr hne
    rw [Pi.div_apply, (hasDerivAt_hankelQuotient (by omega) hk hr hne).deriv,
      mul_div_cancel₀ _ (pow_ne_zero _ (ofReal_ne_zero.2 (ne_of_gt hr)))]
  refine ⟨?_, ht⟩
  have hf : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      HasDerivAt (hankelQuotient V k) (deriv (hankelQuotient V k) r) r := by
    filter_upwards [self_mem_nhdsWithin, he] with r hr hne
    exact (hasDerivAt_hankelQuotient (by omega) hk hr hne).differentiableAt.hasDerivAt
  have hzero := (ofRealCLM.continuous.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul ht
  have hlim := tendsto_pow_smul_nhdsGT_zero_of_hasDerivAt
    (n := finrank ℝ V - 1) (by omega) hf (by
      simpa only [real_smul, ofReal_pow, ofReal_mul, pow_succ', mul_assoc, ofRealCLM_apply,
        ofReal_zero, zero_mul] using hzero)
  simpa only [real_smul, ofReal_pow] using hlim

private noncomputable def sourceProfile (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (k r : ℝ) : ℂ :=
  I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) *
    (regularFactor V k r * hankelQuotient V k r)

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private theorem source_flux (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (hk : 0 < k) :
    I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) *
      (regularFactor V k 0 * (2 * I / (π * regularFactor V k 0 ^ 2))) =
      -(((volume : Measure V).toSphere.real univ : ℂ)⁻¹) := by
  rcases (finrank ℝ V).eq_zero_or_pos with hd | hd
  · simp [regularFactor_zero, measureReal_def, hd, Real.Gamma_zero]
  have hΓ := Real.Gamma_pos_of_pos (half_pos (Nat.cast_pos (α := ℝ) |>.2 hd))
  have hp : π ^ ((finrank ℝ V : ℝ) / 2) = π ^ besselIndex V * π := by
    rw [← Real.rpow_add_one Real.pi_ne_zero, besselIndex_def]
    congr 1
    ring
  rw [measureReal_def, toSphere_volume_apply_univ,
    ENNReal.toReal_ofReal (div_nonneg (by positivity) hΓ.le), hp,
    regularFactor_zero, div_mul_eq_div_div, Real.div_rpow (by positivity) Real.pi_pos.le]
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
  have hne := regularFactor_zero_ne (V := V) (by omega) hk
  filter_upwards [self_mem_nhdsWithin, hAt.eventually_ne hne] with r hr hne'
  have hdQ := (hasDerivAt_hankelQuotient (by omega) hk hr hne').differentiableAt.hasDerivAt
  have hder := (((hA r).hasDerivAt.mul hdQ).const_mul c).deriv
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
  -- Near the source, `J_ν(kr)` has no zeros on the punctured interval, so we can use
  -- the profile `c A Q` for both the kernel and its derivative.
  have he : ∀ᶠ x in 𝓝[≠] (0 : V), helmholtzKernel V k x = sourceProfile V k ‖x‖ ∧
      HasFDerivAt (helmholtzKernel V k)
        ((‖x‖⁻¹ • innerSL ℝ x).smulRight (deriv (sourceProfile V k) ‖x‖)) x := by
    have hA := regularFactor_zero_ne (V := V) (by omega) hk
    have hc : Continuous (fun x : V ↦ regularFactor V k ‖x‖) :=
      (contDiff_regularFactor V k).continuous.comp continuous_norm
    have hn := (hc.continuousAt (x := 0)).eventually_ne (by simpa using hA :
      regularFactor V k ‖(0 : V)‖ ≠ 0)
    filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with x hx hne
    have hQ := hasDerivAt_hankelQuotient (by omega) hk (norm_pos_iff.2 hx) hne
    have hp : DifferentiableAt ℝ (sourceProfile V k) ‖x‖ :=
      (((contDiff_regularFactor V k).differentiable one_ne_zero _).mul
        hQ.differentiableAt).const_mul _
    have heq : helmholtzKernel V k =ᶠ[𝓝 x] sourceProfile V k ∘ norm := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx, hc.continuousAt.eventually_ne hne]
        with y hy hy'
      have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
      have hpow : ((‖y‖ ^ besselIndex V : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
      rw [helmholtzKernel_of_ne_zero k hy, div_mul_eq_div_div, Real.div_rpow (by positivity) hr.le,
        ofReal_div, Function.comp_apply, sourceProfile, hankelQuotient,
        besselJ_eq_mul_regularFactor V hk.le hr.le]
      field_simp
    refine ⟨heq.self_of_nhds, ((hp.hasDerivAt.hasFDerivAt.comp x
      (hasFDerivAt_norm_of_ne hx)).congr_fderiv ?_).congr_of_eventuallyEq heq⟩
    ext v
    simp [mul_assoc]
  have ht := (hf.comp (tendsto_norm_nhdsNE_zero (E := V))).congr'
    (he.mono fun x hx ↦ congrArg ((‖x‖ : ℂ) ^ (finrank ℝ V - 1) * ·) hx.1.symm)
  refine ⟨ht, (hf'.comp tendsto_norm_nhdsNE_zero).congr' ?_, ?_, ?_⟩
  · filter_upwards [he, self_mem_nhdsWithin] with x hx hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    simp [hx.2.fderiv, hpos.ne']
    field_simp
  · have hc := (contDiffOn_helmholtzKernel (V := V) (n := 1) hk).continuousOn
    apply hc.locallyIntegrable_of_isBoundedUnder_norm_rpow_mul_norm
      (s := ((finrank ℝ V - 1 : ℕ) : ℝ)) (by gcongr; omega)
    simpa using ht.norm.isBoundedUnder_le
  · have hc : ContinuousOn (fderiv ℝ (helmholtzKernel V k)) {0}ᶜ := fun x hx ↦
      ((contDiffAt_helmholtzKernel (n := 1) hk hx).continuousAt_fderiv
        one_ne_zero).continuousWithinAt
    apply hc.locallyIntegrable_of_isBoundedUnder_norm_rpow_mul_norm
      (s := ((finrank ℝ V - 1 : ℕ) : ℝ)) (by gcongr; omega)
    refine ((hf'.comp (tendsto_norm_nhdsNE_zero (E := V))).norm.congr' ?_).isBoundedUnder_le
    filter_upwards [he, self_mem_nhdsWithin] with x hx hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    simp [hx.2.fderiv, ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm,
      hpos.ne']

end TauCeti
