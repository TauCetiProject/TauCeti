/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.ODE.Jacobi.Determinant
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Sturm

/-!
# Ricci comparison for Jacobi determinants

A lower bound on the curvature trace bounds the determinant root of a positive-dimensional
Jacobi operator above by the constant-curvature model sine, provided the operator starts at zero
with identity velocity and is nonsingular on the open comparison interval. The estimate includes
the right endpoint. Positive curvature also bounds the interval length by `π / √κ`
(`TauCeti.le_pi_div_sqrt_of_jacobi`). The initial right derivative is established in
`TauCeti.Analysis.Calculus.FDeriv.Det.NormDet`.
The ratio of the determinant to the model sine raised to the dimension is antitone on
`Ioc 0 b` for a Jacobi operator nonsingular on `Ioo 0 b`, under the additional assumption
`b ≤ π / √κ` when `κ > 0`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 11.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private def jacobiRoot (J : ℝ → F →L[ℝ] F) (r : ℝ) : ℝ :=
  (J r).toLinearMap.normDet ^ (1 / (Module.finrank ℝ F : ℝ))

/-- Regularity and the differential inequality for the root of the Jacobi determinant. -/
private theorem normDet_rpow_properties_of_jacobi
    {J V K : ℝ → F →L[ℝ] F} {b κ : ℝ}
    (hm : 0 < Module.finrank ℝ F)
    (hJ : ∀ r ∈ Icc 0 b, HasDerivWithinAt J (V r) (Icc 0 b) r)
    (hVc : ContinuousOn V (Icc 0 b))
    (hV : ∀ r ∈ Ioo 0 b, HasDerivWithinAt V (-((K r).comp (J r))) (Icc 0 b) r)
    (hK : ∀ r ∈ Ioo 0 b, LinearMap.IsSymmetric (K r).toLinearMap)
    (hzero : J 0 = 0) (hi : ∀ r ∈ Ioo 0 b, (J r).IsInvertible)
    (hRic : ∀ r ∈ Ioo 0 b,
      (Module.finrank ℝ F : ℝ) * κ ≤ LinearMap.trace ℝ F (K r).toLinearMap) :
    ContinuousOn (jacobiRoot J) (Icc 0 b) ∧ jacobiRoot J 0 = 0 ∧
      (∀ r ∈ Ioo 0 b, DifferentiableAt ℝ (jacobiRoot J) r) ∧
      (∀ r ∈ Ioo 0 b, DifferentiableAt ℝ (deriv (jacobiRoot J)) r) ∧
      (∀ r ∈ Ioo 0 b, deriv (deriv (jacobiRoot J)) r ≤ -κ * jacobiRoot J r) := by
  have hJa (r : ℝ) (hr : r ∈ Ioo 0 b) : HasDerivAt J (V r) r :=
    (hJ r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun r hr ↦
      (ContinuousLinearMap.continuous_normDet.continuousAt.comp_continuousWithinAt
        (hJ r hr).continuousWithinAt).rpow_const (Or.inr (by positivity))
  · simp [jacobiRoot, hzero, LinearMap.normDet_zero, hm.ne']
  · exact fun r hr ↦ (hJa r hr).differentiableAt.normDet_rpow (hi r hr)
  · intro r hr
    exact differentiableAt_deriv_normDet_rpow
      (by filter_upwards [Ioo_mem_nhds hr.1 hr.2] with q hq using hJa q hq)
      ((hV r hr).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).differentiableAt (hi r hr)
  · intro r hr
    exact deriv2_normDet_rpow_le_of_jacobi hm hJ hVc (by simpa only [interior_Icc] using hV)
      (by simpa only [interior_Icc] using hK)
      (convex_Icc 0 b) ⟨le_rfl, (hr.1.trans hr.2).le⟩ (by simp [hzero])
      (by simpa only [interior_Icc] using hr) (hi r hr)
      (by simpa only [mul_neg, neg_mul, neg_neg] using hRic r hr)

/-- A lower curvature-trace bound gives upper comparison for the genuine Jacobi determinant
root. Endpoint jets are taken within the interval, and symmetry and nonsingularity are
only needed in the open comparison interval. -/
private theorem normDet_rpow_le_curvatureSine_of_jacobi_of_le_pi
    {J V K : ℝ → F →L[ℝ] F} {b t κ : ℝ}
    (hm : 0 < Module.finrank ℝ F)
    (hJ : ∀ r ∈ Icc 0 b, HasDerivWithinAt J (V r) (Icc 0 b) r)
    (hVc : ContinuousOn V (Icc 0 b))
    (hV : ∀ r ∈ Ioo 0 b, HasDerivWithinAt V (-((K r).comp (J r))) (Icc 0 b) r)
    (hK : ∀ r ∈ Ioo 0 b, LinearMap.IsSymmetric (K r).toLinearMap)
    (hzero : J 0 = 0) (hvel : V 0 = ContinuousLinearMap.id ℝ F)
    (hi : ∀ r ∈ Ioo 0 b, (J r).IsInvertible)
    (hRic : ∀ r ∈ Ioo 0 b,
      (Module.finrank ℝ F : ℝ) * κ ≤ LinearMap.trace ℝ F (K r).toLinearMap)
    (hb : 0 < κ → b ≤ Real.pi / Real.sqrt κ) (ht : t ∈ Icc 0 b) :
    (J t).toLinearMap.normDet ^ (1 / (Module.finrank ℝ F : ℝ)) ≤ curvatureSine κ t := by
  by_cases hb0 : 0 < b
  swap
  · have ht0 : t = 0 := by linarith [ht.1, ht.2]
    simp only [ht0, hzero, ContinuousLinearMap.toLinearMap_zero, LinearMap.normDet_zero,
      zero_pow hm.ne', Real.zero_rpow (by positivity : (1 / (Module.finrank ℝ F : ℝ)) ≠ 0),
      curvatureSine_zero_right, le_refl]
  obtain ⟨hc, hf0, hd, hdd, hbound⟩ :=
    normDet_rpow_properties_of_jacobi hm hJ hVc hV hK hzero hi hRic
  have h0 : 0 ∈ Icc 0 b := ⟨le_rfl, hb0.le⟩
  have hfa := hasDerivWithinAt_normDet_rpow_zero hm hzero (by
    simpa only [hvel] using (hJ 0 h0).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hb0))
  have hcomp := mul_curvatureSine_le_of_hasDerivAt (f := fun r ↦ -jacobiRoot J r)
    (f' := fun r ↦ -deriv (jacobiRoot J) r) (f'' := fun r ↦ -deriv (deriv (jacobiRoot J)) r)
    hb hc.neg (by simp only [hf0, neg_zero])
    (hfa.mono Icc_subset_Ici_self).neg
    (fun r hr ↦ (hd r hr).hasDerivAt.neg)
    (fun r hr ↦ (hdd r hr).hasDerivAt.neg)
    (fun r hr ↦ by have := hbound r hr; nlinarith) ht
  simpa only [neg_mul, one_mul, neg_le_neg_iff, jacobiRoot] using hcomp

/-- A positive lower curvature-trace bound forces a nonsingular Jacobi interval to end no
later than the first model zero. Positive dimension is necessary for this conjugate-radius bound. -/
theorem le_pi_div_sqrt_of_jacobi
    {J V K : ℝ → F →L[ℝ] F} {b κ : ℝ}
    (hm : 0 < Module.finrank ℝ F)
    (hJ : ∀ r ∈ Icc 0 b, HasDerivWithinAt J (V r) (Icc 0 b) r)
    (hVc : ContinuousOn V (Icc 0 b))
    (hV : ∀ r ∈ Ioo 0 b, HasDerivWithinAt V (-((K r).comp (J r))) (Icc 0 b) r)
    (hK : ∀ r ∈ Ioo 0 b, LinearMap.IsSymmetric (K r).toLinearMap)
    (hzero : J 0 = 0) (hvel : V 0 = ContinuousLinearMap.id ℝ F)
    (hi : ∀ r ∈ Ioo 0 b, (J r).IsInvertible)
    (hRic : ∀ r ∈ Ioo 0 b,
      (Module.finrank ℝ F : ℝ) * κ ≤ LinearMap.trace ℝ F (K r).toLinearMap)
    (hκ : 0 < κ) : b ≤ Real.pi / Real.sqrt κ := by
  by_contra! hb
  have hc : 0 < Real.pi / Real.sqrt κ := div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ)
  have hcomp := normDet_rpow_le_curvatureSine_of_jacobi_of_le_pi hm
    (fun r hr ↦ (hJ r ⟨hr.1, hr.2.trans hb.le⟩).mono (Icc_subset_Icc_right hb.le))
    (hVc.mono (Icc_subset_Icc_right hb.le))
    (fun r hr ↦ (hV r ⟨hr.1, hr.2.trans hb⟩).mono (Icc_subset_Icc_right hb.le))
    (fun r hr ↦ hK r ⟨hr.1, hr.2.trans hb⟩) hzero hvel
    (fun r hr ↦ hi r ⟨hr.1, hr.2.trans hb⟩)
    (fun r hr ↦ hRic r ⟨hr.1, hr.2.trans hb⟩)
    (fun _ ↦ le_rfl) (right_mem_Icc.mpr hc.le)
  rw [curvatureSine_pi_div_sqrt] at hcomp
  exact (not_le_of_gt (Real.rpow_pos_of_pos (hi _ ⟨hc, hb⟩).normDet_pos _)) hcomp

/-- A lower curvature-trace bound gives upper comparison for the genuine Jacobi determinant
root. Nonsingularity implies the model radius restriction rather than requiring it as input. -/
theorem normDet_rpow_le_curvatureSine_of_jacobi
    {J V K : ℝ → F →L[ℝ] F} {b t κ : ℝ}
    (hm : 0 < Module.finrank ℝ F)
    (hJ : ∀ r ∈ Icc 0 b, HasDerivWithinAt J (V r) (Icc 0 b) r)
    (hVc : ContinuousOn V (Icc 0 b))
    (hV : ∀ r ∈ Ioo 0 b, HasDerivWithinAt V (-((K r).comp (J r))) (Icc 0 b) r)
    (hK : ∀ r ∈ Ioo 0 b, LinearMap.IsSymmetric (K r).toLinearMap)
    (hzero : J 0 = 0) (hvel : V 0 = ContinuousLinearMap.id ℝ F)
    (hi : ∀ r ∈ Ioo 0 b, (J r).IsInvertible)
    (hRic : ∀ r ∈ Ioo 0 b,
      (Module.finrank ℝ F : ℝ) * κ ≤ LinearMap.trace ℝ F (K r).toLinearMap)
    (ht : t ∈ Icc 0 b) :
    (J t).toLinearMap.normDet ^ (1 / (Module.finrank ℝ F : ℝ)) ≤ curvatureSine κ t :=
  normDet_rpow_le_curvatureSine_of_jacobi_of_le_pi hm hJ hVc hV hK hzero hvel hi hRic
    (le_pi_div_sqrt_of_jacobi hm hJ hVc hV hK hzero hvel hi hRic) ht

/-- The Jacobi determinant is bounded by the model polar density. This also includes
zero-dimensional operators, whose norm determinant and model density are both one. -/
theorem normDet_le_curvatureSine_pow_of_jacobi
    {J V K : ℝ → F →L[ℝ] F} {b t κ : ℝ}
    (hJ : ∀ r ∈ Icc 0 b, HasDerivWithinAt J (V r) (Icc 0 b) r)
    (hVc : ContinuousOn V (Icc 0 b))
    (hV : ∀ r ∈ Ioo 0 b, HasDerivWithinAt V (-((K r).comp (J r))) (Icc 0 b) r)
    (hK : ∀ r ∈ Ioo 0 b, LinearMap.IsSymmetric (K r).toLinearMap)
    (hzero : J 0 = 0) (hvel : V 0 = ContinuousLinearMap.id ℝ F)
    (hi : ∀ r ∈ Ioo 0 b, (J r).IsInvertible)
    (hRic : ∀ r ∈ Ioo 0 b,
      (Module.finrank ℝ F : ℝ) * κ ≤ LinearMap.trace ℝ F (K r).toLinearMap)
    (ht : t ∈ Icc 0 b) :
    (J t).toLinearMap.normDet ≤ curvatureSine κ t ^ Module.finrank ℝ F := by
  by_cases hm : 0 < Module.finrank ℝ F
  · have hroot := normDet_rpow_le_curvatureSine_of_jacobi
      hm hJ hVc hV hK hzero hvel hi hRic ht
    have hpow := pow_le_pow_left₀
      (Real.rpow_nonneg (J t).toLinearMap.normDet_nonneg _) hroot (Module.finrank ℝ F)
    rwa [one_div, Real.rpow_inv_natCast_pow (J t).toLinearMap.normDet_nonneg hm.ne'] at hpow
  · have hdim : Module.finrank ℝ F = 0 := Nat.eq_zero_of_not_pos hm
    have : Subsingleton F := Module.finrank_zero_iff.mp hdim
    simp only [LinearMap.normDet_of_subsingleton, hdim, pow_zero, le_refl]

/-- Under a lower curvature trace bound, the ratio of the Jacobi determinant to the
model polar density is antitone on `Ioc 0 b` when the Jacobi operator is nonsingular on
`Ioo 0 b` and `b ≤ π / √κ` if `κ > 0`. If the right endpoint is the first positive
model zero, the quotient there is zero in positive dimension by the convention for
division in `ℝ`. -/
theorem antitoneOn_normDet_div_curvatureSine_pow_of_jacobi
    {J V K : ℝ → F →L[ℝ] F} {b κ : ℝ}
    (hJ : ∀ r ∈ Icc 0 b, HasDerivWithinAt J (V r) (Icc 0 b) r)
    (hVc : ContinuousOn V (Icc 0 b))
    (hV : ∀ r ∈ Ioo 0 b, HasDerivWithinAt V (-((K r).comp (J r))) (Icc 0 b) r)
    (hK : ∀ r ∈ Ioo 0 b, LinearMap.IsSymmetric (K r).toLinearMap)
    (hzero : J 0 = 0) (hi : ∀ r ∈ Ioo 0 b, (J r).IsInvertible)
    (hRic : ∀ r ∈ Ioo 0 b,
      (Module.finrank ℝ F : ℝ) * κ ≤ LinearMap.trace ℝ F (K r).toLinearMap)
    (hb : 0 < κ → b ≤ Real.pi / Real.sqrt κ) :
    AntitoneOn (fun r ↦ (J r).toLinearMap.normDet /
      curvatureSine κ r ^ Module.finrank ℝ F) (Ioc 0 b) := by
  intro s hs t ht hst
  by_cases hm : 0 < Module.finrank ℝ F
  swap
  · have hdim := Nat.eq_zero_of_not_pos hm
    have : Subsingleton F := Module.finrank_zero_iff.mp hdim
    simp only [LinearMap.normDet_of_subsingleton, hdim, pow_zero, div_one, le_refl]
  by_cases hend : 0 < κ ∧ t = Real.pi / Real.sqrt κ
  · dsimp only
    rw [hend.2, curvatureSine_pi_div_sqrt, zero_pow hm.ne', div_zero]
    exact div_nonneg (J s).toLinearMap.normDet_nonneg
      (pow_nonneg (curvatureSine_nonneg hs.1.le fun hk ↦ hs.2.trans (hb hk)) _)
  have htpos : 0 < curvatureSine κ t := curvatureSine_pos ht.1 fun hk ↦
    lt_of_le_of_ne (ht.2.trans (hb hk)) fun he ↦ hend ⟨hk, he⟩
  have hb0 := hs.1.trans_le hs.2
  obtain ⟨hc, hf0, hd, hdd, hbound⟩ :=
    normDet_rpow_properties_of_jacobi hm hJ hVc hV hK hzero hi hRic
  have hlim : Tendsto (fun r ↦ -jacobiRoot J r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [nhdsWithin_Ioo_eq_nhdsGT hb0, hf0, neg_zero] using
      ((hc 0 ⟨le_rfl, hb0.le⟩).mono Ioo_subset_Icc_self).tendsto.neg
  have hmono := monotoneOn_div_curvatureSine (κ := κ) hb hlim
    (fun r hr ↦ (hd r hr).hasDerivAt.neg) (fun r hr ↦ (hdd r hr).hasDerivAt.neg)
    (fun r hr ↦ by have := hbound r hr; nlinarith)
  have hratio : jacobiRoot J t / curvatureSine κ t ≤ jacobiRoot J s / curvatureSine κ s := by
    rcases eq_or_lt_of_le hst with rfl | hst'
    · exact le_rfl
    have hcl : t ∈ closure (Ioo s b) := by
      rw [closure_Ioo (hst'.trans_le ht.2).ne]
      exact ⟨hst'.le, ht.2⟩
    have hsub : Ioo s b ⊆ Icc 0 b := fun _ hr ↦ ⟨hs.1.le.trans hr.1.le, hr.2.le⟩
    have hcont : ContinuousWithinAt (fun r ↦ jacobiRoot J r / curvatureSine κ r) (Ioo s b) t :=
      ((hc t ⟨ht.1.le, ht.2⟩).mono hsub).div
        (contDiff_curvatureSine κ).continuous.continuousWithinAt htpos.ne'
    apply ContinuousWithinAt.closure_le hcl hcont continuousWithinAt_const
    intro r hr
    simpa only [neg_div, neg_le_neg_iff] using
      hmono ⟨hs.1, hst'.trans_le ht.2⟩ ⟨hs.1.trans hr.1, hr.2⟩ hr.1.le
  have hnonneg : 0 ≤ jacobiRoot J t / curvatureSine κ t :=
    div_nonneg (Real.rpow_nonneg (J t).toLinearMap.normDet_nonneg _) htpos.le
  have hpow := pow_le_pow_left₀ hnonneg hratio (Module.finrank ℝ F)
  have hf_pow (r : ℝ) : jacobiRoot J r ^ Module.finrank ℝ F = (J r).toLinearMap.normDet := by
    simpa only [jacobiRoot, one_div] using Real.rpow_inv_natCast_pow
      (J r).toLinearMap.normDet_nonneg hm.ne'
  rwa [div_pow, div_pow, hf_pow, hf_pow] at hpow

end TauCeti
