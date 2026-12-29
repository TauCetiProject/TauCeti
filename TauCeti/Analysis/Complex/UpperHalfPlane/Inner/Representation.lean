/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct
public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Meromorphic
import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct.BoundaryDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct.Division
import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct.Meromorphic
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.VanishingBoundary
import TauCeti.Analysis.Meromorphic.Identity

/-!
# The representation of meromorphic inner functions

Let `θ` be a meromorphic inner function of the upper half-plane `ℂ₊`, and let `(aᵢ)` be its zeros in
`ℂ₊`, counted with multiplicity: each `z` in `ℂ₊` is `aᵢ` for exactly `ord_z θ` indices `i`. Such a
family exists by `TauCeti.exists_analyticOrderAt_eq_encard`, for the set
`UpperHalfPlane.upperHalfPlaneSet`. Then

* `∑ Im aᵢ / (1 + |aᵢ|²) < ∞`, for every inner function
  (`TauCeti.IsUpperHalfPlaneInner.summable_im_div_of_encard_le_analyticOrderAt`), and `|aᵢ| → ∞`
  (`TauCeti.IsMeromorphicInner.tendsto_cofinite_cocompact_of_encard_le_analyticOrderAt`);
* `θ(z) = α e^{icz} B(z)` with `|α| = 1`, `c ≥ 0` and `B` the Blaschke product of the `aᵢ`
  (`TauCeti.IsMeromorphicInner.exists_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct`);
* `|θ'(x)| = c + ∑ 2 Im aᵢ / |x - aᵢ|²` at every real `x` at which `θ` is differentiable
  (`TauCeti.hasSum_norm_deriv_sub_of_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct`).

The values of `θ` off `ℂ₊` are arbitrary in general. If `θ` is in meromorphic normal form on `ℂ`,
the representation holds at every point that is not one of the poles `conj aᵢ` of `θ`, and the
formula for `|θ'|` holds at every real point. This is the following theorem of the namespace
`TauCeti.IsUpperHalfPlaneInner`:
`exists_eq_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct_of_meromorphicNFOn`.

For the proof, `θ = B φ` with `φ` holomorphic, zero-free and bounded by `1` on `ℂ₊`
(`DifferentiableOn.exists_eqOn_upperHalfPlaneBlaschkeProduct_smul`). At each real point the
meromorphic extension of `θ` in normal form and `B` are continuous with modulus `1`, so `|φ| → 1`
there, and `φ = α e^{icz}` (`DifferentiableOn.exists_eqOn_const_mul_cexp_of_tendsto_norm`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022).
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

namespace TauCeti

variable {ι : Type*} {a : ι → ℂ} {θ : ℂ → ℂ}

namespace IsUpperHalfPlaneInner

/-- **The Blaschke condition for the zeros of an inner function**: if the `aᵢ` are zeros of `θ` in
`ℂ₊`, repeated at most according to multiplicity, then `∑ Im aᵢ / (1 + |aᵢ|²) < ∞`. -/
theorem summable_im_div_of_encard_le_analyticOrderAt (hθ : IsUpperHalfPlaneInner θ)
    (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → {i | a i = z}.encard ≤ analyticOrderAt θ z) :
    Summable fun i ↦ (a i).im / (1 + ‖a i‖ ^ 2) :=
  hθ.differentiableOn.summable_im_div_of_encard_le_analyticOrderAt (fun _ ↦ hθ.norm_le_one)
    hθ.exists_ne_zero ha hord

end IsUpperHalfPlaneInner

namespace IsMeromorphicInner

/-- **The representation of meromorphic inner functions**: on the upper half-plane
`θ(z) = α e^{icz} B(z)` with `|α| = 1`, `c ≥ 0`, and `B` the Blaschke product of the zeros of `θ`,
counted with multiplicity. -/
theorem exists_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct (hθ : IsMeromorphicInner θ)
    (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → analyticOrderAt θ z = {i | a i = z}.encard) :
    ∃ (α : ℂ) (c : ℝ), ‖α‖ = 1 ∧ 0 ≤ c ∧
      EqOn θ (fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z)
        upperHalfPlaneSet := by
  have hin := hθ.isUpperHalfPlaneInner
  have hord' (z : ℂ) (hz : 0 < z.im) := (hord z hz).ge
  have hs := hin.summable_im_div_of_encard_le_analyticOrderAt ha hord'
  obtain ⟨φ, hφd, hφ1, hφ, hφ0⟩ :=
    hin.differentiableOn.exists_eqOn_upperHalfPlaneBlaschkeProduct_smul (fun _ ↦ hin.norm_le_one)
      hin.exists_ne_zero ha hord'
  obtain ⟨Θ, ⟨hΘ, hθΘ⟩, -⟩ := hθ.existsUnique_meromorphicNFOn
  have hΘin := hθΘ.isUpperHalfPlaneInner_iff.1 hin
  obtain ⟨α, c, hα, hc, h⟩ := hφd.exists_eqOn_const_mul_cexp_of_tendsto_norm
    (fun z hz ↦ hφ0 z hz (hord z hz)) hφ1 fun x ↦ by
      have hB : ContinuousAt (upperHalfPlaneBlaschkeProduct a) x :=
        ((differentiableOn_upperHalfPlaneBlaschkeProduct ha hs).differentiableAt
          (isClosed_closure.isOpen_compl.mem_nhds
            (hθ.ofReal_notMem_closure_range_conj_of_encard_le_analyticOrderAt ha hord'
              x))).continuousAt
      have hB1 : ‖upperHalfPlaneBlaschkeProduct a x‖ = 1 :=
        norm_upperHalfPlaneBlaschkeProduct_ofReal ha x
      have hB0 : upperHalfPlaneBlaschkeProduct a x ≠ 0 := norm_ne_zero_iff.1 (by simp [hB1])
      have hlim : Tendsto (fun z ↦ ‖Θ z‖ / ‖upperHalfPlaneBlaschkeProduct a z‖)
          (𝓝[upperHalfPlaneSet] x) (𝓝 1) := by
        have h := ((hΘin.analyticAt_of_meromorphicNFOn hΘ (z := x) (by simp)).continuousAt.norm.div
          hB.norm (by simp [hB1])).tendsto
        rw [Pi.div_apply, hΘin.norm_ofReal_eq_one hΘ, hB1, div_one] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hB.eventually_ne hB0)] with z hz hz0
      rw [← hθΘ hz, hφ hz, norm_smul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hz0)]
  refine ⟨α, c, hα, hc, fun z hz ↦ ?_⟩
  rw [hφ hz]
  dsimp only
  rw [h hz, smul_eq_mul, mul_comm]

end IsMeromorphicInner

namespace IsUpperHalfPlaneInner

/-- **The representation of a meromorphic inner function in normal form.** Let `θ` be inner and in
meromorphic normal form on `ℂ`, with zeros `aᵢ` in `ℂ₊` counted with multiplicity and Blaschke
product `B`. Then there are `α` with `|α| = 1` and `c ≥ 0` such that `θ(z) = α e^{icz} B(z)` at
every `z` that is not a pole `conj aᵢ`, and `|θ'(x)| = c + ∑ 2 Im aᵢ / |x - aᵢ|²` at every real
`x`. -/
theorem exists_eq_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct_of_meromorphicNFOn
    (hθ : IsUpperHalfPlaneInner θ) (hm : MeromorphicNFOn θ univ)
    (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → analyticOrderAt θ z = {i | a i = z}.encard) :
    ∃ (α : ℂ) (c : ℝ), ‖α‖ = 1 ∧ 0 ≤ c ∧
      (∀ z : ℂ, (∀ i, z ≠ conj (a i)) →
        θ z = α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z) ∧
      ∀ x : ℝ, HasSum (fun i ↦ 2 * (a i).im / ‖(x : ℂ) - a i‖ ^ 2) (‖deriv θ x‖ - c) := by
  have hθ' := hθ.isMeromorphicInner (meromorphicOn_univ.1 hm.meromorphicOn)
  have hord' (z : ℂ) (hz : 0 < z.im) := (hord z hz).ge
  have hs := hθ.summable_im_div_of_encard_le_analyticOrderAt ha hord'
  have hcl := hθ'.isClosed_range_conj_of_encard_le_analyticOrderAt ha hord'
  obtain ⟨α, c, hα, hc, hrep⟩ :=
    hθ'.exists_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct ha hord
  refine ⟨α, c, hα, hc, fun z hz ↦ ?_, fun x ↦
    hasSum_norm_deriv_sub_of_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct ha hs hα hc hrep
    (hθ'.ofReal_notMem_closure_range_conj_of_encard_le_analyticOrderAt ha hord' x)
    (hθ.analyticAt_of_meromorphicNFOn hm (by simp)).differentiableAt⟩
  -- both sides are meromorphic on `ℂ`, and the right side is analytic at `z`
  have hR : Meromorphic fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z :=
    Meromorphic.fun_mul (fun z ↦ AnalyticAt.meromorphicAt (by fun_prop))
      (meromorphic_upperHalfPlaneBlaschkeProduct ha hs
        (hθ'.tendsto_cofinite_cocompact_of_encard_le_analyticOrderAt ha hord'))
  have hz' : z ∉ closure (range fun i ↦ conj (a i)) := by
    rw [hcl.closure_eq]
    exact fun ⟨i, hi⟩ ↦ hz i hi.symm
  have hB := (differentiableOn_upperHalfPlaneBlaschkeProduct ha hs).analyticAt
    (isClosed_closure.isOpen_compl.mem_nhds hz')
  have hRz : AnalyticAt ℂ (fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z) z := by
    fun_prop
  exact (((hm (mem_univ z)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hRz.meromorphicNFAt).1
    (hm.meromorphicOn.eventuallyEq_of_isPreconnected (meromorphicOn_univ.2 hR) isPreconnected_univ
      (mem_univ I) (mem_univ z) (nhdsWithin_le_nhds (hrep.eventuallyEq_of_mem
        (isOpen_upperHalfPlaneSet.mem_nhds (by simp)))))).eq_of_nhds

end IsUpperHalfPlaneInner

end TauCeti
