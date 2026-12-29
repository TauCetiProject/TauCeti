/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct
public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Meromorphic
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct.Division
import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Blaschke
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.VanishingBoundary
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# The representation of meromorphic inner functions

Let `θ` be a meromorphic inner function of the upper half-plane `ℂ₊`, and let `(aᵢ)` be its zeros in
`ℂ₊`, counted with multiplicity: each `z` in `ℂ₊` is `aᵢ` for exactly `ord_z θ` indices `i`. Such a
family exists for every inner function
(`TauCeti.IsUpperHalfPlaneInner.exists_encard_eq_analyticOrderAt`). Then

* `∑ Im aᵢ / (1 + |aᵢ|²) < ∞` (`TauCeti.IsUpperHalfPlaneInner.summable_im_div`, for every inner
  function), and `|aᵢ| → ∞` (`TauCeti.IsMeromorphicInner.tendsto_cofinite_cocompact`);
* `θ(z) = α e^{icz} B(z)` with `|α| = 1`, `c ≥ 0` and `B` the Blaschke product of the `aᵢ`
  (`TauCeti.IsMeromorphicInner.exists_eqOn_const_mul_cexp_mul_blaschkeProduct`);
* `|θ'(x)| = c + ∑ 2 Im aᵢ / |x - aᵢ|²` at every real `x`
  (`TauCeti.hasSum_norm_deriv_ofReal_sub`).

If `θ` is in meromorphic normal form on `ℂ`, the representation holds at every point that is not one
of the poles `conj aᵢ` of `θ`, and the formula for `|θ'|` holds at every real point
(`TauCeti.IsUpperHalfPlaneInner.exists_representation`).

For the proof, `θ = B φ` with `φ` holomorphic, zero-free and bounded by `1` on `ℂ₊`
(`TauCeti.exists_eqOn_upperHalfPlaneBlaschkeProduct_mul`). At each real point `θ` and `B` are
continuous with modulus `1`, so `|φ| → 1` there, and `φ = α e^{icz}`
(`DifferentiableOn.exists_eqOn_const_mul_cexp_of_tendsto_norm`).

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

/-- An inner function vanishes to finite order at each point of the upper half-plane. -/
theorem analyticOrderAt_ne_top (hθ : IsUpperHalfPlaneInner θ) {z : ℂ} (hz : 0 < z.im) :
    analyticOrderAt θ z ≠ ⊤ :=
  analyticOrderAt_ne_top_of_differentiableOn_upperHalfPlaneSet hθ.differentiableOn
    hθ.exists_ne_zero hz

/-- **The zeros of an inner function with multiplicity**: there is a family `(aᵢ)` of points of
`ℂ₊` in which each `z` in `ℂ₊` occurs exactly `ord_z θ` times. -/
theorem exists_encard_eq_analyticOrderAt (hθ : IsUpperHalfPlaneInner θ) :
    ∃ (ι : Type) (a : ι → ℂ), (∀ i, 0 < (a i).im) ∧
      ∀ z : ℂ, 0 < z.im → analyticOrderAt θ z = {i | a i = z}.encard := by
  refine ⟨Σ z : {z : ℂ // 0 < z.im}, Fin (analyticOrderNatAt θ z), fun i ↦ i.1,
    fun i ↦ i.1.property, fun z hz ↦ ?_⟩
  have h : {i : Σ z : {z : ℂ // 0 < z.im}, Fin (analyticOrderNatAt θ z) | (i.1 : ℂ) = z} =
      Sigma.mk (⟨z, hz⟩ : {z : ℂ // 0 < z.im}) '' univ := by
    ext ⟨⟨w, hw⟩, n⟩
    constructor
    · rintro rfl
      exact ⟨n, trivial, rfl⟩
    · rintro ⟨m, -, hm⟩
      exact congrArg (fun i ↦ (i.1 : ℂ)) hm.symm
  rw [h, sigma_mk_injective.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin,
    Nat.cast_analyticOrderNatAt (hθ.analyticOrderAt_ne_top hz)]

/-- **The Blaschke condition for the zeros of an inner function**:
`∑ Im aᵢ / (1 + |aᵢ|²) < ∞`. -/
theorem summable_im_div (hθ : IsUpperHalfPlaneInner θ) (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → analyticOrderAt θ z = {i | a i = z}.encard) :
    Summable fun i ↦ (a i).im / (1 + ‖a i‖ ^ 2) :=
  summable_im_div_of_encard_le_analyticOrderAt hθ.differentiableOn (fun _ ↦ hθ.norm_le_one)
    hθ.exists_ne_zero ha fun z hz ↦ (hord z hz).ge

end IsUpperHalfPlaneInner

namespace IsMeromorphicInner

variable (hθ : IsMeromorphicInner θ) (ha : ∀ i, 0 < (a i).im)
  (hord : ∀ z : ℂ, 0 < z.im → analyticOrderAt θ z = {i | a i = z}.encard)

include hθ ha hord

/-- **The zeros of a meromorphic inner function tend to infinity**, counted with multiplicity. -/
theorem tendsto_cofinite_cocompact : Tendsto a cofinite (cocompact ℂ) := by
  refine tendsto_cofinite_cocompact_iff.2 fun K hK ↦ ?_
  refine ((hθ.finite_zeros_inter hK).biUnion (t := fun z ↦ {i | a i = z}) fun z hz ↦ ?_).subset
    fun i hi ↦ ?_
  · rw [← encard_ne_top_iff, ← hord z hz.1.1]
    exact hθ.isUpperHalfPlaneInner.analyticOrderAt_ne_top hz.1.1
  · refine mem_biUnion (x := a i) ⟨⟨ha i, ?_⟩, hi⟩ rfl
    refine apply_eq_zero_of_analyticOrderAt_ne_zero ?_
    rw [hord _ (ha i), encard_ne_zero]
    exact ⟨i, rfl⟩

/-- The poles `conj aᵢ` of a meromorphic inner function with zeros `aᵢ` form a closed set. -/
theorem isClosed_range_conj : IsClosed (range fun i ↦ conj (a i)) :=
  isClosed_range_conj_of_tendsto_cofinite_cocompact (hθ.tendsto_cofinite_cocompact ha hord)

/-- Real points are off the closure of the poles of a meromorphic inner function. -/
theorem ofReal_notMem_closure_range_conj (x : ℝ) :
    (x : ℂ) ∉ closure (range fun i ↦ conj (a i)) :=
  ofReal_notMem_closure_range_conj_of_tendsto_cofinite_cocompact (fun i ↦ (ha i).ne')
    (hθ.tendsto_cofinite_cocompact ha hord) x

/-- **The representation of meromorphic inner functions**: on the upper half-plane
`θ(z) = α e^{icz} B(z)` with `|α| = 1`, `c ≥ 0`, and `B` the Blaschke product of the zeros of `θ`,
counted with multiplicity. -/
theorem exists_eqOn_const_mul_cexp_mul_blaschkeProduct :
    ∃ (α : ℂ) (c : ℝ), ‖α‖ = 1 ∧ 0 ≤ c ∧
      EqOn θ (fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z)
        upperHalfPlaneSet := by
  have hin := hθ.isUpperHalfPlaneInner
  have hs := hin.summable_im_div ha hord
  obtain ⟨φ, hφd, hφ1, hφ, hφ0⟩ := exists_eqOn_upperHalfPlaneBlaschkeProduct_mul
    hin.differentiableOn (fun _ ↦ hin.norm_le_one) hin.exists_ne_zero ha
    fun z hz ↦ (hord z hz).ge
  obtain ⟨Θ, ⟨hΘ, hθΘ⟩, -⟩ := hθ.existsUnique_meromorphicNFOn
  have hΘin := hθΘ.isUpperHalfPlaneInner_iff.1 hin
  obtain ⟨α, c, hα, hc, h⟩ := hφd.exists_eqOn_const_mul_cexp_of_tendsto_norm
    (fun z hz ↦ hφ0 z hz (hord z hz)) hφ1 fun x ↦ by
      have hB : ContinuousAt (upperHalfPlaneBlaschkeProduct a) x :=
        ((differentiableOn_upperHalfPlaneBlaschkeProduct ha hs).differentiableAt
          (isClosed_closure.isOpen_compl.mem_nhds
            (hθ.ofReal_notMem_closure_range_conj ha hord x))).continuousAt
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
      rw [← hθΘ hz, hφ hz, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hz0)]
  refine ⟨α, c, hα, hc, fun z hz ↦ ?_⟩
  rw [hφ hz]
  dsimp only
  rw [h hz, mul_comm]

end IsMeromorphicInner

/-- **The derivative of a meromorphic inner function on the real line.** Let
`θ(z) = α e^{icz} B(z)` on the upper half-plane with `|α| = 1`, `c ≥ 0` and `B` the Blaschke product
of points `aᵢ` satisfying the Blaschke condition. If `θ` is analytic at the real point `x` and the
`aᵢ` do not accumulate at `x`, then `|θ'(x)| = c + ∑ 2 Im aᵢ / |x - aᵢ|²`. -/
theorem hasSum_norm_deriv_ofReal_sub (ha : ∀ i, 0 < (a i).im)
    (hs : Summable fun i ↦ (a i).im / (1 + ‖a i‖ ^ 2)) {α : ℂ} {c : ℝ} (hα : ‖α‖ = 1) (hc : 0 ≤ c)
    (hrep : EqOn θ (fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z)
      upperHalfPlaneSet) {x : ℝ} (hx : (x : ℂ) ∉ closure (range fun i ↦ conj (a i)))
    (hθ : AnalyticAt ℂ θ x) :
    HasSum (fun i ↦ 2 * (a i).im / ‖(x : ℂ) - a i‖ ^ 2) (‖deriv θ x‖ - c) := by
  set B := upperHalfPlaneBlaschkeProduct a
  have hB : AnalyticAt ℂ B x := (differentiableOn_upperHalfPlaneBlaschkeProduct ha hs).analyticAt
    (isClosed_closure.isOpen_compl.mem_nhds hx)
  have hB1 : ‖B x‖ = 1 := norm_upperHalfPlaneBlaschkeProduct_ofReal ha x
  have hB0 : B x ≠ 0 := norm_ne_zero_iff.1 (by simp [hB1])
  have hα0 : α ≠ 0 := norm_ne_zero_iff.1 (by simp [hα])
  have hR : AnalyticAt ℂ (fun z ↦ α * cexp (I * c * z) * B z) x := by fun_prop
  -- both sides are analytic at `x`, and agree on the upper half-plane
  have heq : ∀ᶠ z in 𝓝 (x : ℂ), θ z = α * cexp (I * c * z) * B z := by
    refine (hθ.frequently_eq_iff_eventually_eq hR).1 ?_
    refine Frequently.filter_mono (f := 𝓝[upperHalfPlaneSet] (x : ℂ))
      (eventually_mem_nhdsWithin.mono fun z hz ↦ hrep hz).frequently
      (nhdsWithin_mono _ fun z (hz : 0 < z.im) h ↦ hz.ne' ?_)
    rw [mem_singleton_iff.1 h, ofReal_im]
  have hsum := hasSum_im_logDeriv_upperHalfPlaneBlaschkeProduct_ofReal ha hs hx
  have hlog : logDeriv (fun z ↦ α * cexp (I * c * z) * B z) x =
      ((c + (logDeriv B x).im : ℝ) : ℂ) * I := by
    have h1 : logDeriv (fun z : ℂ ↦ α * cexp (I * c * z)) x = I * c := by
      rw [logDeriv_const_mul _ _ hα0]
      have h2 : HasDerivAt (fun z : ℂ ↦ cexp (I * c * z)) (cexp (I * c * x) * (I * c)) x := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul (I * c)).cexp
      rw [logDeriv_apply, h2.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _)]
    have h3 : logDeriv B x = ((logDeriv B x).im : ℂ) * I := by
      rw [logDeriv_upperHalfPlaneBlaschkeProduct_ofReal ha hs hx]
      simp
    rw [logDeriv_fun_mul (f := fun z ↦ α * cexp (I * c * z)) (x : ℂ)
      (mul_ne_zero hα0 (exp_ne_zero _)) hB0 (by fun_prop)
      hB.differentiableAt, h1, h3]
    push_cast
    simp
    ring
  have hnorm : ‖α * cexp (I * c * x) * B x‖ = 1 := by simp [hα, hB1, norm_exp]
  have hderiv : ‖deriv θ x‖ = c + (logDeriv B x).im := by
    rw [EventuallyEq.deriv_eq heq, ← mul_one ‖deriv _ _‖, ← inv_one, ← hnorm, ← div_eq_mul_inv,
      ← norm_div, ← logDeriv_apply, hlog, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg]
    exact add_nonneg hc (hsum.nonneg fun i ↦ div_nonneg (by linarith [ha i]) (by positivity))
  rwa [hderiv, add_sub_cancel_left]

namespace IsUpperHalfPlaneInner

/-- **The representation of a meromorphic inner function in normal form.** Let `θ` be inner and in
meromorphic normal form on `ℂ`, with zeros `aᵢ` in `ℂ₊` counted with multiplicity and Blaschke
product `B`. Then there are `α` with `|α| = 1` and `c ≥ 0` such that `θ(z) = α e^{icz} B(z)` at
every `z` that is not a pole `conj aᵢ`, and `|θ'(x)| = c + ∑ 2 Im aᵢ / |x - aᵢ|²` at every real
`x`. -/
theorem exists_representation (hθ : IsUpperHalfPlaneInner θ) (hm : MeromorphicNFOn θ univ)
    (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → analyticOrderAt θ z = {i | a i = z}.encard) :
    ∃ (α : ℂ) (c : ℝ), ‖α‖ = 1 ∧ 0 ≤ c ∧
      (∀ z : ℂ, (∀ i, z ≠ conj (a i)) →
        θ z = α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z) ∧
      ∀ x : ℝ, HasSum (fun i ↦ 2 * (a i).im / ‖(x : ℂ) - a i‖ ^ 2) (‖deriv θ x‖ - c) := by
  have hm' : Meromorphic θ := meromorphicOn_univ.1 hm.meromorphicOn
  have hθ' := hθ.isMeromorphicInner hm'
  have hs := hθ.summable_im_div ha hord
  have hcl := hθ'.isClosed_range_conj ha hord
  obtain ⟨α, c, hα, hc, hrep⟩ := hθ'.exists_eqOn_const_mul_cexp_mul_blaschkeProduct ha hord
  refine ⟨α, c, hα, hc, fun z hz ↦ ?_, fun x ↦ hasSum_norm_deriv_ofReal_sub ha hs hα hc hrep
    (hθ'.ofReal_notMem_closure_range_conj ha hord x)
    (hθ.analyticAt_of_meromorphicNFOn hm (by simp))⟩
  -- the complement of the countable closed set of poles is connected
  have hcount : Countable ι := by
    refine countable_univ_iff.1 (hs.countable_support.mono fun i _ ↦ ?_)
    exact (div_pos (ha i) (by positivity)).ne'
  have hU : IsPreconnected (range fun i ↦ conj (a i))ᶜ :=
    ((countable_range _).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hθU : AnalyticOnNhd ℂ θ (range fun i ↦ conj (a i))ᶜ := fun w hw ↦ by
    rcases le_or_gt 0 w.im with h | h
    · exact hθ.analyticAt_of_meromorphicNFOn hm h
    · have hw' : 0 < (conj w).im := by simpa using h
      have h0 : analyticOrderAt θ (conj w) = 0 := by
        rw [hord _ hw', encard_eq_zero, eq_empty_iff_forall_notMem]
        exact fun i (hi : a i = conj w) ↦ hw ⟨i, by simp [hi]⟩
      have h1 := hθ.meromorphicOrderAt_conj hm' (conj w)
      rw [conj_conj, (hθ.analyticAt hw').meromorphicOrderAt_eq, h0] at h1
      refine (hm (mem_univ w)).meromorphicOrderAt_nonneg_iff_analyticAt.1 (h1.ge.trans' ?_)
      simp
  have hRU : AnalyticOnNhd ℂ (fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z)
      (range fun i ↦ conj (a i))ᶜ := by
    refine DifferentiableOn.analyticOnNhd (DifferentiableOn.mul (by fun_prop) ?_) hcl.isOpen_compl
    simpa only [hcl.closure_eq] using differentiableOn_upperHalfPlaneBlaschkeProduct ha hs
  have hI : I ∈ (range fun i ↦ conj (a i))ᶜ := by
    rintro ⟨i, hi⟩
    have := congrArg im hi
    simp only [conj_im, I_im] at this
    linarith [ha i]
  refine hθU.eqOn_of_preconnected_of_eventuallyEq hRU hU hI
    (hrep.eventuallyEq_of_mem (isOpen_upperHalfPlaneSet.mem_nhds (by simp))) ?_
  rintro ⟨i, hi⟩
  exact hz i hi.symm

end IsUpperHalfPlaneInner

end TauCeti
