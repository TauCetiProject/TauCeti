/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
public import TauCeti.Analysis.Quasiregular.Euclidean

/-!
# Planar quasiregularity and the Beltrami coefficient

A real-linear map `A z = z a + conj z b` of the plane, with Wirtinger parts `a` and `b`, has norm
`|a| + |b|` and Jacobian `|a|² - |b|²` (`TauCeti.norm_wirtingerPartsCLM`,
`TauCeti.det_wirtingerPartsCLM`). So for `k < 1` the Beltrami bound `|b| ≤ k |a|` is equivalent to
the distortion inequality

`‖A‖² ≤ K det A`,  `K = (1 + k) / (1 - k)`

(`TauCeti.norm_wirtingerPartsCLM_sq_le_mul_det_iff`, in `Wirtinger/LinearDistortion.lean`), read off
from the outer distortion of `A` (`Orientation.outerDistortion_wirtingerPartsCLM_le_iff`). For a
map `f : ℂ → ℂ` this is the pointwise inequality `‖Df(x)‖² ≤ K det Df(x)` under
`|\bar∂f(x)| ≤ k |∂f(x)|` (`TauCeti.norm_fderiv_sq_le_mul_det_of_norm_conjWirtingerDeriv_le`),
and a `C¹` map satisfying the Beltrami bound at every point of an open set `Ω` is `K`-quasiregular
on `Ω` (`TauCeti.isQuasiregularOn_of_forall_norm_conjWirtingerDeriv_le`). This is the form in
which a pointwise estimate of the Beltrami coefficient, such as that of the projection of a
pseudoholomorphic curve to the base of normal coordinates, gives the quasiregular distortion
`K = (1 + k) / (1 - k)`.

The same equivalence holds for weakly differentiable maps. Let `f` be continuous on `Ω` with a
weak derivative `Du` such that `‖Du‖²` is locally integrable, and let `f_z = (Du 1 - i Du i) / 2`
and `f_{\bar z} = (Du 1 + i Du i) / 2` be the coefficients of `Du` (`LinearMap.complexCoeff`,
`LinearMap.conjCoeff`). For `K ≥ 1` and `k = (K - 1) / (K + 1)`:

* `f` is `K`-quasiregular on `Ω` exactly when `|f_{\bar z}| ≤ k |f_z|` almost everywhere on `Ω`
  (`TauCeti.isQuasiregularOn_iff_ae_norm_conjCoeff_le`);
* for quasiregular `f`, the Beltrami coefficient `μ = f_{\bar z} / f_z` (`0` where `f_z = 0`) has
  essential supremum `k₀ ≤ k` on `Ω`
  (`TauCeti.IsQuasiregularOn.eLpNormEssSup_conjCoeff_div_complexCoeff_le`), so `k₀ < 1`, and the
  least `K` for which `f` is `K`-quasiregular, its outer distortion, is `(1 + k₀) / (1 - k₀)`
  (`TauCeti.IsQuasiregularOn.isLeast_setOf_isQuasiregularOn`).

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., AMS University Lecture Series
  **38**, 2006, Chapter I.
-/

public section

noncomputable section

open Complex MeasureTheory Module TopologicalSpace

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-- **Pointwise quasiregularity from the Beltrami bound.** For `k < 1`, if
`|\bar∂f(x)| ≤ k |∂f(x)|`, then `‖Df(x)‖² ≤ (1 + k) / (1 - k) · det Df(x)`. -/
theorem norm_fderiv_sq_le_mul_det_of_norm_conjWirtingerDeriv_le {f : ℂ → ℂ} {x : ℂ} {k : ℝ}
    (hk : k < 1) (h : ‖conjWirtingerDeriv f x 1‖ ≤ k * ‖wirtingerDeriv f x 1‖) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ (1 + k) / (1 - k) * (fderiv ℝ f x).det := by
  rw [fderiv_eq_wirtingerPartsCLM]
  exact (norm_wirtingerPartsCLM_sq_le_mul_det_iff hk _ _).2 h

/-- **Quasiregularity from the Beltrami bound.** For `0 ≤ k < 1`, a map `f : ℂ → ℂ` of class `C¹`
on an open set `Ω` with `|\bar∂f| ≤ k |∂f|` at every point of `Ω` is `K`-quasiregular on `Ω`,
with `K = (1 + k) / (1 - k)`. The bound `0 ≤ k` is needed for `1 ≤ K`. -/
theorem isQuasiregularOn_of_forall_norm_conjWirtingerDeriv_le {f : ℂ → ℂ} {Ω : Opens ℂ} {k : ℝ}
    (hk₀ : 0 ≤ k) (hk : k < 1) (hf : ContDiffOn ℝ 1 f Ω)
    (h : ∀ x ∈ (Ω : Set ℂ), ‖conjWirtingerDeriv f x 1‖ ≤ k * ‖wirtingerDeriv f x 1‖) :
    IsQuasiregularOn ((1 + k) / (1 - k)) Ω f := by
  have hcont : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  refine (isQuasiregularOn_iff_of_differentiableAt
    (fun x hx ↦ (hf.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx))
    (hcont.locallyIntegrableOn Ω.isOpen.measurableSet)).2 ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · exact (hcont.norm.pow _).locallyIntegrableOn Ω.isOpen.measurableSet
  · refine ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [Complex.finrank_real_complex]
    exact norm_fderiv_sq_le_mul_det_of_norm_conjWirtingerDeriv_le hk (h x hx)

/-! ### Weakly differentiable maps -/

variable {f : ℂ → ℂ} {Ω : Opens ℂ} {Du : ℂ → ℂ →L[ℝ] ℂ} {K : ℝ}

/-- `k = (K - 1) / (K + 1)` lies in `[0, 1)` for `K ≥ 1`, and `K = (1 + k) / (1 - k)`. -/
private theorem beltrami_bound_of_one_le (hK : 1 ≤ K) :
    0 ≤ (K - 1) / (K + 1) ∧ (K - 1) / (K + 1) < 1 ∧
      (1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1)) = K := by
  have hK1 : 0 < K + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hK1.le, (div_lt_one hK1).2 (by linarith), ?_⟩
  field_simp
  ring

/-- **The Beltrami criterion for weakly differentiable maps.** Let `f` be continuous on `Ω` with
weak derivative `Du` on `Ω` and `‖Du‖²` locally integrable on `Ω`, and write
`f_z = (Du 1 - i Du i) / 2` and `f_{\bar z} = (Du 1 + i Du i) / 2` for the coefficients of `Du`
(`LinearMap.complexCoeff`, `LinearMap.conjCoeff`). For `K ≥ 1` and `k = (K - 1) / (K + 1)`, `f`
is `K`-quasiregular on `Ω` exactly when `|f_{\bar z}| ≤ k |f_z|` almost everywhere on `Ω`. -/
theorem isQuasiregularOn_iff_ae_norm_conjCoeff_le (hK : 1 ≤ K) (hf : ContinuousOn f Ω)
    (hDu : HasWeakFDerivOn volume Ω f Du)
    (hint : LocallyIntegrableOn (fun x ↦ ‖Du x‖ ^ 2) Ω volume) :
    IsQuasiregularOn K Ω f ↔ ∀ᵐ x ∂volume.restrict (Ω : Set ℂ),
      ‖(Du x : ℂ →ₗ[ℝ] ℂ).conjCoeff‖ ≤ (K - 1) / (K + 1) * ‖(Du x : ℂ →ₗ[ℝ] ℂ).complexCoeff‖ := by
  obtain ⟨-, hk, hKk⟩ := beltrami_bound_of_one_le hK
  rw [isQuasiregularOn_iff hDu, Complex.finrank_real_complex]
  simp only [hK, hf, hint, true_and]
  refine Filter.eventually_congr (.of_forall fun x ↦ ?_)
  have h := (Du x).norm_sq_le_mul_det_iff_norm_conjCoeff_le hk
  rwa [hKk] at h

/-- The coefficients of the weak derivative of a `K`-quasiregular map satisfy the Beltrami bound
`|f_{\bar z}| ≤ k |f_z|` almost everywhere, with `k = (K - 1) / (K + 1)`. -/
theorem IsQuasiregularOn.ae_norm_conjCoeff_le (hf : IsQuasiregularOn K Ω f)
    (hDu : HasWeakFDerivOn volume Ω f Du) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℂ),
      ‖(Du x : ℂ →ₗ[ℝ] ℂ).conjCoeff‖ ≤ (K - 1) / (K + 1) * ‖(Du x : ℂ →ₗ[ℝ] ℂ).complexCoeff‖ := by
  have hint := hf.locallyIntegrableOn_norm_pow hDu
  rw [Complex.finrank_real_complex] at hint
  exact (isQuasiregularOn_iff_ae_norm_conjCoeff_le hf.one_le hf.continuousOn hDu hint).1 hf

/-- **The Beltrami coefficient of a quasiregular map is essentially bounded below one.** For a
`K`-quasiregular map `f` with weak derivative `Du`, the essential supremum on `Ω` of the modulus of
the Beltrami coefficient `μ = f_{\bar z} / f_z` (`0` where `f_z = 0`) is at most
`k = (K - 1) / (K + 1)`. -/
theorem IsQuasiregularOn.eLpNormEssSup_conjCoeff_div_complexCoeff_le
    (hf : IsQuasiregularOn K Ω f) (hDu : HasWeakFDerivOn volume Ω f Du) :
    eLpNormEssSup (fun x ↦ (Du x : ℂ →ₗ[ℝ] ℂ).conjCoeff / (Du x : ℂ →ₗ[ℝ] ℂ).complexCoeff)
      (volume.restrict (Ω : Set ℂ)) ≤ ENNReal.ofReal ((K - 1) / (K + 1)) := by
  obtain ⟨hk₀, -, -⟩ := beltrami_bound_of_one_le hf.one_le
  refine eLpNormEssSup_le_of_ae_bound ((hf.ae_norm_conjCoeff_le hDu).mono fun x hx ↦ ?_)
  rw [norm_div]
  exact div_le_of_le_mul₀ (norm_nonneg _) hk₀ hx

/-- **The outer distortion of a planar quasiregular map.** Let `f` be quasiregular on `Ω` with
weak derivative `Du`, and let `k₀` be the essential supremum on `Ω` of the modulus of the
Beltrami coefficient `μ = f_{\bar z} / f_z`, with `μ = 0` where `f_z = 0`; it is finite and below
one (`TauCeti.IsQuasiregularOn.eLpNormEssSup_conjCoeff_div_complexCoeff_le`). The least `K` for
which `f` is `K`-quasiregular on `Ω` is `(1 + k₀) / (1 - k₀)`. As `μ` vanishes off `{f_z ≠ 0}`,
`k₀` is the essential supremum of `|f_{\bar z}| / |f_z|` over `{f_z ≠ 0}`, and `0` if that set is
null. -/
theorem IsQuasiregularOn.isLeast_setOf_isQuasiregularOn (hf : IsQuasiregularOn K Ω f)
    (hDu : HasWeakFDerivOn volume Ω f Du) :
    IsLeast {K' | IsQuasiregularOn K' Ω f}
      ((1 + (eLpNormEssSup (fun x ↦ (Du x : ℂ →ₗ[ℝ] ℂ).conjCoeff /
          (Du x : ℂ →ₗ[ℝ] ℂ).complexCoeff) (volume.restrict (Ω : Set ℂ))).toReal) /
        (1 - (eLpNormEssSup (fun x ↦ (Du x : ℂ →ₗ[ℝ] ℂ).conjCoeff /
          (Du x : ℂ →ₗ[ℝ] ℂ).complexCoeff) (volume.restrict (Ω : Set ℂ))).toReal)) := by
  set μ := fun x ↦ (Du x : ℂ →ₗ[ℝ] ℂ).conjCoeff / (Du x : ℂ →ₗ[ℝ] ℂ).complexCoeff
  set k₀ := (eLpNormEssSup μ (volume.restrict (Ω : Set ℂ))).toReal
  -- Every admissible `K'` has `k₀ ≤ k' = (K' - 1) / (K' + 1) < 1`.
  have hk₀_le {K' : ℝ} (hf' : IsQuasiregularOn K' Ω f) : k₀ ≤ (K' - 1) / (K' + 1) :=
    ENNReal.toReal_le_of_le_ofReal (beltrami_bound_of_one_le hf'.one_le).1
      (hf'.eLpNormEssSup_conjCoeff_div_complexCoeff_le hDu)
  have hk1 := (beltrami_bound_of_one_le hf.one_le).2.1
  have hk₀1 : k₀ < 1 := (hk₀_le hf).trans_lt hk1
  have hk₀ : 0 ≤ k₀ := ENNReal.toReal_nonneg
  have h1k₀ : 0 < 1 - k₀ := sub_pos.2 hk₀1
  -- `(1 + t) / (1 - t)` is monotone on `t < 1`.
  have hmono {s t : ℝ} (hst : s ≤ t) (ht : t < 1) : (1 + s) / (1 - s) ≤ (1 + t) / (1 - t) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨?_, fun K' hf' ↦ ?_⟩
  · -- `K₀ = (1 + k₀) / (1 - k₀) ≥ 1` has `(K₀ - 1) / (K₀ + 1) = k₀`.
    have hK₀ : 1 ≤ (1 + k₀) / (1 - k₀) := by rw [le_div_iff₀ h1k₀]; linarith
    have hk₀K₀ : ((1 + k₀) / (1 - k₀) - 1) / ((1 + k₀) / (1 - k₀) + 1) = k₀ := by
      field_simp
      ring
    have hint := hf.locallyIntegrableOn_norm_pow hDu
    rw [Complex.finrank_real_complex] at hint
    refine (isQuasiregularOn_iff_ae_norm_conjCoeff_le hK₀ hf.continuousOn hDu hint).2 ?_
    rw [hk₀K₀]
    have hfin : eLpNormEssSup μ (volume.restrict (Ω : Set ℂ)) ≠ ⊤ :=
      (lt_of_le_of_lt (hf.eLpNormEssSup_conjCoeff_div_complexCoeff_le hDu)
        ENNReal.ofReal_lt_top).ne
    filter_upwards [hf.ae_norm_conjCoeff_le hDu, ae_le_eLpNormEssSup (f := μ)] with x hx hμx
    rcases eq_or_ne (Du x : ℂ →ₗ[ℝ] ℂ).complexCoeff 0 with ha | ha
    · -- Where `f_z = 0`, the Beltrami bound for `K` forces `f_{\bar z} = 0`.
      rw [ha, norm_zero, mul_zero] at hx ⊢
      exact hx
    · have hμ : ‖μ x‖ ≤ k₀ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin] at hμx
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hμx
      rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 ha)] at hμ
  · calc (1 + k₀) / (1 - k₀)
        ≤ (1 + (K' - 1) / (K' + 1)) / (1 - (K' - 1) / (K' + 1)) :=
          hmono (hk₀_le hf') (beltrami_bound_of_one_le hf'.one_le).2.1
      _ = K' := (beltrami_bound_of_one_le hf'.one_le).2.2

/-! ### Checks -/

/-- Check: on a nonempty open set, `z ↦ z + a conj z` with `|a| < 1` is `K`-quasiregular exactly
for `K ≥ (1 + |a|) / (1 - |a|)`: its weak derivative has constant coefficients `f_z = 1` and
`f_{\bar z} = a`. For `a = 1/2` the least `K` is `3`; for `a = 0` (the identity) it is `1`. -/
example {a : ℂ} (ha : ‖a‖ < 1) (hΩ : (Ω : Set ℂ).Nonempty) :
    IsLeast {K | IsQuasiregularOn K Ω (wirtingerPartsCLM 1 a)} ((1 + ‖a‖) / (1 - ‖a‖)) := by
  have hDu : HasWeakFDerivOn volume Ω (wirtingerPartsCLM 1 a) fun _ ↦ wirtingerPartsCLM 1 a :=
    hasWeakFDerivOn_of_eqOn_continuousLinearMap fun _ _ ↦ rfl
  have hf : IsQuasiregularOn ((1 + ‖a‖) / (1 - ‖a‖)) Ω (wirtingerPartsCLM 1 a) := by
    refine (isQuasiregularOn_iff_ae_norm_conjCoeff_le ?_
      (wirtingerPartsCLM 1 a).continuous.continuousOn hDu (locallyIntegrableOn_const _)).2
      (.of_forall fun _ ↦ ?_)
    · rw [le_div_iff₀ (sub_pos.2 ha)]
      linarith [norm_nonneg a]
    · simp only [LinearMap.complexCoeff_wirtingerPartsCLM, LinearMap.conjCoeff_wirtingerPartsCLM,
        norm_one, mul_one]
      refine le_of_eq ?_
      field_simp
      ring
  have hμ : volume.restrict (Ω : Set ℂ) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Ω.isOpen.measure_pos volume hΩ).ne'
  convert hf.isLeast_setOf_isQuasiregularOn hDu using 3 <;>
  · simp only [LinearMap.complexCoeff_wirtingerPartsCLM, LinearMap.conjCoeff_wirtingerPartsCLM,
      div_one]
    rw [eLpNormEssSup_const _ hμ, toReal_eNorm]

end TauCeti
