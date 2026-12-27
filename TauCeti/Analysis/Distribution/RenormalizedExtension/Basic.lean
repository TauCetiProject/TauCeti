/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.Polynomial
public import TauCeti.Analysis.Distribution.OfFun
public import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Distribution.PointSupport
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Renormalized extensions of functions across a point

Let `f` be a function on an open set `Ω` with a singularity at a point `a`, too strong for `f` to be
locally integrable, but such that `‖x - a‖ ^ (k + 1) f` is locally integrable. The integral
`∫ φ f` then converges for test functions `φ` supported away from `a`, but not for all `φ`. Taylor
subtraction gives it a value: choose a test function `w` equal to one near `a` and set

`R_w φ = ∫ (φ x - w x T^k_a φ x) f x dx`,

where `T^k_a φ` is the Taylor polynomial of `φ` of degree `k` at `a`. The integral converges
absolutely, because `φ - w T^k_a φ` is `O(‖x - a‖ ^ (k + 1))`, and it defines a distribution `R_w`
on `Ω` that extends `f`.

The extension depends on the choice of `w`. Changing `w` changes `R_w` by a combination of
derivatives of the point mass at `a`, and for complex distributions every extension of `f` arises
from `R_w` by adding such a combination. So `R_w` is a choice of extension, not a value determined
by `f`. In quantum field theory this choice is the renormalization of a product of distributions at
coinciding points, in the approach of Epstein and Glaser.

## Main declarations

* `Distribution.renormalizedExtension f μ a k w`: the distribution `R_w`.
* `Distribution.renormalizedExtension_apply`: its value on a test function, and
  `Distribution.renormalizedExtension_zero_apply`, the case `k = 0`.
* `Distribution.renormalizedExtension_congr_ae`, `Distribution.renormalizedExtension_add`,
  `Distribution.renormalizedExtension_smul`, `Distribution.mapCLM_renormalizedExtension`: it depends
  only on the class of `f` almost everywhere, and linearly on `f`.
* `Distribution.restrictCLM_renormalizedExtension`: it extends `f`.
* `Distribution.renormalizedExtension_sub_renormalizedExtension_apply`,
  `Distribution.renormalizedExtension_zero_sub_renormalizedExtension_zero`: the effect of changing
  the cutoff `w`; for `k = 0`, `R_w - R_{w'} = (∫ (w' - w) f) δ_a`.
* `Distribution.restrictCLM_eq_ofFun_iff_sub_renormalizedExtension_mem_span`: the extensions of `f`
  are the distributions differing from `R_w` by a finite linear combination of derivatives of `δ_a`.
* `Distribution.renormalizedExtension_apply_of_locallyIntegrableOn`: the comparison with the regular
  distribution of `f`, when `f` is locally integrable.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Section 3.2.
* H. Epstein, V. Glaser, *The role of locality in perturbation theory*, Ann. Inst. H. Poincaré
  Sect. A 19 (1973), 211–295.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions LineDeriv Topology

namespace Distribution

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}
  {f : E → F} {μ : Measure E} {a : E} {k : ℕ} {w w' : 𝓓^{n}(Ω, ℝ)}

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- A test function equal to one near a point exists only in finite dimension. -/
private theorem finiteDimensional_of_eventually_eq_one (hw : ∀ᶠ x in 𝓝 a, w x = 1) :
    FiniteDimensional ℝ E := by
  by_contra hE
  simpa [TestFunction.eq_zero_of_not_finiteDimensional w hE] using hw.self_of_nhds

/-- The integrand of the renormalized extension is integrable, and its integral is controlled by the
seminorms of the test function up to order `k + 1`, uniformly over test functions supported in a
compact set `K ⊆ Ω`. -/
private theorem exists_integrable_and_norm_integral_le (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    ∃ C, 0 ≤ C ∧ ∀ φ : 𝓓^{n}_{K}(E, ℝ),
      Integrable (fun x ↦ (φ x - w x * taylorPolynomial k φ a x) • f x) μ ∧
      ‖∫ x, (φ x - w x * taylorPolynomial k φ a x) • f x ∂μ‖ ≤
        C * ((Finset.range (k + 2)).sup fun i ↦ N[ℝ]_{K, n, i}) φ := by
  obtain ⟨W, hW⟩ := w.hasCompactSupport.exists_bound_of_continuous w.continuous
  obtain ⟨C, hC, hbound⟩ := exists_norm_sub_smul_taylorPolynomial_le (F := ℝ)
    (w := w) (a := a) hW hw k
  set L : Set E := K ∪ tsupport w
  have hL : IsCompact L := K.isCompact.union w.hasCompactSupport
  have hfL : IntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) L μ :=
    hf.integrableOn_compact_subset (union_subset hK w.tsupport_subset) hL
  refine ⟨C * ∫ x in L, ‖‖x - a‖ ^ (k + 1) • f x‖ ∂μ, by positivity, fun φ ↦ ?_⟩
  set M := ((Finset.range (k + 2)).sup fun i ↦ N[ℝ]_{K, n, i}) φ
  have : 0 ≤ M := apply_nonneg _ _
  have hM (j : ℕ) (hj : j ≤ k + 1) (x : E) : ‖iteratedFDeriv ℝ j φ x‖ ≤ M :=
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ
      ((mod_cast hj : (j : ℕ∞) ≤ k + 1).trans hk)).trans
      (Seminorm.le_finset_sup_apply (p := fun i ↦ N[ℝ]_{K, n, i}) (s := Finset.range (k + 2))
        (x := φ) (i := j) (Finset.mem_range.2 (by lia)))
  have hφk : ContDiff ℝ (k + 1) φ := φ.contDiff.of_le (mod_cast hk)
  set g : E → ℝ := fun x ↦ (φ x - w x * taylorPolynomial k φ a x) / ‖x - a‖ ^ (k + 1)
  have hg_meas : Measurable g := by
    have hT : Continuous (taylorPolynomial k φ a) :=
      ((hφk.of_le (by norm_cast; lia)).continuous_taylorPolynomial (m := k)).comp
        (by fun_prop : Continuous fun x ↦ (a, x))
    exact (φ.continuous.sub (w.continuous.mul hT)).measurable.div
      (by fun_prop : Continuous fun x : E ↦ ‖x - a‖ ^ (k + 1)).measurable
  have hg_le (x : E) : ‖g x‖ ≤ C * M := by
    rw [norm_div, norm_pow, norm_norm]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (hbound φ M hφk hM x)
  -- The integrand is the bounded function `g` times the integrable function `‖x - a‖ ^ (k + 1) f`.
  have hint : IntegrableOn (fun x ↦ g x • ‖x - a‖ ^ (k + 1) • f x) L μ :=
    hfL.bdd_smul (C * M) hg_meas.aestronglyMeasurable (ae_of_all _ hg_le)
  have hg_eq (x : E) : (φ x - w x * taylorPolynomial k φ a x) • f x =
      g x • ‖x - a‖ ^ (k + 1) • f x := by
    rcases eq_or_ne x a with rfl | hx
    · simp [hw.self_of_nhds]
    · rw [smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hx)))]
  have hsupp : ∀ x ∉ L, (φ x - w x * taylorPolynomial k φ a x) • f x = 0 := fun x hx ↦ by
    rw [φ.zero_on_compl fun h ↦ hx (.inl h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (.inr h), Pi.zero_apply, zero_mul, sub_zero,
      zero_smul]
  constructor
  · rw [← integrableOn_iff_integrable_of_support_subset
      (Function.support_subset_iff'.2 hsupp)]
    exact hint.congr (ae_of_all _ fun x ↦ (hg_eq x).symm)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, mul_right_comm,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hfL.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
    rw [hg_eq, norm_smul]
    exact mul_le_mul_of_nonneg_right (hg_le x) (norm_nonneg _)

/-- **The Taylor-subtracted integrand is integrable.** -/
theorem integrable_sub_mul_taylorPolynomial_smul (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) (φ : 𝓓^{n}(Ω, ℝ)) :
    Integrable (fun x ↦ (φ x - w x * taylorPolynomial k φ a x) • f x) μ := by
  obtain ⟨C, -, hC⟩ := exists_integrable_and_norm_integral_le hk hf hw
    (K := ⟨tsupport φ, φ.hasCompactSupport⟩) φ.tsupport_subset
  exact (hC (.of_support_subset φ.contDiff (subset_tsupport φ))).1

/-- The integral formula for the renormalized extension defines a distribution. -/
private theorem exists_forall_apply_eq_integral (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) :
    ∃ T : 𝓓'^{n}(Ω, F), ∀ φ : 𝓓^{n}(Ω, ℝ),
      T φ = ∫ x, (φ x - w x * taylorPolynomial k φ a x) • f x ∂μ := by
  have hint := integrable_sub_mul_taylorPolynomial_smul hk hf hw
  have hcd (φ : 𝓓^{n}(Ω, ℝ)) : ContDiffAt ℝ k φ a :=
    φ.contDiff.contDiffAt.of_le (mod_cast le_self_add.trans hk)
  have hadd (φ ψ : 𝓓^{n}(Ω, ℝ)) :
      ∫ x, ((φ + ψ) x - w x * taylorPolynomial k ⇑(φ + ψ) a x) • f x ∂μ =
        ∫ x, (φ x - w x * taylorPolynomial k φ a x) • f x ∂μ +
          ∫ x, (ψ x - w x * taylorPolynomial k ψ a x) • f x ∂μ := by
    rw [← integral_add (hint φ) (hint ψ)]
    congr with x
    rw [FunLike.coe_add, taylorPolynomial_add (hcd φ) (hcd ψ), Pi.add_apply, Pi.add_apply]
    module
  have hsmul (c : ℝ) (φ : 𝓓^{n}(Ω, ℝ)) :
      ∫ x, ((c • φ) x - w x * taylorPolynomial k ⇑(c • φ) a x) • f x ∂μ =
        c • ∫ x, (φ x - w x * taylorPolynomial k φ a x) • f x ∂μ := by
    rw [← integral_smul]
    congr with x
    rw [FunLike.coe_smul, taylorPolynomial_const_smul c (hcd φ), Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    module
  refine ⟨TestFunction.mkCLM ℝ
    (fun φ ↦ ∫ x, (φ x - w x * taylorPolynomial k φ a x) • f x ∂μ) hadd hsmul
    fun K hK ↦ ?_, fun φ ↦ rfl⟩
  obtain ⟨C, hC0, hC⟩ := exists_integrable_and_norm_integral_le hk hf hw hK
  exact (ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ
    (fun φ : 𝓓^{n}_{K}(E, ℝ) ↦ ∫ x, (φ x - w x * taylorPolynomial k φ a x) • f x ∂μ)
    (fun φ ψ ↦ hadd (.ofSupportedIn hK φ) (.ofSupportedIn hK ψ))
    (fun c φ ↦ hsmul c (.ofSupportedIn hK φ))
    ⟨_, C, hC0, fun φ ↦ (hC φ).2⟩).continuous

open Classical in
/-- The **renormalized extension** of a function `f` across the point `a`, with Taylor subtraction
of degree `k` and cutoff `w`: the distribution

`φ ↦ ∫ (φ x - w x * T^k_a φ x) • f x ∂μ`

on `Ω`, where `T^k_a φ` is the Taylor polynomial of `φ` of degree `k` at `a`
(`Distribution.renormalizedExtension_apply`). It is defined when `‖x - a‖ ^ (k + 1) • f x` is
locally integrable on `Ω`, the test function `w` is one near `a`, and `k + 1 ≤ n`; otherwise it is
zero. It depends on `w` (`Distribution.renormalizedExtension_sub_renormalizedExtension_apply`). -/
def renormalizedExtension (f : E → F) (μ : Measure E) (a : E) (k : ℕ) (w : 𝓓^{n}(Ω, ℝ)) :
    𝓓'^{n}(Ω, F) :=
  if h : k + 1 ≤ n ∧ LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ ∧
      ∀ᶠ x in 𝓝 a, w x = 1 then
    (exists_forall_apply_eq_integral h.1 h.2.1 h.2.2).choose
  else 0

/-- **The renormalized extension on a test function.** -/
theorem renormalizedExtension_apply (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) (φ : 𝓓^{n}(Ω, ℝ)) :
    renormalizedExtension f μ a k w φ =
      ∫ x, (φ x - w x * taylorPolynomial k φ a x) • f x ∂μ := by
  rw [renormalizedExtension, dite_eq_left ⟨hk, hf, hw⟩]
  exact (exists_forall_apply_eq_integral hk hf hw).choose_spec φ

/-- The renormalized extension is zero when its defining hypotheses fail. -/
theorem renormalizedExtension_eq_zero
    (h : ¬ (k + 1 ≤ n ∧ LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ ∧
      ∀ᶠ x in 𝓝 a, w x = 1)) :
    renormalizedExtension f μ a k w = 0 :=
  dite_eq_right h

/-- The renormalized extension of `f` depends only on the class of `f` almost everywhere on `Ω`. -/
theorem renormalizedExtension_congr_ae {g : E → F} (h : f =ᵐ[μ.restrict Ω] g) :
    renormalizedExtension f μ a k w = renormalizedExtension g μ a k w := by
  have hfg : (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) =ᵐ[μ.restrict Ω]
      fun x ↦ ‖x - a‖ ^ (k + 1) • g x := h.mono fun x hx ↦ by simp only [hx]
  by_cases hf : k + 1 ≤ n ∧ LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ ∧
      ∀ᶠ x in 𝓝 a, w x = 1
  · obtain ⟨hk, hf, hw⟩ := hf
    ext φ
    rw [renormalizedExtension_apply hk hf hw, renormalizedExtension_apply hk (hf.congr hfg) hw]
    -- Both integrands vanish off `Ω`.
    have hzero (u : E → F) (x : E) (hx : x ∉ (Ω : Set E)) :
        (φ x - w x * taylorPolynomial k φ a x) • u x = 0 := by
      rw [φ.zero_on_compl hx, w.zero_on_compl hx, Pi.zero_apply, zero_mul, sub_zero, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero f),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero g)]
    exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])
  · rw [renormalizedExtension_eq_zero hf, renormalizedExtension_eq_zero fun hg ↦
      hf ⟨hg.1, hg.2.1.congr hfg.symm, hg.2.2⟩]

/-- The renormalized extension of the zero function is zero. -/
@[simp]
theorem renormalizedExtension_zero_left : renormalizedExtension (0 : E → F) μ a k w = 0 := by
  by_cases h : k + 1 ≤ n ∧
      LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • (0 : E → F) x) Ω μ ∧ ∀ᶠ x in 𝓝 a, w x = 1
  · ext φ
    simp [renormalizedExtension_apply h.1 h.2.1 h.2.2]
  · exact renormalizedExtension_eq_zero h

/-- The renormalized extension is additive in the function. -/
@[simp]
theorem renormalizedExtension_add {g : E → F}
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hg : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • g x) Ω μ) :
    renormalizedExtension (f + g) μ a k w =
      renormalizedExtension f μ a k w + renormalizedExtension g μ a k w := by
  by_cases h : k + 1 ≤ n ∧ ∀ᶠ x in 𝓝 a, w x = 1
  · obtain ⟨hk, hw⟩ := h
    have hfg : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • (f + g) x) Ω μ := by
      have hfun : (fun x ↦ ‖x - a‖ ^ (k + 1) • (f + g) x) =
          (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) + fun x ↦ ‖x - a‖ ^ (k + 1) • g x := by
        ext x
        simp only [Pi.add_apply, smul_add]
      rw [hfun]
      exact hf.add hg
    ext φ
    rw [add_apply, renormalizedExtension_apply hk hfg hw, renormalizedExtension_apply hk hf hw,
      renormalizedExtension_apply hk hg hw,
      ← integral_add (integrable_sub_mul_taylorPolynomial_smul hk hf hw φ)
        (integrable_sub_mul_taylorPolynomial_smul hk hg hw φ)]
    simp only [Pi.add_apply, smul_add]
  · have h0 (u : E → F) : renormalizedExtension u μ a k w = 0 :=
      renormalizedExtension_eq_zero fun h' ↦ h ⟨h'.1, h'.2.2⟩
    rw [h0, h0, h0, add_zero]

/-- The renormalized extension commutes with multiplying the function by a constant. -/
@[simp]
theorem renormalizedExtension_smul (c : ℝ) :
    renormalizedExtension (c • f) μ a k w = c • renormalizedExtension f μ a k w := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hiff : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • (c • f) x) Ω μ ↔
      LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ := by
    have hfun : (fun x ↦ ‖x - a‖ ^ (k + 1) • (c • f) x) =
        c • fun x ↦ ‖x - a‖ ^ (k + 1) • f x := by
      ext x
      simp only [Pi.smul_apply, smul_comm c]
    rw [hfun, locallyIntegrableOn_smul_iff, or_iff_right hc]
  by_cases h : k + 1 ≤ n ∧ LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ ∧
      ∀ᶠ x in 𝓝 a, w x = 1
  · obtain ⟨hk, hf, hw⟩ := h
    ext φ
    rw [smul_apply, renormalizedExtension_apply hk (hiff.2 hf) hw,
      renormalizedExtension_apply hk hf hw, ← integral_smul]
    simp only [Pi.smul_apply, smul_comm c]
  · rw [renormalizedExtension_eq_zero h, smul_zero,
      renormalizedExtension_eq_zero fun h' ↦ h ⟨h'.1, hiff.1 h'.2.1, h'.2.2⟩]

/-- The renormalized extension commutes with negating the function. -/
@[simp]
theorem renormalizedExtension_neg :
    renormalizedExtension (-f) μ a k w = -renormalizedExtension f μ a k w := by
  simpa using renormalizedExtension_smul (f := f) (μ := μ) (a := a) (k := k) (w := w) (-1)

/-- A continuous linear map of values commutes with taking renormalized extensions. -/
theorem mapCLM_renormalizedExtension [CompleteSpace F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (L : F →L[ℝ] G)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ) :
    mapCLM L (renormalizedExtension f μ a k w) =
      renormalizedExtension (fun x ↦ L (f x)) μ a k w := by
  by_cases h : k + 1 ≤ n ∧ ∀ᶠ x in 𝓝 a, w x = 1
  swap
  · rw [renormalizedExtension_eq_zero fun h' ↦ h ⟨h'.1, h'.2.2⟩,
      renormalizedExtension_eq_zero fun h' ↦ h ⟨h'.1, h'.2.2⟩, map_zero]
  obtain ⟨hk, hw⟩ := h
  have hLf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • L (f x)) Ω μ := by
    simpa only [Function.comp_def, map_smul] using L.locallyIntegrableOn_comp hf
  ext φ
  rw [mapCLM_apply, renormalizedExtension_apply hk hf hw, renormalizedExtension_apply hk hLf hw,
    ← L.integral_comp_comm (integrable_sub_mul_taylorPolynomial_smul hk hf hw φ)]
  simp only [map_smul]

/-- **The renormalized extension with one subtraction**, on a test function: only the value of the
test function at `a` is subtracted. -/
theorem renormalizedExtension_zero_apply (hn : 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ • f x) Ω μ) (hw : ∀ᶠ x in 𝓝 a, w x = 1)
    (φ : 𝓓^{n}(Ω, ℝ)) :
    renormalizedExtension f μ a 0 w φ = ∫ x, (φ x - w x * φ a) • f x ∂μ := by
  simp [renormalizedExtension_apply (k := 0) (by simpa using hn) (by simpa using hf) hw]

/-- The integrand of the renormalized extension with one subtraction is integrable. -/
theorem integrable_sub_mul_apply_smul (hn : 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ • f x) Ω μ) (hw : ∀ᶠ x in 𝓝 a, w x = 1)
    (φ : 𝓓^{n}(Ω, ℝ)) : Integrable (fun x ↦ (φ x - w x * φ a) • f x) μ := by
  simpa using integrable_sub_mul_taylorPolynomial_smul (k := 0) (by simpa using hn)
    (by simpa using hf) hw φ

/-- **The renormalized extension extends `f`.** On a test function supported away from `a`, the
renormalized extension is integration against `f`. -/
theorem renormalizedExtension_apply_of_notMem_tsupport (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) {φ : 𝓓^{n}(Ω, ℝ)} (hφ : a ∉ tsupport φ) :
    renormalizedExtension f μ a k w φ = ∫ x, φ x • f x ∂μ := by
  rw [renormalizedExtension_apply hk hf hw,
    (notMem_tsupport_iff_eventuallyEq.1 hφ).taylorPolynomial_eq, taylorPolynomial_zero_right]
  simp

/-- **The renormalized extension extends `f`.** The restriction of the renormalized extension to an
open set `Ω' ≤ Ω` not containing `a` is the regular distribution of `f` on `Ω'`. -/
theorem restrictCLM_renormalizedExtension (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) {Ω' : Opens E} (hΩ' : Ω' ≤ Ω) (ha : a ∉ Ω') :
    (restrictCLM (renormalizedExtension f μ a k w) : 𝓓'^{n}(Ω', F)) = ofFun Ω' f μ n := by
  have := finiteDimensional_of_eventually_eq_one hw
  ext φ
  have hφ : tsupport (TestFunction.monoCLM ℝ φ : 𝓓^{n}(Ω, ℝ)) ⊆ Ω' := by
    rw [TestFunction.coe_monoCLM_of_le le_rfl hΩ']
    exact φ.tsupport_subset
  rw [restrictCLM_apply, renormalizedExtension_apply_of_notMem_tsupport hk hf hw fun h ↦ ha (hφ h),
    ofFun_apply (hf.of_norm_sub_pow_smul hΩ' ha), TestFunction.coe_monoCLM_of_le le_rfl hΩ']

/-- **Changing the cutoff.** Two renormalized extensions of `f` of the same order, with cutoffs `w`
and `w'`, differ by `(R_w - R_{w'}) φ = ∫ (w' - w) T^k_a φ f`. Expanding `T^k_a φ` shows that this
depends only on the derivatives of `φ` at `a` of order at most `k`. -/
theorem renormalizedExtension_sub_renormalizedExtension_apply (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) (hw' : ∀ᶠ x in 𝓝 a, w' x = 1) (φ : 𝓓^{n}(Ω, ℝ)) :
    (renormalizedExtension f μ a k w - renormalizedExtension f μ a k w') φ =
      ∫ x, ((w' x - w x) * taylorPolynomial k φ a x) • f x ∂μ := by
  rw [sub_apply, renormalizedExtension_apply hk hf hw, renormalizedExtension_apply hk hf hw',
    ← integral_sub (integrable_sub_mul_taylorPolynomial_smul hk hf hw φ)
      (integrable_sub_mul_taylorPolynomial_smul hk hf hw' φ)]
  congr with x
  module

/-- **Changing the cutoff, one subtraction.** Two renormalized extensions of `f` with one Taylor
term subtracted differ by the multiple `(∫ (w' - w) f) δ_a` of the point mass at `a`. -/
theorem renormalizedExtension_zero_sub_renormalizedExtension_zero (hn : 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) (hw' : ∀ᶠ x in 𝓝 a, w' x = 1) :
    renormalizedExtension f μ a 0 w - renormalizedExtension f μ a 0 w' =
      mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (∫ x, (w' x - w x) • f x ∂μ)) (delta a) := by
  ext φ
  rw [renormalizedExtension_sub_renormalizedExtension_apply (by simpa using hn) (by simpa using hf)
    hw hw']
  simp [← integral_smul, mul_smul, smul_comm (φ a)]

/-- **The extensions of a function across a point.** A complex distribution `T` on `Ω` is given by
`f` away from `a` if and only if it differs from a renormalized extension of `f` by a finite linear
combination of iterated directional derivatives of the point mass at `a`. -/
theorem restrictCLM_eq_ofFun_iff_sub_renormalizedExtension_mem_span {f : E → ℂ}
    {w : 𝓓(Ω, ℝ)} {T : 𝓓'(Ω, ℂ)}
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) {Ω' : Opens E} (hΩ' : (Ω' : Set E) = (Ω : Set E) \ {a}) :
    (restrictCLM T : 𝓓'(Ω', ℂ)) = ofFun Ω' f μ ⊤ ↔
      T - renormalizedExtension f μ a k w ∈ Submodule.span ℂ (⋃ m : ℕ, range fun v : Fin m → E ↦
        ∂^{v} (mapCLM Complex.ofRealCLM (delta a) : 𝓓'(Ω, ℂ))) := by
  have hwa : w a ≠ 0 := by simp [hw.self_of_nhds]
  have := finiteDimensional_of_eventually_eq_one hw
  rw [← restrictCLM_renormalizedExtension (n := ⊤) le_top hf hw
      (fun x hx ↦ (hΩ'.subset hx).1) fun h ↦ (hΩ'.subset h).2 rfl,
    restrictCLM_eq_restrictCLM_iff_sub_mem_span
      (w.tsupport_subset (subset_tsupport _ hwa)) hΩ']

/-- **The renormalized extension of a locally integrable function.** If `f` is locally integrable on
all of `Ω`, its renormalized extension is its regular distribution minus the combination
`φ ↦ ∫ w T^k_a φ f` of derivatives of the point mass at `a`. -/
theorem renormalizedExtension_apply_of_locallyIntegrableOn (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn f Ω μ) (hw : ∀ᶠ x in 𝓝 a, w x = 1) (φ : 𝓓^{n}(Ω, ℝ)) :
    renormalizedExtension f μ a k w φ =
      ofFun Ω f μ n φ - ∫ x, (w x * taylorPolynomial k φ a x) • f x ∂μ := by
  have := finiteDimensional_of_eventually_eq_one hw
  have hf' : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ :=
    hf.continuousOn_smul Ω.isOpen.isLocallyClosed (by fun_prop)
  have hsub := (φ.integrable_smul hf).sub (integrable_sub_mul_taylorPolynomial_smul hk hf' hw φ)
  have hint : Integrable (fun x ↦ (w x * taylorPolynomial k φ a x) • f x) μ :=
    hsub.congr (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; module)
  rw [renormalizedExtension_apply hk hf' hw, ofFun_apply hf,
    ← integral_sub (φ.integrable_smul hf) hint]
  congr with x
  module

end Distribution
