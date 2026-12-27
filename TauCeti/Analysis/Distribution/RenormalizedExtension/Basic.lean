/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.Polynomial
public import TauCeti.Analysis.Distribution.OfFun
public import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Distribution.PointSupport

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
* `Distribution.restrictCLM_renormalizedExtension`: it extends `f`.
* `Distribution.renormalizedExtension_sub_apply`, `Distribution.renormalizedExtension_zero_sub`:
  the effect of changing the cutoff `w`; for `k = 0` it adds `(∫ (w' - w) f) δ_a`.
* `Distribution.restrictCLM_eq_ofFun_iff_sub_renormalizedExtension_mem_span`: the extensions of `f`
  are the distributions differing from `R_w` by a finite linear combination of derivatives of `δ_a`.
* `Distribution.renormalizedExtension_apply_of_locallyIntegrableOn`: the comparison with the regular
  distribution of `f`, when `f` is locally integrable.
* `TauCeti.exists_norm_sub_smul_taylorPolynomial_le`: the bound for `φ - w T^k_a φ`.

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

namespace TauCeti

open scoped Nat

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Taylor subtraction with a cutoff.** Let `w` be bounded and equal to one near `a`. The
remainder `u - w T^k_a u` of a function `u` of class `C^(k + 1)`, whose derivatives of order at most
`k + 1` are bounded by `M`, is at most `C M ‖x - a‖ ^ (k + 1)` for all `x`, with `C` independent
of `u`. -/
theorem exists_norm_sub_smul_taylorPolynomial_le {w : E → ℝ} {a : E} {W : ℝ}
    (hW : ∀ x, |w x| ≤ W) (hw : ∀ᶠ x in 𝓝 a, w x = 1) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (u : E → G) (M : ℝ), ContDiff ℝ (k + 1) u →
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ M) →
      ∀ x, ‖u x - w x • taylorPolynomial k u a x‖ ≤ C * M * ‖x - a‖ ^ (k + 1) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hw
  set r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ one_pos
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW a)
  refine ⟨1 + (1 + W) * ((k + 1) * r⁻¹ ^ (k + 1)), by positivity, fun u M hu hM x ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) a)
  have hrem : ‖u x - taylorPolynomial k u a x‖ ≤ M * ‖x - a‖ ^ (k + 1) := by
    have h := norm_map_add_sub_sum_iteratedFDeriv_le (n := k) (y := x - a)
      (fun t _ ↦ hu.contDiffAt) (fun t _ ↦ hM (k + 1) le_rfl (a + t • (x - a)))
    rw [add_sub_cancel, ← taylorPolynomial_apply] at h
    exact h.trans (div_le_self (by positivity) (mod_cast (k + 1).factorial_pos))
  have hcut : ‖(1 - w x) • taylorPolynomial k u a x‖ ≤
      (1 + W) * ((k + 1) * r⁻¹ ^ (k + 1)) * M * ‖x - a‖ ^ (k + 1) := by
    rcases lt_or_ge ‖x - a‖ r with hx | hx
    · rw [hball x (mem_ball_iff_norm.2 (hx.trans_le (min_le_left _ _))), sub_self, zero_smul,
        norm_zero]
      positivity
    · have hwx : ‖1 - w x‖ ≤ 1 + W := (norm_sub_le _ _).trans (by simpa using hW x)
      calc _ ≤ (1 + W) * ((k + 1) * M * (r⁻¹ * ‖x - a‖) ^ (k + 1)) := by
            rw [norm_smul]
            gcongr
            exact norm_taylorPolynomial_le_of_le_norm (fun j hj ↦ hM j (by lia) a) hr
              (min_le_right _ _) hx
        _ = _ := by rw [mul_pow]; ring
  calc _ = ‖(u x - taylorPolynomial k u a x) + (1 - w x) • taylorPolynomial k u a x‖ := by
        congr 1; module
    _ ≤ _ := (norm_add_le_of_le hrem hcut).trans_eq (by ring)

end TauCeti

namespace Distribution

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}
  {f : E → F} {μ : Measure E} {a : E} {k : ℕ} {w w' : 𝓓^{n}(Ω, ℝ)}

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- A test function equal to one near a point exists only in finite dimension. -/
private theorem finiteDimensional_of_eventually_eq_one (hw : ∀ᶠ x in 𝓝 a, w x = 1) :
    FiniteDimensional ℝ E :=
  (w.hasCompactSupport.eq_zero_or_finiteDimensional ℝ w.continuous).resolve_left fun h ↦ by
    simpa [h] using hw.self_of_nhds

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
  obtain ⟨C, hC, hbound⟩ := exists_norm_sub_smul_taylorPolynomial_le (G := ℝ)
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
zero. It depends on `w` (`Distribution.renormalizedExtension_sub_apply`). -/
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

omit [NormedSpace ℝ E] in
/-- A function `f` such that `‖x - a‖ ^ m • f x` is locally integrable on `Ω` is locally integrable
on every open subset of `Ω` not containing `a`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.of_norm_sub_pow_smul [LocallyCompactSpace E]
    {m : ℕ} (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ m • f x) Ω μ) {Ω' : Opens E}
    (hΩ' : Ω' ≤ Ω) (ha : a ∉ Ω') : LocallyIntegrableOn f Ω' μ := by
  have hne : ∀ x ∈ (Ω' : Set E), ‖x - a‖ ^ m ≠ 0 := fun x hx ↦
    pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ha (h ▸ hx)))
  have hc : ContinuousOn (fun x ↦ (‖x - a‖ ^ m)⁻¹) (Ω' : Set E) :=
    ContinuousOn.inv₀ (by fun_prop) hne
  refine ((hf.mono_set hΩ').continuousOn_smul Ω'.isOpen.isLocallyClosed hc).congr ?_
  filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with x hx
  rw [inv_smul_smul₀ (hne x hx)]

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

/-- **Changing the cutoff.** Two renormalized extensions of `f` of the same order differ by a
combination of the derivatives at `a` of the test function of order at most `k`, the coefficients
being moments of `(w' - w) f`. -/
theorem renormalizedExtension_sub_apply (hk : k + 1 ≤ n)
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
theorem renormalizedExtension_zero_sub (hn : 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ • f x) Ω μ)
    (hw : ∀ᶠ x in 𝓝 a, w x = 1) (hw' : ∀ᶠ x in 𝓝 a, w' x = 1) :
    renormalizedExtension f μ a 0 w - renormalizedExtension f μ a 0 w' =
      mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (∫ x, (w' x - w x) • f x ∂μ)) (delta a) := by
  ext φ
  rw [renormalizedExtension_sub_apply (by simpa using hn) (by simpa using hf) hw hw']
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
