/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.Polynomial
public import TauCeti.Analysis.Distribution.OfFun
public import TauCeti.Analysis.Distribution.RenormalizedExtension.Cutoff
public import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Distribution.PointSupport
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Renormalized extensions of functions across a submanifold

Let `f` be a function on an open set `Ω` with a singularity along a closed subset `S` of `Ω`, too
strong for `f` to be locally integrable. The integral `∫ φ f` converges for test functions `φ`
supported away from `S`, but not for all `φ`. Taylor subtraction gives it a value. Let `r` be a
continuous map on `Ω` whose fixed points are the points of `S`, and suppose that
`‖x - r x‖ ^ (k + 1) f` is locally integrable. Choose a cutoff `w` equal to one near `S`
(`Distribution.IsRenormalizationCutoff`) and set

`R_w φ = ∫ (φ x - w x T^k_{r x} φ x) f x dx`,

where `T^k_y φ` is the Taylor polynomial of `φ` of degree `k` at `y`. The integral converges
absolutely, because `φ x - w x T^k_{r x} φ x` is `O(‖x - r x‖ ^ (k + 1))`, and it defines a
distribution `R_w` on `Ω`. If `r` is a retraction onto `S`, then `R_w` extends `f`.

Examples of `r` are the constant map `a`, for `S = {a}`; a linear projection, for a subspace;
the map `(x, y) ↦ (y, y)`, for the diagonal (`RenormalizedExtension/Diagonal.lean`); and the
retraction of a tubular neighbourhood `Ω` of a submanifold.

The extension depends on the choice of `w`. Changing `w` changes `R_w` by a distribution that
depends only on the derivatives of the test function of order at most `k` at the points `r x`. If
`r` is a retraction onto `S` at the points where `w` or the new cutoff `w'` is nonzero, this
distribution is supported in `S`; and if `r` is a retraction onto `S` where `w ≠ 0`, every extension
of `f` differs from `R_w` by a distribution supported in `S`. For a point `a`,
these are the combinations of derivatives of the point mass at `a`, with coefficients in the space
of values. So `R_w` is a choice of extension, not a value determined by `f`. In quantum
field theory this choice is the renormalization of a product of distributions at coinciding points,
in the approach of Epstein and Glaser.

## Main declarations

* `Distribution.renormalizedExtension Ω f μ r k w n`: the distribution `R_w`, of order at most `n`.
* `Distribution.integrable_sub_mul_taylorPolynomial_smul`: the Taylor-subtracted integrand is
  integrable.
* `Distribution.renormalizedExtension_apply`: the integral formula for `R_w`, and
  `Distribution.renormalizedExtension_zero_apply`, the case `k = 0`.
* `Distribution.renormalizedExtension_congr_ae`, `Distribution.renormalizedExtension_add`,
  `Distribution.renormalizedExtension_smul`, `Distribution.mapCLM_renormalizedExtension`: it depends
  only on the class of `f` almost everywhere, and linearly on `f`.
* `Distribution.renormalizedExtension_apply_of_iteratedFDeriv_eq_zero`: on test functions whose
  derivatives of order at most `k` vanish at the points `r x` with `w x ≠ 0` (for instance along
  `S`, when `r` is a retraction), it is integration against `f`.
* `Distribution.restrictCLM_renormalizedExtension`: it extends `f`; and
  `Distribution.exists_forall_restrictCLM_eq_ofFun`: so extensions exist, for every continuous
  retraction `r`.
* `Distribution.renormalizedExtension_sub_renormalizedExtension_apply`,
  `Distribution.renormalizedExtension_zero_sub_renormalizedExtension_zero`: the effect of changing
  the cutoff `w`; for a point `a` and `k = 0`, `R_w - R_{w'} = (∫ (w' - w) f) δ_a`.
* `Distribution.restrictCLM_eq_ofFun_iff_dsupport_sub_renormalizedExtension_subset`: if `r` is a
  retraction, the extensions of `f` are the distributions differing from `R_w` by a distribution
  supported in `S`.
* `Distribution.restrictCLM_eq_ofFun_iff_sub_renormalizedExtension_mem_span`: for a point `a`, they
  differ from `R_w` by a finite linear combination of derivatives of `δ_a`.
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
  {f : E → F} {μ : Measure E} {r : E → E} {a : E} {k : ℕ} {w w' : E → ℝ}

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The functions `φ` supported in a compact set `K ⊆ Ω`, and their subtracted Taylor polynomials
`x ↦ w x * T^k_{r x} φ x`, vanish outside a common compact set `L ⊆ Ω`. -/
private theorem exists_isCompact_forall_notMem (hw : IsRenormalizationCutoff Ω r w) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ L : Set E, IsCompact L ∧ L ⊆ Ω ∧ ∀ φ : E → ℝ, (∀ x ∉ K, φ x = 0) →
      ∀ x ∉ L, φ x = 0 ∧ w x * taylorPolynomial k φ (r x) x = 0 := by
  obtain ⟨L, hL, hLΩ, h⟩ := hw.exists_isCompact K hK hKΩ
  refine ⟨K ∪ L, hK.union hL, union_subset hKΩ hLΩ, fun φ hφ x hx ↦
    ⟨hφ x fun h' ↦ hx (.inl h'), ?_⟩⟩
  by_cases hrx : r x ∈ K
  · rw [not_not.1 fun hwx ↦ hx (.inr (h x hrx hwx)), zero_mul]
  · have hφ0 : φ =ᶠ[𝓝 (r x)] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hrx] with y hy using hφ y hy
    rw [hφ0.taylorPolynomial_eq, taylorPolynomial_zero_right, Pi.zero_apply, mul_zero]

/-- On a compact set `L ⊆ Ω`, the Taylor-subtracted function `φ x - w x * T^k_{r x} φ x` is
`‖x - r x‖ ^ (k + 1)` times a measurable function, bounded by the derivatives of `φ` of order at
most `k + 1`. -/
private theorem exists_aestronglyMeasurable_and_norm_le (hw : IsRenormalizationCutoff Ω r w)
    {L : Set E} (hL : IsCompact L) (hLΩ : L ⊆ Ω) :
    ∃ C, 0 ≤ C ∧ ∀ (φ : E → ℝ) (M : ℝ), ContDiff ℝ (k + 1) φ →
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M) →
      ∃ g : E → ℝ, AEStronglyMeasurable g (μ.restrict L) ∧ (∀ x ∈ L, ‖g x‖ ≤ C * M) ∧
        ∀ x ∈ L, φ x - w x * taylorPolynomial k φ (r x) x = g x * ‖x - r x‖ ^ (k + 1) := by
  obtain ⟨W, hW⟩ := hL.exists_bound_of_continuousOn (hw.continuousOn.mono hLΩ)
  obtain ⟨δ, hδ, hδ1, hδw⟩ := hw.exists_pos_forall_eq_one_of_norm_sub_lt hL hLΩ
  refine ⟨1 + (1 + |W|) * ((k + 1) * δ⁻¹ ^ (k + 1)), by positivity, fun φ M hφ hM ↦
    ⟨fun x ↦ (φ x - w x * taylorPolynomial k φ (r x) x) / ‖x - r x‖ ^ (k + 1), ?_,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hrL : ContinuousOn r L := hw.continuousOn_map.mono hLΩ
    have hT : ContinuousOn (fun x ↦ taylorPolynomial k φ (r x) x) L :=
      ((hφ.of_le (by norm_cast; lia)).continuous_taylorPolynomial (m := k)).comp_continuousOn
        (hrL.prodMk continuousOn_id)
    exact (((hφ.continuous.continuousOn.sub ((hw.continuousOn.mono hLΩ).mul hT)).aemeasurable
      hL.measurableSet).div (((continuousOn_id.sub hrL).norm.pow _).aemeasurable
      hL.measurableSet)).aestronglyMeasurable
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) x)
    rw [norm_div, norm_pow, norm_norm]
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (hφ.norm_sub_smul_taylorPolynomial_le hM hδ hδ1 ((hW x hx).trans (le_abs_self W))
        (hδw x hx))
  · rcases eq_or_ne x (r x) with h | h
    · simp [← h, hδw x hx (by simpa [← h] using hδ)]
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 h)))]

/-- The integrand of the renormalized extension is integrable, and its integral is controlled by the
seminorms of the test function up to order `k + 1`, uniformly over test functions supported in a
compact set `K ⊆ Ω`. -/
private theorem exists_integrable_and_norm_integral_le (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω r w) {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    ∃ C, 0 ≤ C ∧ ∀ φ : 𝓓^{n}_{K}(E, ℝ),
      Integrable (fun x ↦ (φ x - w x * taylorPolynomial k φ (r x) x) • f x) μ ∧
      ‖∫ x, (φ x - w x * taylorPolynomial k φ (r x) x) • f x ∂μ‖ ≤
        C * ((Finset.range (k + 2)).sup fun i ↦ N[ℝ]_{K, n, i}) φ := by
  obtain ⟨L, hL, hLΩ, hsupp⟩ := exists_isCompact_forall_notMem (k := k) hw K.isCompact hK
  obtain ⟨C, hC, h⟩ := exists_aestronglyMeasurable_and_norm_le (μ := μ) (k := k) hw hL hLΩ
  have hfL : IntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) L μ :=
    hf.integrableOn_compact_subset hLΩ hL
  refine ⟨C * ∫ x in L, ‖‖x - r x‖ ^ (k + 1) • f x‖ ∂μ, by positivity, fun φ ↦ ?_⟩
  set M := ((Finset.range (k + 2)).sup fun i ↦ N[ℝ]_{K, n, i}) φ
  obtain ⟨g, hg_meas, hg_le, hg_eq⟩ := h φ M (φ.contDiff.of_le (mod_cast hk)) fun j hj x ↦
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ
      ((mod_cast hj : (j : ℕ∞) ≤ k + 1).trans hk)).trans
      (Seminorm.le_finset_sup_apply (p := fun i ↦ N[ℝ]_{K, n, i}) (s := Finset.range (k + 2))
        (x := φ) (i := j) (Finset.mem_range.2 (by lia)))
  have hzero : ∀ x ∉ L, (φ x - w x * taylorPolynomial k φ (r x) x) • f x = 0 := fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ := hsupp φ (fun y hy ↦ φ.zero_on_compl hy) x hx
    rw [h₁, h₂, sub_zero, zero_smul]
  constructor
  · rw [← integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.2 hzero)]
    refine IntegrableOn.congr_fun (hfL.bdd_smul (C * M) hg_meas
      (ae_restrict_of_forall_mem hL.measurableSet hg_le)) (fun x hx ↦ ?_) hL.measurableSet
    simp only [hg_eq x hx, mul_smul, Pi.smul_apply']
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, mul_right_comm,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hfL.norm.const_mul _)
      (ae_restrict_of_forall_mem hL.measurableSet fun x hx ↦ ?_)
    rw [hg_eq x hx, mul_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hg_le x hx) (norm_nonneg _)

/-- **The Taylor-subtracted integrand is integrable.** -/
theorem integrable_sub_mul_taylorPolynomial_smul (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω r w) (φ : 𝓓^{n}(Ω, ℝ)) :
    Integrable (fun x ↦ (φ x - w x * taylorPolynomial k φ (r x) x) • f x) μ := by
  obtain ⟨C, -, hC⟩ := exists_integrable_and_norm_integral_le hk hf hw
    (K := ⟨tsupport φ, φ.hasCompactSupport⟩) φ.tsupport_subset
  exact (hC (.of_support_subset φ.contDiff (subset_tsupport φ))).1

/-- The integral formula for the renormalized extension defines a distribution. -/
private theorem exists_forall_apply_eq_integral (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω r w) :
    ∃ T : 𝓓'^{n}(Ω, F), ∀ φ : 𝓓^{n}(Ω, ℝ),
      T φ = ∫ x, (φ x - w x * taylorPolynomial k φ (r x) x) • f x ∂μ := by
  have hint := integrable_sub_mul_taylorPolynomial_smul hk hf hw
  have hcd (φ : 𝓓^{n}(Ω, ℝ)) (y : E) : ContDiffAt ℝ k φ y :=
    φ.contDiff.contDiffAt.of_le (mod_cast le_self_add.trans hk)
  have hadd (φ ψ : 𝓓^{n}(Ω, ℝ)) :
      ∫ x, ((φ + ψ) x - w x * taylorPolynomial k ⇑(φ + ψ) (r x) x) • f x ∂μ =
        ∫ x, (φ x - w x * taylorPolynomial k φ (r x) x) • f x ∂μ +
          ∫ x, (ψ x - w x * taylorPolynomial k ψ (r x) x) • f x ∂μ := by
    rw [← integral_add (hint φ) (hint ψ)]
    congr with x
    rw [FunLike.coe_add, taylorPolynomial_add (hcd φ _) (hcd ψ _), Pi.add_apply, Pi.add_apply]
    module
  have hsmul (c : ℝ) (φ : 𝓓^{n}(Ω, ℝ)) :
      ∫ x, ((c • φ) x - w x * taylorPolynomial k ⇑(c • φ) (r x) x) • f x ∂μ =
        c • ∫ x, (φ x - w x * taylorPolynomial k φ (r x) x) • f x ∂μ := by
    rw [← integral_smul]
    congr with x
    rw [FunLike.coe_smul, taylorPolynomial_const_smul c (hcd φ _), Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    module
  refine ⟨TestFunction.mkCLM ℝ
    (fun φ ↦ ∫ x, (φ x - w x * taylorPolynomial k φ (r x) x) • f x ∂μ) hadd hsmul
    fun K hK ↦ ?_, fun φ ↦ rfl⟩
  obtain ⟨C, hC0, hC⟩ := exists_integrable_and_norm_integral_le hk hf hw hK
  exact (ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ
    (fun φ : 𝓓^{n}_{K}(E, ℝ) ↦ ∫ x, (φ x - w x * taylorPolynomial k φ (r x) x) • f x ∂μ)
    (fun φ ψ ↦ hadd (.ofSupportedIn hK φ) (.ofSupportedIn hK ψ))
    (fun c φ ↦ hsmul c (.ofSupportedIn hK φ))
    ⟨_, C, hC0, fun φ ↦ (hC φ).2⟩).continuous

open Classical in
/-- The **renormalized extension** of a function `f` on `Ω` across the fixed points of `r`, with
Taylor subtraction of degree `k` and cutoff `w`: the distribution

`φ ↦ ∫ (φ x - w x * T^k_{r x} φ x) • f x ∂μ`

on `Ω`, where `T^k_y φ` is the Taylor polynomial of `φ` of degree `k` at `y`
(`Distribution.renormalizedExtension_apply`). It is defined when `‖x - r x‖ ^ (k + 1) • f x` is
locally integrable on `Ω`, the function `w` is a cutoff for `r`, and `k + 1 ≤ n`; otherwise it is
zero. It depends on `w` (`Distribution.renormalizedExtension_sub_renormalizedExtension_apply`). -/
def renormalizedExtension (Ω : Opens E) (f : E → F) (μ : Measure E) (r : E → E) (k : ℕ) (w : E → ℝ)
    (n : ℕ∞) : 𝓓'^{n}(Ω, F) :=
  if h : k + 1 ≤ n ∧ LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ ∧
      IsRenormalizationCutoff Ω r w then
    (exists_forall_apply_eq_integral h.1 h.2.1 h.2.2).choose
  else 0

/-- **The renormalized extension on a test function.** -/
theorem renormalizedExtension_apply (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω r w) (φ : 𝓓^{n}(Ω, ℝ)) :
    renormalizedExtension Ω f μ r k w n φ =
      ∫ x, (φ x - w x * taylorPolynomial k φ (r x) x) • f x ∂μ := by
  rw [renormalizedExtension, dite_eq_left ⟨hk, hf, hw⟩]
  exact (exists_forall_apply_eq_integral hk hf hw).choose_spec φ

/-- The renormalized extension is zero when its defining hypotheses fail. -/
theorem renormalizedExtension_eq_zero
    (h : ¬ (k + 1 ≤ n ∧ LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ ∧
      IsRenormalizationCutoff Ω r w)) :
    renormalizedExtension Ω f μ r k w n = 0 :=
  dite_eq_right h

/-- The renormalized extension of `f` depends only on the class of `f` almost everywhere on `Ω`. -/
theorem renormalizedExtension_congr_ae {g : E → F} (h : f =ᵐ[μ.restrict Ω] g) :
    renormalizedExtension Ω f μ r k w n = renormalizedExtension Ω g μ r k w n := by
  have hfg : (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) =ᵐ[μ.restrict Ω]
      fun x ↦ ‖x - r x‖ ^ (k + 1) • g x := h.mono fun x hx ↦ by simp only [hx]
  by_cases hf : k + 1 ≤ n ∧ LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ ∧
      IsRenormalizationCutoff Ω r w
  · obtain ⟨hk, hf, hw⟩ := hf
    ext φ
    rw [renormalizedExtension_apply hk hf hw, renormalizedExtension_apply hk (hf.congr hfg) hw]
    -- Both integrands vanish off `Ω`.
    obtain ⟨L, -, hLΩ, hL⟩ :=
      exists_isCompact_forall_notMem (k := k) hw φ.hasCompactSupport φ.tsupport_subset
    have hzero (u : E → F) (x : E) (hx : x ∉ (Ω : Set E)) :
        (φ x - w x * taylorPolynomial k φ (r x) x) • u x = 0 := by
      obtain ⟨h₁, h₂⟩ := hL φ (fun _ ↦ image_eq_zero_of_notMem_tsupport) x fun h ↦ hx (hLΩ h)
      rw [h₁, h₂, sub_zero, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero f),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero g)]
    exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])
  · rw [renormalizedExtension_eq_zero hf, renormalizedExtension_eq_zero fun hg ↦
      hf ⟨hg.1, hg.2.1.congr hfg.symm, hg.2.2⟩]

/-- The renormalized extension of the zero function is zero. -/
@[simp]
theorem renormalizedExtension_zero_left : renormalizedExtension Ω (0 : E → F) μ r k w n = 0 := by
  by_cases h : k + 1 ≤ n ∧
      LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • (0 : E → F) x) Ω μ ∧
        IsRenormalizationCutoff Ω r w
  · ext φ
    simp [renormalizedExtension_apply h.1 h.2.1 h.2.2]
  · exact renormalizedExtension_eq_zero h

/-- The renormalized extension is additive in the function. -/
@[simp]
theorem renormalizedExtension_add {g : E → F}
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hg : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • g x) Ω μ) :
    renormalizedExtension Ω (f + g) μ r k w n =
      renormalizedExtension Ω f μ r k w n + renormalizedExtension Ω g μ r k w n := by
  by_cases h : k + 1 ≤ n ∧ IsRenormalizationCutoff Ω r w
  · obtain ⟨hk, hw⟩ := h
    have hfg : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • (f + g) x) Ω μ := by
      have hfun : (fun x ↦ ‖x - r x‖ ^ (k + 1) • (f + g) x) =
          (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) + fun x ↦ ‖x - r x‖ ^ (k + 1) • g x := by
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
  · have h0 (u : E → F) : renormalizedExtension Ω u μ r k w n = 0 :=
      renormalizedExtension_eq_zero fun h' ↦ h ⟨h'.1, h'.2.2⟩
    rw [h0, h0, h0, add_zero]

/-- The renormalized extension commutes with multiplying the function by a constant. -/
@[simp]
theorem renormalizedExtension_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) :
    renormalizedExtension Ω (c • f) μ r k w n = c • renormalizedExtension Ω f μ r k w n := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hiff : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • (c • f) x) Ω μ ↔
      LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ := by
    have hfun : (fun x ↦ ‖x - r x‖ ^ (k + 1) • (c • f) x) =
        c • fun x ↦ ‖x - r x‖ ^ (k + 1) • f x := by
      ext x
      exact smul_comm _ c _
    rw [hfun, locallyIntegrableOn_smul_iff, or_iff_right hc]
  by_cases h : k + 1 ≤ n ∧ LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ ∧
      IsRenormalizationCutoff Ω r w
  · obtain ⟨hk, hf, hw⟩ := h
    ext φ
    rw [smul_apply, renormalizedExtension_apply hk (hiff.2 hf) hw,
      renormalizedExtension_apply hk hf hw, ← integral_smul]
    congr with x
    exact smul_comm _ c _
  · rw [renormalizedExtension_eq_zero h, smul_zero,
      renormalizedExtension_eq_zero fun h' ↦ h ⟨h'.1, hiff.1 h'.2.1, h'.2.2⟩]

/-- The renormalized extension commutes with negating the function. -/
@[simp]
theorem renormalizedExtension_neg :
    renormalizedExtension Ω (-f) μ r k w n = -renormalizedExtension Ω f μ r k w n := by
  simpa using renormalizedExtension_smul (Ω := Ω) (n := n) (f := f) (μ := μ) (r := r) (k := k)
    (w := w) (-1 : ℝ)

/-- A continuous linear map of values commutes with taking renormalized extensions. -/
theorem mapCLM_renormalizedExtension [CompleteSpace F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (L : F →L[ℝ] G)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ) :
    mapCLM L (renormalizedExtension Ω f μ r k w n) =
      renormalizedExtension Ω (fun x ↦ L (f x)) μ r k w n := by
  by_cases h : k + 1 ≤ n ∧ IsRenormalizationCutoff Ω r w
  swap
  · rw [renormalizedExtension_eq_zero fun h' ↦ h ⟨h'.1, h'.2.2⟩,
      renormalizedExtension_eq_zero fun h' ↦ h ⟨h'.1, h'.2.2⟩, map_zero]
  obtain ⟨hk, hw⟩ := h
  have hLf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • L (f x)) Ω μ := by
    simpa only [Function.comp_def, map_smul] using L.locallyIntegrableOn_comp hf
  ext φ
  rw [mapCLM_apply, renormalizedExtension_apply hk hf hw, renormalizedExtension_apply hk hLf hw,
    ← L.integral_comp_comm (integrable_sub_mul_taylorPolynomial_smul hk hf hw φ)]
  simp only [map_smul]

/-- **The renormalized extension with one subtraction**, on a test function `φ`: only the value of
`φ` at `r x` is subtracted. -/
theorem renormalizedExtension_zero_apply (hn : 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ • f x) Ω μ) (hw : IsRenormalizationCutoff Ω r w)
    (φ : 𝓓^{n}(Ω, ℝ)) :
    renormalizedExtension Ω f μ r 0 w n φ = ∫ x, (φ x - w x * φ (r x)) • f x ∂μ := by
  simp [renormalizedExtension_apply (k := 0) (by simpa using hn) (by simpa using hf) hw]

/-- The integrand of the renormalized extension with one subtraction is integrable. -/
theorem integrable_sub_mul_apply_smul (hn : 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ • f x) Ω μ) (hw : IsRenormalizationCutoff Ω r w)
    (φ : 𝓓^{n}(Ω, ℝ)) : Integrable (fun x ↦ (φ x - w x * φ (r x)) • f x) μ := by
  simpa using integrable_sub_mul_taylorPolynomial_smul (k := 0) (by simpa using hn)
    (by simpa using hf) hw φ

/-- If the derivatives of order at most `k` of a test function `φ` vanish at the points `r x` with
`w x ≠ 0`, then the renormalized extension of `f` pairs `φ` with `f` by integration. -/
theorem renormalizedExtension_apply_of_iteratedFDeriv_eq_zero (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω r w) {φ : 𝓓^{n}(Ω, ℝ)}
    (hφ : ∀ x ∈ Ω, w x ≠ 0 → ∀ j ≤ k, iteratedFDeriv ℝ j φ (r x) = 0) :
    renormalizedExtension Ω f μ r k w n φ = ∫ x, φ x • f x ∂μ := by
  obtain ⟨L, -, hLΩ, hL⟩ :=
    exists_isCompact_forall_notMem (k := k) hw φ.hasCompactSupport φ.tsupport_subset
  rw [renormalizedExtension_apply hk hf hw]
  congr with x
  have h : w x * taylorPolynomial k φ (r x) x = 0 := by
    by_cases hxΩ : x ∈ Ω
    · rw [mul_eq_zero, or_iff_not_imp_left]
      intro hx
      rw [taylorPolynomial_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [hφ x hxΩ hx j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    · exact (hL φ (fun _ ↦ image_eq_zero_of_notMem_tsupport) x fun h ↦ hxΩ (hLΩ h)).2
  rw [h, sub_zero]

/-- **The renormalized extension extends `f`.** Let `r` be a retraction onto its fixed points, at
least where `w` does not vanish. On a test function supported away from the fixed points of `r`, the
renormalized extension is integration against `f`. -/
theorem renormalizedExtension_apply_of_forall_mem_tsupport (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω r w) (hr : ∀ x ∈ Ω, w x ≠ 0 → r (r x) = r x) {φ : 𝓓^{n}(Ω, ℝ)}
    (hφ : ∀ x ∈ tsupport φ, r x ≠ x) :
    renormalizedExtension Ω f μ r k w n φ = ∫ x, φ x • f x ∂μ :=
  renormalizedExtension_apply_of_iteratedFDeriv_eq_zero hk hf hw fun x hxΩ hx _ _ ↦
    image_eq_zero_of_notMem_tsupport fun h ↦
      hφ _ (tsupport_iteratedFDeriv_subset _ h) (hr x hxΩ hx)

/-- **The renormalized extension extends `f`.** Let `r` be a retraction onto its fixed points, at
least where `w` does not vanish. The restriction of the renormalized extension to an open set
`Ω' ≤ Ω` without fixed points of `r` is the regular distribution of `f` on `Ω'`. -/
theorem restrictCLM_renormalizedExtension (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω r w) (hr : ∀ x ∈ Ω, w x ≠ 0 → r (r x) = r x) {Ω' : Opens E}
    (hΩ' : Ω' ≤ Ω) (hrΩ' : ∀ x ∈ Ω', r x ≠ x) :
    (restrictCLM (renormalizedExtension Ω f μ r k w n) : 𝓓'^{n}(Ω', F)) = ofFun Ω' f μ n := by
  ext φ
  obtain _ | _ := TestFunction.finiteDimensional_or_subsingleton Ω' ℝ n
  swap
  · simp [Subsingleton.elim φ 0]
  have hφ : tsupport (TestFunction.monoCLM ℝ φ : 𝓓^{n}(Ω, ℝ)) ⊆ Ω' := by
    rw [TestFunction.coe_monoCLM_of_le le_rfl hΩ']
    exact φ.tsupport_subset
  have hfΩ' : LocallyIntegrableOn f Ω' μ :=
    hf.of_continuousOn_smul hΩ' Ω'.isOpen.isLocallyClosed
      ((continuousOn_id.sub (hw.continuousOn_map.mono hΩ')).norm.pow _) fun x hx ↦
        pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hrΩ' x hx).symm))
  rw [restrictCLM_apply, renormalizedExtension_apply_of_forall_mem_tsupport hk hf hw hr
    fun x hx ↦ hrΩ' x (hφ hx), ofFun_apply hfΩ', TestFunction.coe_monoCLM_of_le le_rfl hΩ']

/-- **Extensions across a retract exist.** Let `r` be a continuous retraction of `Ω` onto its fixed
points. A function `f` such that `‖x - r x‖ ^ (k + 1) f x` is locally integrable on `Ω` is the
restriction, to every open subset of `Ω` without fixed points of `r`, of one distribution on `Ω`. -/
theorem exists_forall_restrictCLM_eq_ofFun (hk : k + 1 ≤ n)
    (hr : ContinuousOn r Ω) (hrr : ∀ x ∈ Ω, r (r x) = r x)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ) :
    ∃ T : 𝓓'^{n}(Ω, F), ∀ Ω' : Opens E, Ω' ≤ Ω → (∀ x ∈ Ω', r x ≠ x) →
      (restrictCLM T : 𝓓'^{n}(Ω', F)) = ofFun Ω' f μ n := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- In infinite dimension all test functions, hence all distributions, are zero.
    refine ⟨0, fun Ω' _ _ ↦ ?_⟩
    ext φ
    simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]
  have := FiniteDimensional.proper ℝ E
  obtain ⟨w, hw⟩ := hr.exists_isRenormalizationCutoff
  exact ⟨renormalizedExtension Ω f μ r k w n, fun Ω' hΩ' hrΩ' ↦
    restrictCLM_renormalizedExtension hk hf hw (fun x hx _ ↦ hrr x hx) hΩ' hrΩ'⟩

/-- **Changing the cutoff.** Two renormalized extensions of `f` of the same order, with cutoffs `w`
and `w'`, differ by `(R_w - R_{w'}) φ = ∫ (w' x - w x) T^k_{r x} φ x f x`. This depends only on the
derivatives of `φ` of order at most `k` at the points `r x`. -/
theorem renormalizedExtension_sub_renormalizedExtension_apply (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω r w) (hw' : IsRenormalizationCutoff Ω r w')
    (φ : 𝓓^{n}(Ω, ℝ)) :
    (renormalizedExtension Ω f μ r k w n - renormalizedExtension Ω f μ r k w' n) φ =
      ∫ x, ((w' x - w x) * taylorPolynomial k φ (r x) x) • f x ∂μ := by
  rw [sub_apply, renormalizedExtension_apply hk hf hw, renormalizedExtension_apply hk hf hw',
    ← integral_sub (integrable_sub_mul_taylorPolynomial_smul hk hf hw φ)
      (integrable_sub_mul_taylorPolynomial_smul hk hf hw' φ)]
  congr with x
  module

/-- **The extensions of a function across a closed set.** Let `r` be a retraction onto its fixed
points, at least where `w` does not vanish, and let `S` be a closed set containing the fixed points
of `r` in `Ω`. A distribution `T` on `Ω` is given by `f` on `Ω \ S` if and only if it differs from a
renormalized extension of `f` by a distribution supported in `S`. -/
theorem restrictCLM_eq_ofFun_iff_dsupport_sub_renormalizedExtension_subset (hk : k + 1 ≤ n)
    {T : 𝓓'^{n}(Ω, F)} (hf : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω r w) (hr : ∀ x ∈ Ω, w x ≠ 0 → r (r x) = r x) {S : Set E}
    (hS : IsClosed S) (hrS : ∀ x ∈ Ω, r x = x → x ∈ S) {Ω' : Opens E}
    (hΩ' : (Ω' : Set E) = (Ω : Set E) \ S) :
    (restrictCLM T : 𝓓'^{n}(Ω', F)) = ofFun Ω' f μ n ↔
      dsupport (T - renormalizedExtension Ω f μ r k w n) ⊆ S := by
  rw [← restrictCLM_renormalizedExtension hk hf hw hr (fun x hx ↦ (hΩ'.subset hx).1)
      fun x hx h ↦ (hΩ'.subset hx).2 (hrS x (hΩ'.subset hx).1 h),
    restrictCLM_eq_restrictCLM_iff_dsupport_sub_subset hS hΩ']

/-- **The renormalized extension of a locally integrable function.** If `f` is locally integrable on
all of `Ω`, its renormalized extension is its regular distribution minus the distribution
`φ ↦ ∫ w x T^k_{r x} φ x f x`. -/
theorem renormalizedExtension_apply_of_locallyIntegrableOn (hk : k + 1 ≤ n)
    (hf : LocallyIntegrableOn f Ω μ) (hw : IsRenormalizationCutoff Ω r w) (φ : 𝓓^{n}(Ω, ℝ)) :
    renormalizedExtension Ω f μ r k w n φ =
      ofFun Ω f μ n φ - ∫ x, (w x * taylorPolynomial k φ (r x) x) • f x ∂μ := by
  obtain _ | _ := TestFunction.finiteDimensional_or_subsingleton Ω ℝ n
  swap
  · simp [Subsingleton.elim φ 0]
  have hf' : LocallyIntegrableOn (fun x ↦ ‖x - r x‖ ^ (k + 1) • f x) Ω μ :=
    hf.continuousOn_smul Ω.isOpen.isLocallyClosed
      ((continuousOn_id.sub hw.continuousOn_map).norm.pow _)
  have hsub := (φ.integrable_smul hf).sub (integrable_sub_mul_taylorPolynomial_smul hk hf' hw φ)
  have hint : Integrable (fun x ↦ (w x * taylorPolynomial k φ (r x) x) • f x) μ :=
    hsub.congr (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; module)
  rw [renormalizedExtension_apply hk hf' hw, ofFun_apply hf,
    ← integral_sub (φ.integrable_smul hf) hint]
  congr with x
  module

/-! ### Extensions across a point -/

/-- **Changing the cutoff, one subtraction at a point.** Two renormalized extensions of `f` across
the point `a` with one Taylor term subtracted differ by the multiple `(∫ (w' - w) f) δ_a` of the
point mass at `a`. -/
theorem renormalizedExtension_zero_sub_renormalizedExtension_zero (hn : 1 ≤ n)
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω (fun _ ↦ a) w)
    (hw' : IsRenormalizationCutoff Ω (fun _ ↦ a) w') :
    renormalizedExtension Ω f μ (fun _ ↦ a) 0 w n - renormalizedExtension Ω f μ (fun _ ↦ a) 0 w' n =
      mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (∫ x, (w' x - w x) • f x ∂μ)) (delta a) := by
  ext φ
  rw [renormalizedExtension_sub_renormalizedExtension_apply (by simpa using hn) (by simpa using hf)
    hw hw']
  simp [← integral_smul, mul_smul, smul_comm (φ a)]

/-- **The extensions of a function across a point.** A distribution `T` on `Ω` with values in a
normed space `F` is given by `f` away from `a` if and only if it differs from a renormalized
extension of `f` by a finite linear combination of iterated directional derivatives of the point
mass at `a` with coefficients in `F`. -/
theorem restrictCLM_eq_ofFun_iff_sub_renormalizedExtension_mem_span {T : 𝓓'(Ω, F)}
    (hf : LocallyIntegrableOn (fun x ↦ ‖x - a‖ ^ (k + 1) • f x) Ω μ)
    (hw : IsRenormalizationCutoff Ω (fun _ ↦ a) w) {Ω' : Opens E}
    (hΩ' : (Ω' : Set E) = (Ω : Set E) \ {a}) :
    (restrictCLM T : 𝓓'(Ω', F)) = ofFun Ω' f μ ⊤ ↔
      T - renormalizedExtension Ω f μ (fun _ ↦ a) k w ⊤ ∈
        Submodule.span ℝ (⋃ m : ℕ, range fun p : (Fin m → E) × F ↦
          mapCLM (ContinuousLinearMap.toSpanSingleton ℝ p.2) (∂^{p.1} (delta a : 𝓓'(Ω, ℝ)))) := by
  obtain _ | _ := TestFunction.finiteDimensional_or_subsingleton Ω ℝ ⊤
  swap
  · -- All distributions on `Ω` are zero.
    have hT : T = renormalizedExtension Ω f μ (fun _ ↦ a) k w ⊤ := by
      ext φ
      simp [Subsingleton.elim φ 0]
    rw [hT, sub_self]
    exact iff_of_true (restrictCLM_renormalizedExtension le_top hf hw (fun _ _ _ ↦ rfl)
      (fun x hx ↦ (hΩ'.subset hx).1) fun x hx h ↦ (hΩ'.subset hx).2 h.symm) (zero_mem _)
  rw [restrictCLM_eq_ofFun_iff_dsupport_sub_renormalizedExtension_subset le_top hf hw
    (fun _ _ _ ↦ rfl) isClosed_singleton (fun _ _ h ↦ h.symm) hΩ',
    dsupport_subset_singleton_iff_mem_span]

end Distribution
