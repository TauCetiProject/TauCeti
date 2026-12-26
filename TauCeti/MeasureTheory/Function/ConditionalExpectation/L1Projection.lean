/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
public import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Algebra.Order.Group.Lattice
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Conditional expectation on `L¹` for arbitrary measures

Mathlib's conditional expectation `MeasureTheory.condExpL1CLM` on `L¹(μ)` with respect to a
sub-σ-algebra `m` requires the trimmed measure `μ.trim hm` to be σ-finite. This file constructs the
conditional expectation `TauCeti.condExpL1Proj G hm μ` on `L¹(μ; G)` for an arbitrary measure
`μ` and an arbitrary sub-σ-algebra `m ≤ m0`, with values in a real Banach space `G`.

The starting point is the orthogonal projection `MeasureTheory.condExpL2` of `L²(μ; E)`, for a
Hilbert space `E` over `ℝ` or `ℂ`, onto the `m`-measurable classes. On every `m`-measurable set of
finite measure it is Mathlib's conditional expectation for the restricted measure
(`MeasureTheory.condExpL2_ae_eq_restrict_condExp_restrict`), which contracts the `L¹` seminorm. An
`m`-measurable class in `L²(μ; E)` vanishes off an `m`-measurable set on which the trimmed measure
is σ-finite, so these local bounds give the global contraction `∫⁻ ‖condExpL2 f‖ₑ ≤ ∫⁻ ‖f‖ₑ`
(`TauCeti.lintegral_eNorm_condExpL2_le`). In particular the projection of the indicator of a set of
finite measure is integrable, with `L¹` norm at most the measure of the set. As in Mathlib's
construction of `condExpL1CLM`, the projection of indicators then extends by
`MeasureTheory.L1.setToL1` to a contraction of `L¹(μ; G)`.

The result is the unique continuous linear map of `L¹(μ; G)` that takes values in `m`-measurable
classes and preserves integrals over `m`-measurable sets of *finite measure*
(`TauCeti.condExpL1Proj_eq_iff`). Integrals over `m`-measurable sets of infinite measure need not be
preserved: for Lebesgue measure on `ℝ` and the trivial σ-algebra, the only integrable constant is
zero, so the projection vanishes (`TauCeti.condExpL1Proj_bot`), although the integral of the
indicator of `[0, 1]` over `ℝ` is one. When `μ.trim hm` is σ-finite the projection is Mathlib's
`condExpL1CLM` (`TauCeti.condExpL1Proj_eq_condExpL1CLM`).

For a Hilbert space `E` it is also the unique continuous extension to `L¹(μ; E)` of the `L²`
projection on `L¹ ∩ L²` (`TauCeti.condExpL1Proj_toL1_ae_eq_condExpL2`,
`Continuous.eq_condExpL1Proj_of_forall_toL1_ae_eq_condExpL2`). For every Banach space `G` the
conditional expectation `P` satisfies the modulus inequality `‖P f‖ ≤ P ‖f‖` almost everywhere
(`TauCeti.normLp_condExpL1Proj_le`), because it is the extension to `L¹(μ; G)` of a positive
operator on `L¹(μ)`. For values in a Banach lattice it also satisfies `|P f| ≤ P |f|` for the
lattice absolute value (`TauCeti.abs_condExpL1Proj_le`), because it is positive.

## Main definitions

* `TauCeti.condExpL1Proj G hm μ`: the conditional expectation `L¹(μ; G) →L[ℝ] L¹(μ; G)` with
  respect to `m ≤ m0`, for an arbitrary measure `μ`.

## Main results

* `TauCeti.lintegral_eNorm_condExpL2_le`: the `L²` projection contracts the `L¹` seminorm, for
  values in a Hilbert space.
* `TauCeti.norm_condExpL1Proj_le`: the conditional expectation is a contraction.
* `TauCeti.setIntegral_condExpL1Proj` and `TauCeti.aestronglyMeasurable_condExpL1Proj`: it preserves
  integrals over `m`-measurable sets of finite measure and takes values in `m`-measurable classes.
* `TauCeti.condExpL1Proj_eq_iff`: these two properties characterize it.
* `TauCeti.ae_nonneg_of_forall_subset_setIntegral_nonneg` and
  `TauCeti.ae_le_of_forall_subset_setIntegral_le`: positivity and comparison of real functions from
  their set integrals over the `m`-measurable subsets of the pieces of a countable cover.
* `TauCeti.condExpL1Proj_of_aestronglyMeasurable`, `TauCeti.condExpL1Proj_condExpL1Proj` and
  `TauCeti.range_condExpL1Proj`: it is a projection onto the `m`-measurable classes.
* `TauCeti.condExpL1Proj_nonneg` and `TauCeti.condExpL1Proj_mono`: positivity, for values in an
  ordered Banach space.
* `ContinuousLinearMap.condExpL1Proj_compLp`: it commutes with continuous real-linear maps.
* `TauCeti.normLp_condExpL1Proj_le`: the modulus inequality `‖P f‖ ≤ P ‖f‖` for Banach-valued
  classes.
* `TauCeti.abs_condExpL1Proj_le`: the modulus inequality `|P f| ≤ P |f|` for values in a Banach
  lattice.
* `TauCeti.condExpL1Proj_condExpL1Proj_of_le`: the tower property for nested σ-algebras.
* `TauCeti.condExpL1Proj_eq_condExpL1CLM`: agreement with Mathlib's conditional expectation when the
  trimmed measure is σ-finite.
* `TauCeti.condExpL1Proj_toL1_ae_eq_condExpL2`: agreement with the `L²` projection on `L¹ ∩ L²`, for
  values in a Hilbert space.
* `Continuous.eq_condExpL1Proj_of_forall_toL1_ae_eq_condExpL2`: it is the only continuous map with
  this property.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §1.3, pp. 50–51 (conditional expectations on arbitrary measure spaces).
* The extension from indicators follows Mathlib's construction of `MeasureTheory.condExpL1CLM` in
  `Mathlib/MeasureTheory/Function/ConditionalExpectation/CondexpL1.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} {m m0 : MeasurableSpace α} {μ : Measure α}

section Contraction

/-- If a function is finitely strongly measurable for the trimmed measure `μ.trim hm` and its
lower `L¹` integrals over the `m`-measurable sets of finite `μ`-measure are bounded by `C`, then
its lower `L¹` integral over the whole space is bounded by `C`. The trimmed measure need not be
σ-finite. -/
theorem lintegral_eNorm_le_of_forall_fin_meas_trim_le {E : Type*} [NormedAddCommGroup E]
    (hm : m ≤ m0) {g : α → E} (hg : FinStronglyMeasurable g (μ.trim hm)) (C : ℝ≥0∞)
    (hC : ∀ s, MeasurableSet[m] s → μ s ≠ ∞ → ∫⁻ x in s, ‖g x‖ₑ ∂μ ≤ C) :
    ∫⁻ x, ‖g x‖ₑ ∂μ ≤ C := by
  obtain ⟨t, ht, hgt, htμ⟩ := hg.exists_set_sigmaFinite
  have : SigmaFinite ((μ.restrict t).trim hm) := by rwa [← restrict_trim hm μ ht]
  rw [← setLIntegral_eq_of_support_subset (s := t) fun x hx => by_contra fun hxt => hx (by
    simp [hgt x hxt])]
  refine lintegral_le_of_forall_fin_meas_trim_le hm C fun s hs hμs => ?_
  rw [Measure.restrict_restrict (hm s hs)]
  rw [Measure.restrict_apply (hm s hs)] at hμs
  exact hC _ (hs.inter ht) hμs

section Hilbert

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **The `L²` conditional expectation contracts the `L¹` seminorm**, for an arbitrary measure, an
arbitrary sub-σ-algebra and values in a Hilbert space. For real functions this is the global form of
Mathlib's `MeasureTheory.lintegral_nnNorm_condExpL2_le` on `m`-measurable sets of finite measure. -/
theorem lintegral_eNorm_condExpL2_le (hm : m ≤ m0) (f : Lp E 2 μ) :
    ∫⁻ x, ‖(condExpL2 E 𝕜 hm f : α → E) x‖ₑ ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨g, hg, hfg⟩ :=
    lpMeas.ae_fin_strongly_measurable' hm (condExpL2 E 𝕜 hm f) ENNReal.ofNat_ne_top
  have hfg' : (fun x => ‖(condExpL2 E 𝕜 hm f : α → E) x‖ₑ) =ᵐ[μ] fun x => ‖g x‖ₑ :=
    hfg.mono fun x hx => by simp only [hx]
  rw [lintegral_congr_ae hfg']
  refine lintegral_eNorm_le_of_forall_fin_meas_trim_le hm hg _ fun s hs hμs => ?_
  -- On `s` the projection is the conditional expectation for the finite measure `μ.restrict s`,
  -- which contracts the `L¹` seminorm.
  have hfs := condExpL2_ae_eq_restrict_condExp_restrict (𝕜 := 𝕜) hm f hs hμs
  calc ∫⁻ x in s, ‖g x‖ₑ ∂μ = ∫⁻ x in s, ‖(μ.restrict s)[f | m] x‖ₑ ∂μ :=
        lintegral_congr_ae ((hfg.symm.restrict.trans hfs).fun_comp (‖·‖ₑ))
    _ ≤ ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
        simpa only [eLpNorm_one_eq_lintegral_eNorm integrable_condExp.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f).restrict] using
          eLpNorm_condExp_le_eLpNorm (m := m) (μ := μ.restrict s) f le_rfl
    _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := setLIntegral_le_lintegral _ _

/-- The `L²` conditional expectation of an integrable class in `L²(μ; E)`, for a Hilbert space `E`,
is integrable, for an arbitrary measure and an arbitrary sub-σ-algebra. -/
theorem integrable_condExpL2_of_integrable (hm : m ≤ m0) {f : Lp E 2 μ} (hf : Integrable f μ) :
    Integrable (condExpL2 E 𝕜 hm f : α → E) μ :=
  ⟨Lp.aestronglyMeasurable _, (lintegral_eNorm_condExpL2_le hm f).trans_lt hf.2⟩

end Hilbert

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The `L²` conditional expectation of the indicator `𝟙_s x` of a measurable set of finite measure
has `L¹` seminorm at most `μ s * ‖x‖ₑ`, for an arbitrary measure and an arbitrary sub-σ-algebra. -/
theorem lintegral_eNorm_condExpIndSMul_le (hm : m ≤ m0) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : G) :
    ∫⁻ a, ‖condExpIndSMul hm hs.nullMeasurableSet hμs x a‖ₑ ∂μ ≤ μ s * ‖x‖ₑ := by
  set hs' := hs.nullMeasurableSet
  have hind : ∫⁻ a, ‖indicatorConstLp 2 hs' hμs (1 : ℝ) a‖ₑ ∂μ = μ s := by
    rw [lintegral_congr_ae ((indicatorConstLp_coeFn (p := 2)).mono fun a ha => by rw [ha])]
    simp [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator hs]
  calc ∫⁻ a, ‖condExpIndSMul hm hs' hμs x a‖ₑ ∂μ
      = ∫⁻ a, ‖(condExpL2 ℝ ℝ hm (indicatorConstLp 2 hs' hμs 1) : α → ℝ) a‖ₑ * ‖x‖ₑ ∂μ :=
        lintegral_congr_ae ((condExpIndSMul_ae_eq_smul hm hs' hμs x).mono fun a ha => by
          simp only [ha, eNorm_smul])
    _ = (∫⁻ a, ‖(condExpL2 ℝ ℝ hm (indicatorConstLp 2 hs' hμs 1) : α → ℝ) a‖ₑ ∂μ) * ‖x‖ₑ :=
        lintegral_mul_const' _ _ eNorm_ne_top
    _ ≤ μ s * ‖x‖ₑ := by grw [lintegral_eNorm_condExpL2_le hm, hind]

end Contraction

section Uniqueness

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Two integrable `m`-measurable functions with the same integrals over all `m`-measurable sets of
finite measure agree almost everywhere. The trimmed measure `μ.trim hm` need not be σ-finite. -/
theorem ae_eq_of_forall_setIntegral_eq_of_aestronglyMeasurable (hm : m ≤ m0) {f g : α → G}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfm : AEStronglyMeasurable[m] f μ)
    (hgm : AEStronglyMeasurable[m] g μ)
    (hfg : ∀ s, MeasurableSet[m] s → μ s < ∞ → ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) :
    f =ᵐ[μ] g := by
  have hf' := (hf.congr hfm.ae_eq_mk).trim hm hfm.stronglyMeasurable_mk
  have hg' := (hg.congr hgm.ae_eq_mk).trim hm hgm.stronglyMeasurable_mk
  refine hfm.ae_eq_mk.trans ((ae_eq_of_ae_eq_trim (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    hf' hg' fun s hs hμs => ?_)).trans hgm.ae_eq_mk.symm)
  rw [trim_measurableSet_eq hm hs] at hμs
  rw [← setIntegral_trim hm hfm.stronglyMeasurable_mk hs,
    ← setIntegral_trim hm hgm.stronglyMeasurable_mk hs,
    ← setIntegral_congr_ae (hm s hs) (hfm.ae_eq_mk.mono fun x hx _ => hx),
    ← setIntegral_congr_ae (hm s hs) (hgm.ae_eq_mk.mono fun x hx _ => hx), hfg s hs hμs]

/-- An integrable `m`-measurable real function with nonnegative integrals over all `m`-measurable
sets of finite measure is almost everywhere nonnegative. The trimmed measure `μ.trim hm` need not be
σ-finite. -/
theorem ae_nonneg_of_forall_setIntegral_nonneg_of_aestronglyMeasurable (hm : m ≤ m0) {f : α → ℝ}
    (hf : Integrable f μ) (hfm : AEStronglyMeasurable[m] f μ)
    (hf_nonneg : ∀ s, MeasurableSet[m] s → μ s < ∞ → 0 ≤ ∫ x in s, f x ∂μ) : 0 ≤ᵐ[μ] f := by
  have hf' := (hf.congr hfm.ae_eq_mk).trim hm hfm.stronglyMeasurable_mk
  refine (ae_le_of_ae_le_trim (ae_nonneg_of_forall_setIntegral_nonneg hf' fun s hs hμs => ?_)).trans
    hfm.ae_eq_mk.symm.le
  rw [trim_measurableSet_eq hm hs] at hμs
  rw [← setIntegral_trim hm hfm.stronglyMeasurable_mk hs,
    ← setIntegral_congr_ae (hm s hs) (hfm.ae_eq_mk.mono fun x hx _ => hx)]
  exact hf_nonneg s hs hμs

/-- **Positivity from set integrals on a cover.** Let `g` be a real function that is almost
everywhere equal to a strongly `m`-measurable function and integrable on each set of a countable
`m`-measurable cover `A` of the space. If `∫_s g ≥ 0` for every `m`-measurable subset `s` of a set
of the cover, then `g ≥ 0` almost everywhere. The trimmed measure `μ.trim hm` need not be
σ-finite. -/
theorem ae_nonneg_of_forall_subset_setIntegral_nonneg (hm : m ≤ m0) {g : α → ℝ}
    (hgm : AEStronglyMeasurable[m] g μ) {A : ℕ → Set α} (hA : ∀ n, MeasurableSet[m] (A n))
    (hAU : ⋃ n, A n = univ) (hgA : ∀ n, IntegrableOn g (A n) μ)
    (hg : ∀ n s, MeasurableSet[m] s → s ⊆ A n → 0 ≤ ∫ x in s, g x ∂μ) : 0 ≤ᵐ[μ] g := by
  rw [← Measure.restrict_univ (μ := μ), ← hAU, EventuallyLE, ae_restrict_iUnion_iff]
  -- On `A n`, apply the criterion for integrable functions to the restriction of `μ` to `A n`.
  refine fun n ↦ ae_nonneg_of_forall_setIntegral_nonneg_of_aestronglyMeasurable hm (hgA n)
    hgm.restrict fun s hs _ ↦ ?_
  rw [Measure.restrict_restrict (hm _ hs)]
  exact hg n _ (hs.inter (hA n)) inter_subset_right

/-- **Comparison from set integrals on a cover.** Let `g` and `k` be real functions that are almost
everywhere equal to strongly `m`-measurable functions and integrable on each set of a countable
`m`-measurable cover `A` of the space. If `∫_s g ≤ ∫_s k` for every `m`-measurable subset `s` of a
set of the cover, then `g ≤ k` almost everywhere. The trimmed measure `μ.trim hm` need not be
σ-finite. -/
theorem ae_le_of_forall_subset_setIntegral_le (hm : m ≤ m0) {g k : α → ℝ}
    (hgm : AEStronglyMeasurable[m] g μ) (hkm : AEStronglyMeasurable[m] k μ) {A : ℕ → Set α}
    (hA : ∀ n, MeasurableSet[m] (A n)) (hAU : ⋃ n, A n = univ)
    (hgA : ∀ n, IntegrableOn g (A n) μ) (hkA : ∀ n, IntegrableOn k (A n) μ)
    (hgk : ∀ n s, MeasurableSet[m] s → s ⊆ A n → ∫ x in s, g x ∂μ ≤ ∫ x in s, k x ∂μ) :
    g ≤ᵐ[μ] k := by
  rw [← eventually_sub_nonneg]
  refine ae_nonneg_of_forall_subset_setIntegral_nonneg hm (hkm.sub hgm) hA hAU
    (fun n ↦ (hkA n).sub (hgA n)) fun n s hs hsA ↦ ?_
  rw [Pi.sub_def, integral_sub ((hkA n).mono_set hsA) ((hgA n).mono_set hsA), sub_nonneg]
  exact hgk n s hs hsA

end Uniqueness

section Indicator

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The `L²` conditional expectation of the indicator `𝟙_s x` of a measurable set of finite measure
is integrable, for an arbitrary measure and an arbitrary sub-σ-algebra. -/
theorem integrable_condExpIndSMul_of_le (hm : m ≤ m0) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : G) : Integrable (condExpIndSMul hm hs.nullMeasurableSet hμs x) μ :=
  ⟨Lp.aestronglyMeasurable _,
    (lintegral_eNorm_condExpIndSMul_le hm hs hμs x).trans_lt (by finiteness)⟩

/-- The `L²` conditional expectation of indicators is additive over disjoint measurable sets of
finite measure: the projection of `𝟙_(s ∪ t) x` is the sum of the projections of `𝟙_s x` and
`𝟙_t x`. -/
theorem condExpIndSMul_disjoint_union (hm : m ≤ m0) {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞) (hst : Disjoint s t) (x : G) :
    condExpIndSMul hm (hs.union ht).nullMeasurableSet (measure_union_ne_top hμs hμt) x =
      condExpIndSMul hm hs.nullMeasurableSet hμs x +
        condExpIndSMul hm ht.nullMeasurableSet hμt x := by
  simp_rw [condExpIndSMul]
  rw [indicatorConstLp_disjoint_union hs.nullMeasurableSet ht.nullMeasurableSet hμs hμt hst (1 : ℝ),
    map_add, Submodule.coe_add, map_add]

/-- The conditional expectation of `𝟙_s x`, as a continuous linear map of `x` into `L¹`, for a
measurable set `s` of finite measure. -/
private def condExpL1ProjIndFin (hm : m ≤ m0) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) : G →L[ℝ] α →₁[μ] G :=
  LinearMap.mkContinuous
    { toFun x := (integrable_condExpIndSMul_of_le hm hs hμs x).toL1 _
      map_add' x y := by
        rw [← Integrable.toL1_add, Integrable.toL1_eq_toL1_iff, condExpIndSMul_add]
        exact Lp.coeFn_add _ _
      map_smul' c x := by
        rw [RingHom.id_apply, ← Integrable.toL1_smul', Integrable.toL1_eq_toL1_iff,
          condExpIndSMul_smul]
        exact Lp.coeFn_smul _ _ }
    (μ.real s) fun x => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Integrable.norm_toL1, measureReal_def,
        ← toReal_eNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (by finiteness) <| by
        simpa only [edist_zero_right] using lintegral_eNorm_condExpIndSMul_le hm hs hμs x

private theorem condExpL1ProjIndFin_ae_eq (hm : m ≤ m0) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : G) :
    condExpL1ProjIndFin hm hs hμs x =ᵐ[μ] condExpIndSMul hm hs.nullMeasurableSet hμs x :=
  (integrable_condExpIndSMul_of_le hm hs hμs x).coeFn_toL1

open scoped Classical in
/-- The conditional expectation of indicators, as a set function with values in continuous linear
maps into `L¹`. Its value on sets that are not measurable or have infinite measure is zero. -/
private def condExpL1ProjInd (hm : m ≤ m0) (μ : Measure α) (s : Set α) : G →L[ℝ] α →₁[μ] G :=
  if hs : MeasurableSet s ∧ μ s ≠ ∞ then condExpL1ProjIndFin hm hs.1 hs.2 else 0

private theorem condExpL1ProjInd_ae_eq (hm : m ≤ m0) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : G) :
    condExpL1ProjInd hm μ s x =ᵐ[μ] condExpIndSMul hm hs.nullMeasurableSet hμs x := by
  simpa [condExpL1ProjInd, hs, hμs] using condExpL1ProjIndFin_ae_eq hm hs hμs x

private theorem dominatedFinMeasAdditive_condExpL1ProjInd (hm : m ≤ m0) (μ : Measure α) :
    DominatedFinMeasAdditive μ (condExpL1ProjInd (G := G) hm μ) 1 := by
  refine ⟨fun s t hs ht hμs hμt hst => ?_, fun s hs hμs => ?_⟩
  · have hμst : μ (s ∪ t) ≠ ∞ := measure_union_ne_top hμs hμt
    ext1 x
    refine Lp.ext ?_
    grw [add_apply, Lp.coeFn_add, condExpL1ProjInd_ae_eq hm hs hμs,
      condExpL1ProjInd_ae_eq hm ht hμt, condExpL1ProjInd_ae_eq hm (hs.union ht) hμst]
    rw [condExpIndSMul_disjoint_union hm hs ht hμs hμt hst]
    exact Lp.coeFn_add _ _
  · simp only [one_mul, condExpL1ProjInd, hs, hμs.ne, ne_eq, not_false_eq_true, and_self,
      ↓reduceDIte]
    exact LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

end Indicator

section Projection

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

variable (G) in
/-- The **conditional expectation on `L¹(μ; G)`** with respect to a sub-σ-algebra `m ≤ m0`, for an
arbitrary measure `μ`. It is the unique continuous linear map that takes values in `m`-measurable
classes and preserves integrals over `m`-measurable sets of finite measure
(`TauCeti.condExpL1Proj_eq_iff`). When `μ.trim hm` is σ-finite it is Mathlib's
`MeasureTheory.condExpL1CLM` (`TauCeti.condExpL1Proj_eq_condExpL1CLM`). -/
def condExpL1Proj (hm : m ≤ m0) (μ : Measure α) : (α →₁[μ] G) →L[ℝ] α →₁[μ] G :=
  L1.setToL1 (dominatedFinMeasAdditive_condExpL1ProjInd hm μ)

variable {hm : m ≤ m0}

/-- The conditional expectation of the indicator `𝟙_s x` of a measurable set of finite measure is
the `L²` conditional expectation of the indicator of `s`, multiplied by `x`. -/
theorem condExpL1Proj_indicatorConstLp {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (x : G) :
    condExpL1Proj G hm μ (indicatorConstLp 1 hs.nullMeasurableSet hμs x) =ᵐ[μ]
      condExpIndSMul hm hs.nullMeasurableSet hμs x := by
  rw [condExpL1Proj, L1.setToL1_indicatorConstLp _ hs]
  exact condExpL1ProjInd_ae_eq hm hs hμs x

/-- The conditional expectation on `L¹` is a contraction. -/
theorem norm_condExpL1Proj_le : ‖condExpL1Proj G hm μ‖ ≤ 1 :=
  L1.norm_setToL1_le _ zero_le_one

/-- The conditional expectation on `L¹` does not increase the norm. -/
theorem norm_condExpL1Proj_apply_le (f : α →₁[μ] G) : ‖condExpL1Proj G hm μ f‖ ≤ ‖f‖ :=
  ((condExpL1Proj G hm μ).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) norm_condExpL1Proj_le)

/-- The conditional expectation on `L¹` takes values in `m`-measurable classes. -/
theorem aestronglyMeasurable_condExpL1Proj (f : α →₁[μ] G) :
    AEStronglyMeasurable[m] (condExpL1Proj G hm μ f) μ := by
  induction f using Lp.induction ENNReal.one_ne_top with
  | indicatorConst c hs hμs =>
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact (aestronglyMeasurable_condExpIndSMul hm hs.nullMeasurableSet hμs.ne c).congr
      (condExpL1Proj_indicatorConstLp hs hμs.ne c).symm
  | add hf hg _ hfm hgm =>
    rw [(condExpL1Proj G hm μ).map_add]
    exact (hfm.add hgm).congr (Lp.coeFn_add ..).symm
  | isClosed =>
    exact (isClosed_aestronglyMeasurable hm).preimage (condExpL1Proj G hm μ).continuous

/-- The conditional expectation on `L¹` preserves integrals over `m`-measurable sets of finite
measure. Integrals over `m`-measurable sets of infinite measure need not be preserved; see
`TauCeti.condExpL1Proj_bot`. -/
theorem setIntegral_condExpL1Proj (f : α →₁[μ] G) {s : Set α} (hs : MeasurableSet[m] s)
    (hμs : μ s ≠ ∞) : ∫ x in s, condExpL1Proj G hm μ f x ∂μ = ∫ x in s, f x ∂μ := by
  induction f using Lp.induction ENNReal.one_ne_top with
  | indicatorConst c ht hμt =>
    rw [Lp.simpleFunc.coe_indicatorConst, setIntegral_indicatorConstLp ht.nullMeasurableSet,
      setIntegral_congr_ae (hm s hs)
        ((condExpL1Proj_indicatorConstLp ht hμt.ne c).mono fun x hx _ => hx)]
    exact setIntegral_condExpIndSMul hs ht.nullMeasurableSet hμs hμt.ne c
  | add hf hg _ hfP hgP =>
    rw [(condExpL1Proj G hm μ).map_add,
      setIntegral_congr_ae (hm s hs) ((Lp.coeFn_add _ _).mono fun x hx _ => hx),
      setIntegral_congr_ae (hm s hs) ((Lp.coeFn_add _ _).mono fun x hx _ => hx), Pi.add_def,
      Pi.add_def, integral_add (L1.integrable_coeFn _).integrableOn
        (L1.integrable_coeFn _).integrableOn,
      integral_add (L1.integrable_coeFn _).integrableOn (L1.integrable_coeFn _).integrableOn,
      hfP, hgP]
  | isClosed =>
    exact isClosed_eq ((continuous_setIntegral s).comp (condExpL1Proj G hm μ).continuous)
      (continuous_setIntegral s)

/-- **Characterization of the conditional expectation on `L¹`**: `condExpL1Proj G hm μ f = g` if
and only if `g` is `m`-measurable and has the same integrals as `f` over all `m`-measurable sets of
finite measure. -/
theorem condExpL1Proj_eq_iff {f g : α →₁[μ] G} :
    condExpL1Proj G hm μ f = g ↔ AEStronglyMeasurable[m] g μ ∧
      ∀ s, MeasurableSet[m] s → μ s < ∞ → ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ := by
  refine ⟨?_, fun ⟨hg, hgf⟩ => Lp.ext ?_⟩
  · rintro rfl
    exact ⟨aestronglyMeasurable_condExpL1Proj f, fun s hs hμs =>
      setIntegral_condExpL1Proj f hs hμs.ne⟩
  · refine ae_eq_of_forall_setIntegral_eq_of_aestronglyMeasurable hm (L1.integrable_coeFn _)
      (L1.integrable_coeFn _) (aestronglyMeasurable_condExpL1Proj f) hg fun s hs hμs => ?_
    rw [setIntegral_condExpL1Proj f hs hμs.ne, hgf s hs hμs]

/-- The conditional expectation on `L¹` fixes the `m`-measurable classes. -/
theorem condExpL1Proj_of_aestronglyMeasurable {f : α →₁[μ] G}
    (hf : AEStronglyMeasurable[m] f μ) : condExpL1Proj G hm μ f = f :=
  condExpL1Proj_eq_iff.2 ⟨hf, fun _ _ _ => rfl⟩

/-- The conditional expectation on `L¹` is idempotent. -/
@[simp]
theorem condExpL1Proj_condExpL1Proj (f : α →₁[μ] G) :
    condExpL1Proj G hm μ (condExpL1Proj G hm μ f) = condExpL1Proj G hm μ f :=
  condExpL1Proj_of_aestronglyMeasurable (aestronglyMeasurable_condExpL1Proj f)

/-- The range of the conditional expectation on `L¹` is the closed subspace of `m`-measurable
classes. -/
theorem range_condExpL1Proj :
    LinearMap.range (condExpL1Proj G hm μ : (α →₁[μ] G) →ₗ[ℝ] α →₁[μ] G) = lpMeas G ℝ m 1 μ := by
  ext f
  refine ⟨?_, fun hf => ⟨f, condExpL1Proj_of_aestronglyMeasurable hf⟩⟩
  rintro ⟨g, rfl⟩
  exact aestronglyMeasurable_condExpL1Proj g

/-- The conditional expectation on `L¹` commutes with multiplication by scalars of any normed
division ring acting on `G` compatibly with the real scalars. -/
theorem condExpL1Proj_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    [SMulCommClass ℝ 𝕜 G] (c : 𝕜) (f : α →₁[μ] G) :
    condExpL1Proj G hm μ (c • f) = c • condExpL1Proj G hm μ f := by
  refine condExpL1Proj_eq_iff.2 ⟨((aestronglyMeasurable_condExpL1Proj f).const_smul c).congr
    (Lp.coeFn_smul _ _).symm, fun s hs hμs => ?_⟩
  rw [setIntegral_congr_ae (hm s hs) ((Lp.coeFn_smul _ _).mono fun x hx _ => hx),
    setIntegral_congr_ae (hm s hs) ((Lp.coeFn_smul _ _).mono fun x hx _ => hx), Pi.smul_def,
    Pi.smul_def, integral_smul, integral_smul, setIntegral_condExpL1Proj f hs hμs.ne]

/-- **The conditional expectation on `L¹` commutes with continuous real-linear maps**: conditioning
`L ∘ f` is applying `L` to the conditional expectation of `f`. -/
theorem _root_.ContinuousLinearMap.condExpL1Proj_compLp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (L : F →L[ℝ] G) (f : α →₁[μ] F) :
    condExpL1Proj G hm μ (L.compLp f) = L.compLp (condExpL1Proj F hm μ f) := by
  refine condExpL1Proj_eq_iff.2 ⟨(L.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_condExpL1Proj f)).congr (EventuallyEq.symm (L.coeFn_compLp _)),
    fun s hs hμs => ?_⟩
  rw [L.setIntegral_compLp _ (hm s hs), L.setIntegral_compLp _ (hm s hs),
    L.integral_comp_comm (L1.integrable_coeFn _).integrableOn,
    L.integral_comp_comm (L1.integrable_coeFn _).integrableOn,
    setIntegral_condExpL1Proj f hs hμs.ne]

/-- **Tower property**: conditioning first on `m₂` and then on a smaller `m₁` is conditioning on
`m₁`. -/
theorem condExpL1Proj_condExpL1Proj_of_le {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m0) (f : α →₁[μ] G) :
    condExpL1Proj G (hm₁₂.trans hm₂) μ (condExpL1Proj G hm₂ μ f) =
      condExpL1Proj G (hm₁₂.trans hm₂) μ f := by
  refine condExpL1Proj_eq_iff.2 ⟨aestronglyMeasurable_condExpL1Proj f, fun s hs hμs => ?_⟩
  rw [setIntegral_condExpL1Proj f hs hμs.ne, setIntegral_condExpL1Proj f (hm₁₂ s hs) hμs.ne]

/-- When the trimmed measure `μ.trim hm` is σ-finite, the conditional expectation on `L¹` is
Mathlib's `MeasureTheory.condExpL1CLM`. -/
theorem condExpL1Proj_eq_condExpL1CLM [SigmaFinite (μ.trim hm)] :
    condExpL1Proj G hm μ = condExpL1CLM G hm μ := by
  ext1 f
  exact condExpL1Proj_eq_iff.2 ⟨aestronglyMeasurable_condExpL1CLM f, fun s hs _ =>
    setIntegral_condExpL1CLM f hs⟩

/-- For the trivial σ-algebra and a measure of infinite total mass, the conditional expectation on
`L¹` vanishes: the only integrable constant is zero. -/
theorem condExpL1Proj_bot (hμ : μ univ = ∞) : condExpL1Proj G bot_le μ = 0 := by
  ext1 f
  refine condExpL1Proj_eq_iff.2 ⟨?_, fun s hs hμs => ?_⟩
  · exact aestronglyMeasurable_const.congr (Lp.coeFn_zero ..).symm
  · rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
    · simp
    · exact absurd hμs (by simp [hμ])

end Projection

section Hilbert

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedSpace ℝ E] {hm : m ≤ m0}

/-- The conditional expectation on `L¹` agrees with the `L²` conditional expectation on classes in
`L¹ ∩ L²` with values in a Hilbert space, for an arbitrary measure. -/
theorem condExpL1Proj_toL1_ae_eq_condExpL2 {f : Lp E 2 μ} (hf : Integrable f μ) :
    condExpL1Proj E hm μ (hf.toL1 f) =ᵐ[μ] condExpL2 E 𝕜 hm f := by
  have hg := integrable_condExpL2_of_integrable (𝕜 := 𝕜) hm hf
  have h : condExpL1Proj E hm μ (hf.toL1 f) = hg.toL1 _ := by
    refine condExpL1Proj_eq_iff.2 ⟨(aestronglyMeasurable_condExpL2 hm f).congr
      hg.coeFn_toL1.symm, fun s hs hμs => ?_⟩
    rw [setIntegral_congr_ae (hm s hs) (hg.coeFn_toL1.mono fun x hx _ => hx),
      setIntegral_congr_ae (hm s hs) (hf.coeFn_toL1.mono fun x hx _ => hx)]
    exact integral_condExpL2_eq hm f hs hμs.ne
  rw [h]
  exact hg.coeFn_toL1

/-- **Uniqueness of the extension from `L¹ ∩ L²`.** A continuous map of `L¹(μ; E)`, for a Hilbert
space `E`, that agrees with the `L²` conditional expectation on `L¹ ∩ L²` is the conditional
expectation on `L¹`. No linearity is assumed. The conditional expectation has this property by
`TauCeti.condExpL1Proj_toL1_ae_eq_condExpL2`. -/
theorem _root_.Continuous.eq_condExpL1Proj_of_forall_toL1_ae_eq_condExpL2
    {T : (α →₁[μ] E) → α →₁[μ] E} (hT : Continuous T)
    (h : ∀ (f : Lp E 2 μ) (hf : Integrable f μ), T (hf.toL1 f) =ᵐ[μ] condExpL2 E 𝕜 hm f) :
    T = condExpL1Proj E hm μ := by
  refine hT.ext_on (Lp.dense_setOf_memLp ENNReal.one_ne_top 2)
    (condExpL1Proj E hm μ).continuous fun g (hg : MemLp g 2 μ) => ?_
  -- `g` is the class of an integrable function in `L²(μ; E)`.
  have hf : Integrable (hg.toLp g) μ := (L1.integrable_coeFn g).congr hg.coeFn_toLp.symm
  have hfg : hf.toL1 _ = g := Lp.ext (hf.coeFn_toL1.trans hg.coeFn_toLp)
  rw [← hfg]
  exact Lp.ext ((h _ hf).trans (condExpL1Proj_toL1_ae_eq_condExpL2 hf).symm)

end Hilbert

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
  [ClosedIciTopology E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] {hm : m ≤ m0}

/-- The conditional expectation on `L¹` is positive, for values in an ordered Banach space. -/
theorem condExpL1Proj_nonneg {f : α →₁[μ] E} (hf : 0 ≤ f) : 0 ≤ condExpL1Proj E hm μ f := by
  rw [condExpL1Proj]
  refine L1.setToL1_nonneg _ (fun s hs hμs x hx => ?_) hf
  -- The projection of the real indicator of `s` has nonnegative set integrals.
  have h0 : 0 ≤ᵐ[μ]
      (condExpL2 ℝ ℝ hm (indicatorConstLp 2 hs.nullMeasurableSet hμs.ne 1) : α → ℝ) := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_aestronglyMeasurable hm
      (integrable_condExpL2_of_integrable hm
        (integrable_indicatorConstLp hs.nullMeasurableSet hμs.ne 1))
      (aestronglyMeasurable_condExpL2 hm _) fun t ht hμt => ?_
    rw [setIntegral_condExpL2_indicator ht hs.nullMeasurableSet hμt.ne hμs.ne]
    exact measureReal_nonneg
  rw [← Lp.coeFn_nonneg]
  filter_upwards [condExpL1ProjInd_ae_eq hm hs hμs.ne x,
    condExpIndSMul_ae_eq_smul hm hs.nullMeasurableSet hμs.ne x, h0] with a h₁ h₂ h₃
  rw [h₁, h₂]
  exact smul_nonneg h₃ hx

/-- The conditional expectation on `L¹` is monotone, for values in an ordered Banach space. -/
theorem condExpL1Proj_mono {f g : α →₁[μ] E} (hfg : f ≤ g) :
    condExpL1Proj E hm μ f ≤ condExpL1Proj E hm μ g := by
  rw [← sub_nonneg, ← map_sub]
  exact condExpL1Proj_nonneg (sub_nonneg.2 hfg)

end Order

section Modulus

variable {hm : m ≤ m0}

/-- **Modulus inequality**: `‖P f‖ ≤ P ‖f‖` almost everywhere, for the conditional expectation `P`
on `L¹(μ; G)` of a Banach space `G`, an arbitrary measure and an arbitrary sub-σ-algebra. Here
`MeasureTheory.Lp.normLp` is the pointwise norm of a class. -/
theorem normLp_condExpL1Proj_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (f : α →₁[μ] G) :
    Lp.normLp (condExpL1Proj G hm μ f) ≤ condExpL1Proj ℝ hm μ (Lp.normLp f) := by
  -- The projection on `L¹(μ; G)` is the tensor extension of the positive projection on `L¹(μ)`.
  have hG : condExpL1Proj G hm μ = (condExpL1Proj ℝ hm μ).tensorExtension G :=
    ContinuousLinearMap.eq_tensorExtension_of_forall ENNReal.one_ne_top fun φ _ =>
      ContinuousLinearMap.condExpL1Proj_compLp _ φ
  have hpos : (condExpL1Proj ℝ hm μ).IsPositiveOnLp :=
    ContinuousLinearMap.isPositiveOnLp_iff.2 fun φ hφ =>
      (Lp.coeFn_nonneg _).2 (condExpL1Proj_nonneg ((Lp.coeFn_nonneg φ).1 hφ))
  rw [← Lp.coeFn_le, hG]
  filter_upwards [Lp.coeFn_normLp ((condExpL1Proj ℝ hm μ).tensorExtension G f),
    hpos.ae_norm_tensorExtension_le ENNReal.one_ne_top (f := f)
      ((Lp.coeFn_normLp f).mono fun x hx => hx.ge)] with x h₁ h₂
  rw [h₁]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using h₂

/-- **Modulus inequality** for the lattice absolute value: `|P f| ≤ P |f|`, for the conditional
expectation `P` on `L¹(μ; E)` of a Banach lattice `E`, an arbitrary measure and an arbitrary
sub-σ-algebra. -/
theorem abs_condExpL1Proj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] (f : α →₁[μ] E) :
    |condExpL1Proj E hm μ f| ≤ condExpL1Proj E hm μ |f| :=
  abs_apply_le_apply_abs (condExpL1Proj E hm μ) (fun _ _ => condExpL1Proj_mono) f

end Modulus

end TauCeti
