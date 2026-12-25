/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
public import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.UniformIntegrable

/-!
# Uniform Lᵖ integrability of conditional expectations

Fix a function `f ∈ Lᵖ(μ)`, `1 ≤ p < ∞`, on an arbitrary measure space, and consider relative
conditional expectations `g i` of `f` (`TauCeti.IsRelativeCondExp`) over a family of
sub-σ-algebras `ℱ i`, each with σ-finite trimmed measure. The σ-algebras need not be ordered.

* The family `g` is uniformly `Lᵖ` integrable (`TauCeti.uniformIntegrable_of_isRelativeCondExp`):
  its `Lᵖ` seminorms are bounded by that of `f`, and the parts of the `g i` above a common cutoff
  have uniformly small `Lᵖ` seminorm. By Markov's inequality the level sets above the cutoff have
  uniformly small measure; they are `ℱ i`-measurable, so on each of them `g i` is a relative
  conditional expectation of the restriction of `f`, whose `Lᵖ` seminorm is small by absolute
  continuity.
* If the `ℱ i` all contain a common sub-σ-algebra `m` on which `μ` is σ-finite, the `g i` also
  concentrate on a single `m`-measurable set of finite measure
  (`TauCeti.exists_measurableSet_eLpNorm_indicator_compl_lt_of_isRelativeCondExp`), namely on any
  such set off which `f` is small. In particular the family is uniformly tight
  (`TauCeti.unifTight_of_isRelativeCondExp`), so Vitali's convergence theorem
  `MeasureTheory.tendsto_Lp_of_tendsto_ae` applies to it. The common σ-algebra cannot be dropped:
  see `TauCeti.Examples.not_unifTight_of_isRelativeCondExp_comap_update`.

For a finite measure and an integrable `f`, Mathlib's conditional expectation is a relative one, so
`MeasureTheory.MemLp.uniformIntegrable_condExp` is a special case. Mathlib proves it for real
random variables at `p = 1` (`MeasureTheory.Integrable.uniformIntegrable_condExp`). More generally,
if a family of functions is uniformly `Lᵖ` integrable, so are their conditional expectations, each
with respect to its own σ-algebra (`MeasureTheory.UniformIntegrable.condExp`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.6 (uniform integrability of conditional expectations on general measure
  spaces).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

open MeasureTheory

variable {α E ι : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} {f : α → E}

/-- **Uniform integrability of conditional expectations.** Relative conditional expectations of one
function in `Lᵖ`, `1 ≤ p < ∞`, over any family of sub-σ-algebras with σ-finite trimmed measures
form a uniformly `Lᵖ` integrable family. The σ-algebras need not be ordered and the measure may be
infinite. -/
theorem uniformIntegrable_of_isRelativeCondExp {ℱ : ι → MeasurableSpace α} (hℱ : ∀ i, ℱ i ≤ m0)
    [∀ i, SigmaFinite (μ.trim (hℱ i))] {g : ι → α → E}
    (hg : ∀ i, IsRelativeCondExp (hℱ i) μ f (g i)) (hf : MemLp f p μ) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) : UniformIntegrable g p μ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  -- Replace each `g i` by a strongly `ℱ i`-measurable representative.
  set g₀ : ι → α → E := fun i ↦ (hg i).aestronglyMeasurable.mk (g i)
  have hg₀m (i : ι) : StronglyMeasurable[ℱ i] (g₀ i) :=
    (hg i).aestronglyMeasurable.stronglyMeasurable_mk
  have hgg₀ (i : ι) : g i =ᵐ[μ] g₀ i := (hg i).aestronglyMeasurable.ae_eq_mk
  have hg₀ (i : ι) : IsRelativeCondExp (hℱ i) μ f (g₀ i) := (hg i).congr_right (hgg₀ i)
  refine (uniformIntegrable_congr_ae hgg₀).2 ⟨unifIntegrable_of hp hp_top
    (fun i ↦ ((hg₀ i).memLp hp hf).aestronglyMeasurable) fun ε hε ↦ ?_,
    (iSup_le fun i ↦ (hg₀ i).eLpNorm_le hp).trans_lt hf.eLpNorm_lt_top⟩
  -- By absolute continuity, `f` is small on every set of measure at most `δ`.
  obtain ⟨δ, hδ, hfδ⟩ := hf.eLpNorm_indicator_le hp hp_top hε
  -- By Markov's inequality, the level sets `{n ≤ ‖g₀ i‖}` have measure at most `δ` for large `n`.
  have hmarkov : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞)⁻¹) ^ p.toReal * eLpNorm f p μ ^ p.toReal) atTop
      (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0 |>.comp
      ENNReal.tendsto_inv_nat_nhds_zero
    rw [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp₀ hp_top)] at h
    simpa using ENNReal.Tendsto.mul_const h
      (.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hf.eLpNorm_ne_top))
  obtain ⟨n, hnδ, hn₀⟩ := ((hmarkov.eventually (ge_mem_nhds hδ)).and
    (eventually_ne_atTop 0)).exists
  refine ⟨n, fun i ↦ ?_⟩
  set s : Set α := {x | (n : ℝ≥0) ≤ ‖g₀ i x‖₊}
  have hs : MeasurableSet[ℱ i] s := (hg₀m i).nnNorm.measurable measurableSet_Ici
  have hμs : μ s ≤ δ := by
    have hs_eq : s = {x | (n : ℝ≥0∞) ≤ ‖g₀ i x‖ₑ} := by
      ext x
      simp only [s, mem_ofPred_eq, eNorm_eq_nnNorm, ← ENNReal.coe_natCast, ENNReal.coe_le_coe]
    calc μ s ≤ ((n : ℝ≥0∞)⁻¹) ^ p.toReal * eLpNorm (g₀ i) p μ ^ p.toReal := by
          rw [hs_eq]
          exact meas_ge_le_mul_pow_eLpNorm_eNorm μ hp₀ hp_top (by simpa using hn₀) (by simp)
      _ ≤ ((n : ℝ≥0∞)⁻¹) ^ p.toReal * eLpNorm f p μ ^ p.toReal := by
          gcongr
          exact (hg₀ i).eLpNorm_le hp
      _ ≤ δ := hnδ
  -- On the `ℱ i`-measurable set `s`, `g₀ i` is a conditional expectation of `s.indicator f`.
  exact (((hg₀ i).indicator hs).eLpNorm_le hp).trans
    (hfδ s (hℱ i _ hs).nullMeasurableSet hμs)

/-- **Concentration of conditional expectations on a common set.** Let the sub-σ-algebras `ℱ i`
all contain a sub-σ-algebra `m` on which `μ` is σ-finite. For a function in `Lᵖ`, `1 ≤ p < ∞`, and
every `ε > 0`, there is a single `m`-measurable set of finite measure off which every relative
conditional expectation of `f` over an `ℱ i` has `Lᵖ` seminorm less than `ε`. -/
theorem exists_measurableSet_eLpNorm_indicator_compl_lt_of_isRelativeCondExp
    {m : MeasurableSpace α} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] {ℱ : ι → MeasurableSpace α}
    (hℱ : ∀ i, ℱ i ≤ m0) (hmℱ : ∀ i, m ≤ ℱ i) {g : ι → α → E}
    (hg : ∀ i, IsRelativeCondExp (hℱ i) μ f (g i)) (hf : MemLp f p μ) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s, MeasurableSet[m] s ∧ μ s < ∞ ∧ ∀ i, eLpNorm (sᶜ.indicator (g i)) p μ < ε := by
  obtain ⟨s, hs, hμs, hfs⟩ := hf.exists_eLpNorm_indicator_compl_lt_of_sigmaFinite_trim hm hp_top hε
  refine ⟨s, hs, hμs, fun i ↦ ?_⟩
  have : SigmaFinite (μ.trim (hℱ i)) := sigmaFiniteTrim_mono (hℱ i) (hmℱ i)
  exact ((((hg i).indicator (hmℱ i _ hs.compl)).eLpNorm_le hp)).trans_lt hfs

/-- Relative conditional expectations of one function in `Lᵖ`, `1 ≤ p < ∞`, over sub-σ-algebras
containing a common sub-σ-algebra on which `μ` is σ-finite, form a uniformly tight family. -/
theorem unifTight_of_isRelativeCondExp {m : MeasurableSpace α} (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {ℱ : ι → MeasurableSpace α} (hℱ : ∀ i, ℱ i ≤ m0)
    (hmℱ : ∀ i, m ≤ ℱ i) {g : ι → α → E} (hg : ∀ i, IsRelativeCondExp (hℱ i) μ f (g i))
    (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) : UnifTight g p μ := fun _ hε ↦
  have ⟨s, _, hμs, hs⟩ := exists_measurableSet_eLpNorm_indicator_compl_lt_of_isRelativeCondExp hm
    hℱ hmℱ hg hf hp hp_top hε.ne'
  ⟨s, hμs.ne, fun i ↦ (hs i).le⟩

end TauCeti

namespace MeasureTheory

variable {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} {f : Ω → E}

/-- Conditional expectations of one Lᵖ variable form a uniformly Lᵖ integrable family,
for finite p ≥ 1, even when the conditioning σ-algebras are not ordered. -/
theorem MemLp.uniformIntegrable_condExp (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {ℱ : ι → MeasurableSpace Ω} (hℱ : ∀ i, ℱ i ≤ mΩ) :
    UniformIntegrable (fun i => μ[f | ℱ i]) p μ :=
  have (i : ι) : SigmaFinite (μ.trim (hℱ i)) := inferInstance
  TauCeti.uniformIntegrable_of_isRelativeCondExp hℱ
    (fun i ↦ (hf.integrable hp).isRelativeCondExp_condExp (hm := hℱ i)) hf hp hp_top

/-- For a finite measure, the conditional expectations of a uniformly `Lᵖ` integrable family,
`1 ≤ p < ∞`, each with respect to its own sub-σ-algebra, form a uniformly `Lᵖ` integrable
family. -/
theorem UniformIntegrable.condExp {f : ι → Ω → E} (hf : UniformIntegrable f p μ) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (ℱ : ι → MeasurableSpace Ω) :
    UniformIntegrable (fun i ↦ μ[f i | ℱ i]) p μ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine ⟨unifIntegrable_iff.2 fun ε hε ↦ ?_,
    (iSup_mono fun i ↦ eLpNorm_condExp_le_eLpNorm (f i) hp).trans_lt hf.iSup_eLpNorm_lt⟩
  -- Truncate every `f i` at one level `R`, up to an error at most `ε / 2` in `Lᵖ`.
  obtain ⟨R, hR⟩ := (hf.eventually_forall_eLpNorm_sub_indicator_le hp₀ hp_top
    (ENNReal.half_pos hε.ne')).exists
  set b : ι → Ω → E := fun i ↦ {x | ‖f i x‖ ≤ R}.indicator (f i) with hb
  have hfi (i : ι) : Integrable (f i) μ := (hf.memLp hp₀ i).integrable hp
  have hbi (i : ι) : Integrable (b i) μ := (hfi i).indicator₀
    (nullMeasurableSet_le (hfi i).aestronglyMeasurable.norm.aemeasurable aemeasurable_const)
  have hbR (i : ι) : eLpNorm (b i) ∞ μ ≤ ENNReal.ofReal |R| := by
    rw [eLpNorm_exponent_top (hbi i).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_)
    by_cases hx : ‖f i x‖ ≤ R
    · simpa [hb, hx] using hx.trans (le_abs_self R)
    · simp [hb, hx]
  -- The conditional expectations of the truncations are bounded, hence uniformly integrable.
  have hUI : UniformIntegrable (fun i ↦ μ[b i | ℱ i]) p μ :=
    uniformIntegrable_of_eLpNorm_le hp_top.lt_top ENNReal.ofReal_ne_top fun i ↦
      (eLpNorm_condExp_le_eLpNorm (b i) le_top).trans (hbR i)
  obtain ⟨δ, hδ, hδb⟩ := unifIntegrable_iff.1 hUI.unifIntegrable _ (ENNReal.half_pos hε.ne')
  refine ⟨δ, hδ, fun i s hs ↦ ?_⟩
  have hsub : μ[f i | ℱ i] =ᵐ[μ] μ[b i | ℱ i] + μ[f i - b i | ℱ i] := by
    filter_upwards [condExp_sub (hfi i) (hbi i) (ℱ i)] with x hx
    simp [hx]
  calc eLpNorm (μ[f i | ℱ i]) p (μ.restrict s)
      = eLpNorm (μ[b i | ℱ i] + μ[f i - b i | ℱ i]) p (μ.restrict s) :=
        eLpNorm_congr_ae (ae_restrict_of_ae hsub)
    _ ≤ eLpNorm (μ[b i | ℱ i]) p (μ.restrict s) + eLpNorm (μ[f i - b i | ℱ i]) p (μ.restrict s) :=
        eLpNorm_add_le hp
    _ ≤ ε / 2 + ε / 2 := add_le_add (hδb i s hs) <|
        (eLpNorm_restrict_le _ _ _ _).trans <|
          (eLpNorm_condExp_le_eLpNorm _ hp).trans (hR i)
    _ = ε := ENNReal.add_halves ε

end MeasureTheory
