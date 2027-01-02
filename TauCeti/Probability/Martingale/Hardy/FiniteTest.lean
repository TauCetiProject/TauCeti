/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Hardy.Space
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Order.Filter.AtTopBot.Prod
import TauCeti.Probability.Martingale.Convergence.Relative
import TauCeti.Probability.Martingale.Convergence.Tail
import TauCeti.Probability.Martingale.Difference.Truncation
import TauCeti.Probability.Process.Filtration.BackwardLimit

/-!
# Finite tests are dense in the martingale Hardy spaces

Let `ℱ` be a filtration indexed by `ℤ` with σ-finite levels. A *finite test* on the window `[a, b]`
is a martingale on a cover (`TauCeti.MartingaleOnCover`) that is constant up to time `a` and from
time `b` on. Its terminal value `g b` is an input of the martingale Hardy space `Hᵖ`
(`TauCeti.MartingaleHardySpace`) as soon as it lies in `Lᵖ`, and its `Hᵖ` norm is then the `Lᵖ` norm
of its running maximum at time `b`. Both facts concern only the levels up to time `b`, so they hold
for martingales that are not constant after time `b`.

For `1 ≤ p < ∞` the terminal values of finite tests are dense in `Hᵖ`. An input is approximated in
the `Hᵖ` norm by keeping its backward limit and its martingale differences in a window `(a, b]`.
This includes the endpoint `p = 1`, whereas finite tests are in general not dense in `L¹`
(`TauCeti.not_dense_setOf_ae_eq_halfLineAtomFiltration`). Hence a continuous map from `Hᵖ` into a
Hausdorff space is determined by its values on finite tests. This identifies the extension to `Hᵖ`
of an operator defined on finite tests, such as a martingale transform.

## Main results

* `TauCeti.MartingaleOnCover.mem_martingaleHardySpace`: if a martingale on a cover `g` is almost
  everywhere constant up to some time, then `g b` belongs to `Hᵖ` as soon as it lies in `Lᵖ`.
* `TauCeti.MartingaleOnCover.eMartingaleHardyNorm_eq_eLpNorm_runningMax`: the maximal norm of `g b`
  is `‖max_{j ≤ b} ‖g j‖‖_p`. `TauCeti.MartingaleHardySpace.eNorm_eq_eLpNorm_runningMax` is the
  version for elements of `Hᵖ`.
* `TauCeti.MartingaleHardySpace.dense_setOf_ae_eq_martingaleOnCover`: density of finite tests in
  `Hᵖ` for `1 ≤ p < ∞`.
* `TauCeti.MartingaleHardySpace.eq_of_forall_finiteTest`: continuous maps from `Hᵖ` into a Hausdorff
  space that agree on finite tests are equal.

## Implementation notes

The density and extensionality statements follow the `Lᵖ` versions for `1 < p < ∞`,
`TauCeti.dense_setOf_ae_eq_martingaleOnCover` and `TauCeti.eq_of_forall_finiteTest`, in
`TauCeti.Probability.Martingale.Convergence.Generated`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5.a, pp. 221–226.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {Ω 𝕜 E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The maximal norm of a value of a martingale.** Let the measure be σ-finite on every level of a
filtration indexed by `ℤ`, and let `1 ≤ p ≤ ∞`. If `g` is a martingale on a cover, then the extended
maximal norm of an `Lᵖ` class that is almost everywhere equal to `g b` is the `Lᵖ` norm of the
running maximum of `g` at time `b`. -/
theorem MartingaleOnCover.eMartingaleHardyNorm_eq_eLpNorm_runningMax {g : ℤ → Ω → E}
    (hg : MartingaleOnCover g ℱ μ) {b : ℤ} {u : Lp E p μ} (hu : u =ᵐ[μ] g b) :
    eMartingaleHardyNorm ℱ u = eLpNorm (runningMax g b) p μ := by
  -- The levels of `g` stopped at time `b` are relative conditional expectations of `u`.
  have hrel (j : ℤ) : IsRelativeCondExp (ℱ.le j) μ u (g (min j b)) :=
    ((hg.min_const b).isRelativeCondExp (le_max_left j b)).congr_left
      (by simpa only [min_eq_right (le_max_right j b)] using hu.symm)
  rw [eMartingaleHardyNorm_eq_eLpNorm_of_isRelativeCondExp hrel]
  congr 1 with ω
  rw [runningMax_def]
  exact Function.Surjective.iSup_comp
    (f := fun j : ℤ ↦ (⟨min j b, min_le_right j b⟩ : {i : ℤ // i ≤ b}))
    (fun i ↦ ⟨i, Subtype.ext (min_eq_left i.property)⟩) fun i ↦ ‖g i ω‖ₑ

/-- **Values of martingales with a constant past are `Hᵖ` inputs.** Let the measure be σ-finite on
every level of a filtration indexed by `ℤ`, and let `1 ≤ p ≤ ∞`. If a martingale on a cover `g` is
almost everywhere constant up to some time `a`, and `g b ∈ Lᵖ`, then the almost everywhere class of
`g b` belongs to the martingale Hardy space `Hᵖ`. This applies to finite tests. -/
theorem MartingaleOnCover.mem_martingaleHardySpace {g : ℤ → Ω → E}
    (hg : MartingaleOnCover g ℱ μ) {a b : ℤ} (ha : ∀ j ≤ a, g j =ᵐ[μ] g a)
    (hgb : MemLp (g b) p μ) {u : Ω →ₘ[μ] E} (hu : u =ᵐ[μ] g b) :
    u ∈ MartingaleHardySpace 𝕜 E p ℱ μ := by
  have huLp : u ∈ Lp E p μ := Lp.mem_Lp_iff_memLp.2 (hgb.ae_eq hu.symm)
  refine mem_martingaleHardySpace_iff.2 ⟨huLp, ((hg.stronglyAdapted b).mono
    (le_iSup ℱ b)).aestronglyMeasurable.congr hu.symm, ?_⟩
  rw [hg.eMartingaleHardyNorm_eq_eLpNorm_runningMax (u := ⟨u, huLp⟩) hu]
  exact hg.eLpNorm_runningMax_lt_top (min_le_right a b) (fun j hj ↦
    (ha j (hj.trans (min_le_left a b))).trans (ha _ (min_le_left a b)).symm) Fact.out hgb

namespace MartingaleHardySpace

/-- **The `Hᵖ` norm of a value of a martingale.** Let the measure be σ-finite on every level of a
filtration indexed by `ℤ`, and let `1 ≤ p ≤ ∞`. If `g` is a martingale on a cover, then the norm of
an element of the martingale Hardy space `Hᵖ` that is almost everywhere equal to `g b` is the `Lᵖ`
norm of the running maximum of `g` at time `b`. -/
theorem eNorm_eq_eLpNorm_runningMax {u : MartingaleHardySpace 𝕜 E p ℱ μ} {g : ℤ → Ω → E}
    (hg : MartingaleOnCover g ℱ μ) {b : ℤ} (hu : u =ᵐ[μ] g b) :
    ‖u‖ₑ = eLpNorm (runningMax g b) p μ := by
  rw [← eMartingaleHardyNorm_toLpCLM]
  exact hg.eMartingaleHardyNorm_eq_eLpNorm_runningMax (by rwa [coe_toLpCLM_apply])

/-- **Density of finite tests in `Hᵖ`.** Let the measure be σ-finite on every level of a filtration
indexed by `ℤ`, and let `1 ≤ p < ∞`. The elements of the martingale Hardy space `Hᵖ` that are almost
everywhere equal to the terminal value `g b` of a martingale on a cover `g` that is constant up to a
time `a` and from a time `b ≥ a` on form a dense subset in the `Hᵖ` norm. -/
theorem dense_setOf_ae_eq_martingaleOnCover (hp_top : p ≠ ∞) :
    Dense {u : MartingaleHardySpace 𝕜 E p ℱ μ | ∃ a b : ℤ, a ≤ b ∧ ∃ g : ℤ → Ω → E,
      MartingaleOnCover g ℱ μ ∧ (∀ j ≤ a, g j = g a) ∧ (∀ j, b ≤ j → g j = g b) ∧
        u =ᵐ[μ] g b} := by
  refine fun u ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hp : 1 ≤ p := Fact.out
  have hu : MemLp u p μ := memLp u
  have hσ (j : ℤ) : SigmaIntegrable (ℱ j) u μ := hu.sigmaIntegrable (ℱ.le j) hp
  -- The martingale `F` generated by `u`, with its tail-measurable backward limit `c`.
  choose f hf using fun j ↦ (hσ j).exists_isRelativeCondExp (ℱ.le j)
  obtain ⟨F, hF, hFu, -⟩ := hu.exists_martingaleOnCover_ae_eq hp hf
  have hFm (j : ℤ) : AEStronglyMeasurable (F j) μ :=
    ((hF.stronglyAdapted j).mono (ℱ.le j)).aestronglyMeasurable
  have hFM : eLpNorm (fun ω ↦ ⨆ j, ‖F j ω‖ₑ) p μ < ∞ := by
    rw [← eNorm_eq_eLpNorm_of_isRelativeCondExp hFu]
    exact eNorm_lt_top
  obtain ⟨-, c', -, -, -, hc'p, -, -, hc', -⟩ :=
    hF.exists_tendsto_atBot hp hp_top ((hFu 0).memLp hp hu)
  let c (ω : Ω) : E := limUnder atBot (F · ω)
  have hcm : StronglyMeasurable[⨅ j, ℱ j] c :=
    hF.stronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot
  have hc'c : c' =ᵐ[μ] c := hc'.mono fun ω hω ↦ hω.limUnder_eq.symm
  have hc : ∀ᵐ ω ∂μ, Tendsto (F · ω) atBot (𝓝 (c ω)) :=
    hc'.mono fun ω hω ↦ tendsto_nhds_limUnder ⟨_, hω⟩
  -- Forward in time, `F` converges to `u`, because `u` is measurable for `⨆ j, ℱ j`.
  have hfwd := (hσ 0).tendsto_ae_of_isRelativeCondExp_int (fun j _ ↦ hFu j)
    (((hσ 0).mono_measurableSpace (le_iSup (fun j ↦ ℱ j) 0)).isRelativeCondExp_self
      (aestronglyMeasurable_terminal u))
  -- Truncating the differences of `F` to a long window gives a finite test close to `u`.
  obtain ⟨t, ht, hεt⟩ := (eventually_fst_le_snd_atBot_prod_atTop.and
    ((tendsto_eLpNorm_iSup_eNorm_sub_truncateDifferences hp_top hFm hFM hc
      (hfwd.mono fun ω hω ↦ ⟨u ω, hω⟩)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))).exists
  let W : ℤ → Ω → E := truncateDifferences c F t.1 t.2
  have hW : MartingaleOnCover W ℱ μ :=
    hF.truncateDifferences (martingaleOnCover_const_fun (fun j ↦ hcm.mono (iInf_le _ j))
      fun j ↦ (hc'p.ae_eq hc'c).sigmaIntegrable (ℱ.le j) hp) t.1 t.2
  have hWa (j : ℤ) (hj : j ≤ t.1) : W j = W t.1 :=
    (truncateDifferences_of_le hj ht).trans (truncateDifferences_of_le le_rfl ht).symm
  have hWb (j : ℤ) (hj : t.2 ≤ j) : W j = W t.2 :=
    (truncateDifferences_of_ge ht hj).trans (truncateDifferences_of_ge ht le_rfl).symm
  have hWp : MemLp (W t.2) p μ :=
    memLp_truncateDifferences (zero_lt_one.trans_le hp).ne' hFm hFM hc t.1 t.2 t.2
  let w : MartingaleHardySpace 𝕜 E p ℱ μ := ⟨_, hW.mem_martingaleHardySpace
    (fun j hj ↦ .of_eq (hWa j hj)) hWp (AEEqFun.coeFn_mk _ hWp.aestronglyMeasurable)⟩
  have hw : w =ᵐ[μ] W t.2 := AEEqFun.coeFn_mk _ _
  refine ⟨w, ⟨t.1, t.2, ht, W, hW, hWa, hWb, hw⟩, ?_⟩
  have hsub (j : ℤ) : IsRelativeCondExp (ℱ.le j) μ (u - w : MartingaleHardySpace 𝕜 E p ℱ μ)
      (F j - W j) :=
    ((hFu j).sub ((hW.isRelativeCondExp (le_max_left j t.2)).congr_left
      ((EventuallyEq.of_eq (hWb _ (le_max_right j t.2))).trans hw.symm)) (hσ j)
      ((memLp w).sigmaIntegrable (ℱ.le j) hp)).congr_left (coeFn_sub u w).symm
  rw [dist_eq_norm_sub, ← toReal_eNorm, eNorm_eq_eLpNorm_of_isRelativeCondExp hsub]
  exact ENNReal.toReal_lt_of_lt_ofReal hεt

/-- **Continuous maps on `Hᵖ` are determined by finite tests.** Let the measure be σ-finite on every
level of a filtration indexed by `ℤ`, and let `1 ≤ p < ∞`. Two continuous maps from the martingale
Hardy space `Hᵖ` to a Hausdorff space are equal if they agree at the terminal values `g b` of the
martingales on a cover `g` that are constant up to a time `a` and from a time `b ≥ a` on. -/
theorem eq_of_forall_finiteTest (hp_top : p ≠ ∞) {X : Type*} [TopologicalSpace X] [T2Space X]
    {S T : MartingaleHardySpace 𝕜 E p ℱ μ → X} (hS : Continuous S) (hT : Continuous T)
    (hST : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) →
      ∀ u : MartingaleHardySpace 𝕜 E p ℱ μ, u =ᵐ[μ] g b → S u = T u) : S = T :=
  hS.ext_on (dense_setOf_ae_eq_martingaleOnCover hp_top) hT
    fun u ⟨_, _, hab, _, hg, hga, hgb, hu⟩ ↦ hST hab hg hga hgb u hu

end MartingaleHardySpace

end TauCeti
