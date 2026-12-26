/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Steps
public import TauCeti.Probability.Process.Filtration.Progressive
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.SingleJump.ThinSet
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Removing the large jumps of a process

Let `X` be an adapted càdlàg process and `X₋` its left-limit process
(`MeasureTheory.leftLimProcess`), whose value at `t ≠ ⊥` is the left limit of the path at `t`, or
the value at the predecessor of `t` when there is one. The jump of `X` at `t` is
`ΔX t = X t - X₋ t`, which is `0` at `t = ⊥`.

Under the usual conditions, the jumps of `X` at the points of a progressive set `J`, whose sections
have finitely many points up to any time, can be collected in an adapted càdlàg process of finite
variation `B t = ∑ s ∈ J with s ≤ t, ΔX s`. It starts at `0`, jumps like `X` at the points of `J`,
and does not jump elsewhere (`MeasureTheory.StronglyAdapted.exists_jump_eq_ite_mem`). The integrals
of nonnegative functions against the variation of `dB` are bounded by the corresponding sums over
the jumps (`MeasureTheory.StronglyAdapted.exists_jump_eq_ite_mem_and_lintegral_le`). The jumps of
`X` of norm larger than `c > 0` are finitely many up to any time, so that they form such a process
(`MeasureTheory.StronglyAdapted.exists_jump_eq_ite_lt_norm_jump`).

The main result is `MeasureTheory.StronglyAdapted.exists_jump_le`. Let `V` be a progressive process,
for instance a predictable integrand, and `L` a continuous bilinear map, such that almost surely
the times `t` with `‖L (V t) (ΔX t)‖ > d` are finitely many up to any time. Then there is an adapted
càdlàg process `B` of finite variation, against which `V` is integrable, such that the jumps of
`X - B` satisfy `‖Δ(X - B)‖ ≤ c` everywhere and `‖L V Δ(X - B)‖ ≤ d` almost surely. The process `V`
need not be bounded.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, 1992, 7.16.
* J. Jacod, *Intégrales stochastiques par rapport à une semimartingale vectorielle et changements
  de filtration*, Séminaire de Probabilités XIV, Springer, 1980.
* J. Mémin, *Espaces de semi martingales et changement de probabilité*, Zeitschrift für
  Wahrscheinlichkeitstheorie und verwandte Gebiete 52, 1980.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 23.5.

## Provenance

`exists_jump_eq_ite_mem` and `exists_jump_eq_ite_lt_norm_jump` follow the declarations with the
same names in brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/Decomposition.lean` by Rémy Degenne. Here the jumps are
expressed with the left-limit process.
-/

public section

open Filter Set TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup E] {X : ι → Ω → E}

/-- Up to any time, a càdlàg path has only finitely many jumps of norm larger than `c > 0`. -/
private theorem finite_setOf_lt_norm_jump {ω : Ω} (hX : IsCadlag (X · ω)) {c : ℝ} (hc : 0 < c)
    (t : ι) : ({s | c < ‖X s ω - leftLimProcess X s ω‖} ∩ Iic t).Finite := by
  simpa only [dist_eq_norm_sub'] using hX.finite_setOf_dist_gt_of_tendsto_coe_Iio
    (fun s ↦ tendsto_coe_Iio_leftLimProcess (hX.tendsto_nhdsLT s)) hc t

variable [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- The jumps of a strongly adapted càdlàg process form a strongly progressive process. -/
private theorem StronglyAdapted.isStronglyProgressive_jump (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyProgressive 𝓕 fun t ω ↦ X t ω - leftLimProcess X t ω := fun t ↦
  (hX.isStronglyProgressive_of_isRightContinuous (fun ω ↦ (hXc ω).isRightContinuous) t).sub
    ((hX.isStronglyPredictable_leftLimProcess_of_isCadlag hXc).isStronglyProgressive t)

variable [StandardBorelSpace ι]

section Thin

variable {J : Set (ι × Ω)} [DecidablePred (· ∈ J)]

/-- **The jumps on a progressive thin set.** Let `X` be strongly adapted with càdlàg paths, and let
`J` be a progressive set whose sections have finitely many points up to any time. Under the usual
conditions, there is an adapted càdlàg process `B` with locally bounded variation, starting at `0`,
whose jumps are those of `X` on `J` and `0` elsewhere. It is the sum of the jumps of `X` on `J`.

The filtration is right-continuous with complete trims of the s-finite measure `P`, in particular
under `𝓕.IsComplete P`. -/
theorem StronglyAdapted.exists_jump_eq_ite_mem
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (P : Measure Ω) [SFinite P] [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete]
    (hJ : MeasurableSet[𝓕.progressive] J)
    (hJ_fin : ∀ ω t, ({s | (s, ω) ∈ J} ∩ Iic t).Finite) :
    ∃ B : ι → Ω → E, StronglyAdapted 𝓕 B ∧ (∀ ω, IsCadlag (B · ω)) ∧
      (∀ ω, LocallyBoundedVariationOn (B · ω) univ) ∧ (∀ ω, B ⊥ ω = 0) ∧
      (∀ ω t, B t ω - leftLimProcess B t ω =
        if (t, ω) ∈ J then X t ω - leftLimProcess X t ω else 0) ∧
      ∀ ω t, B t ω = ∑ s ∈ (hJ_fin ω t).toFinset, (X s ω - leftLimProcess X s ω) := by
  let Y (t : ι) (ω : Ω) : E := X t ω - leftLimProcess X t ω
  let B : ι → Ω → E := sumSingleJump (nthDebut J) fun n ↦ stoppedValue Y (nthDebut J n)
  have hfin (ω : Ω) := finite_setOf_nthDebut_le_of_forall_finite_inter_Iic (hJ_fin ω)
  refine ⟨B, (hX.isStronglyProgressive_jump hXc).stronglyAdapted_sumSingleJump_nthDebut P hJ hJ_fin,
    fun ω ↦ isCadlag_sumSingleJump (hfin ω),
    fun ω ↦ locallyBoundedVariationOn_sumSingleJump (hfin ω) univ,
    fun ω ↦ sumSingleJump_bot fun n hn ↦ by simp [stoppedValue_of_eq hn, Y], fun ω t ↦ ?_,
    fun ω ↦ sumSingleJump_nthDebut_stoppedValue (hJ_fin ω) Y⟩
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  · rw [leftLimProcess_sumSingleJump (hfin ω t) (mt IsMin.eq_bot ht), sub_eq_iff_eq_add',
      ← tsum_indicator_nthDebut_eq_stoppedValue (fun b _ ↦ hJ_fin ω b) Y t]
    exact sumSingleJump_eq_add (hfin ω t)

/-- **The jumps on a progressive thin set, with controlled variation.** Let `X` be strongly adapted
with càdlàg paths, and let `J` be a progressive set whose sections have finitely many points up to
any time. Under the usual conditions, there is an adapted càdlàg process `B` with locally bounded
variation, starting at `0`, whose jumps are those of `X` on `J` and `0` elsewhere, such that
`∫_{]⊥, t]} f |dB| ≤ ∑ s ∈ J with s ≤ t, f s * ‖ΔX s‖` for every function `f ≥ 0`, measurable or
not.

The integral up to `t` is that against the variation of the Stieltjes vector measure of the path
stopped at `t`, which has no atom at `⊥`. The stopped path has bounded variation by
`LocallyBoundedVariationOn.boundedVariationOn_comp_min`. -/
theorem StronglyAdapted.exists_jump_eq_ite_mem_and_lintegral_le [CompleteSpace E]
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (P : Measure Ω) [SFinite P] [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete]
    (hJ : MeasurableSet[𝓕.progressive] J)
    (hJ_fin : ∀ ω t, ({s | (s, ω) ∈ J} ∩ Iic t).Finite) :
    ∃ B : ι → Ω → E, StronglyAdapted 𝓕 B ∧ (∀ ω, IsCadlag (B · ω)) ∧
      (∀ ω, LocallyBoundedVariationOn (B · ω) univ) ∧ (∀ ω, B ⊥ ω = 0) ∧
      (∀ ω t, B t ω - leftLimProcess B t ω =
        if (t, ω) ∈ J then X t ω - leftLimProcess X t ω else 0) ∧
      ∀ ω t (hv : BoundedVariationOn (fun s ↦ B (min s t) ω) univ) (f : ι → ℝ≥0∞),
        ∫⁻ s, f s ∂hv.stieltjesMeasure.variation ≤
          ∑ s ∈ (hJ_fin ω t).toFinset, f s * ‖X s ω - leftLimProcess X s ω‖ₑ := by
  obtain ⟨B, hB, hBc, hBv, hB₀, hBJ, hBs⟩ := hX.exists_jump_eq_ite_mem hXc P hJ hJ_fin
  exact ⟨B, hB, hBc, hBv, hB₀, hBJ, fun ω _ hv f ↦
    hv.lintegral_variation_stieltjesMeasure_le_of_eq_sum_inter_Iic (hJ_fin ω) (hBs ω) f⟩

end Thin

/-- **The large jumps of an adapted càdlàg process.** Let `X` be strongly adapted with càdlàg paths,
and let `c > 0`. Under the usual conditions, there is an adapted càdlàg process `B` with locally
bounded variation, starting at `0`, whose jumps are the jumps of `X` of norm larger than `c`. -/
theorem StronglyAdapted.exists_jump_eq_ite_lt_norm_jump
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (P : Measure Ω) [SFinite P] [𝓕.IsRightContinuous] [∀ t, (P.trim (𝓕.le t)).IsComplete]
    {c : ℝ} (hc : 0 < c) :
    ∃ B : ι → Ω → E, StronglyAdapted 𝓕 B ∧ (∀ ω, IsCadlag (B · ω)) ∧
      (∀ ω, LocallyBoundedVariationOn (B · ω) univ) ∧ (∀ ω, B ⊥ ω = 0) ∧
      ∀ ω t, B t ω - leftLimProcess B t ω =
        if c < ‖X t ω - leftLimProcess X t ω‖ then X t ω - leftLimProcess X t ω else 0 := by
  classical
  obtain ⟨B, hB, hBc, hBv, hB₀, hBJ, -⟩ := hX.exists_jump_eq_ite_mem hXc P
    ((hX.isStronglyProgressive_jump hXc).measurableSet_progressive_lt_norm c)
    fun ω ↦ finite_setOf_lt_norm_jump (hXc ω) hc
  exact ⟨B, hB, hBc, hBv, hB₀, fun ω t ↦ by simpa using hBJ ω t⟩

/-- **Removing the large jumps** (Mémin, Jacod). Let `X` be strongly adapted with càdlàg paths, `V`
a progressive process and `L` a continuous bilinear map. Suppose that almost surely, only finitely
many times `s` up to any time satisfy `‖L (V s) (ΔX s)‖ > d`. Under the usual conditions, for
`c > 0` and `d ≥ 0` there is an adapted càdlàg process `B` with locally bounded variation, starting
at `0`, such that

* the paths of `V` are integrable up to any time against the paths of `B`;
* the jumps of `X - B` have norm at most `c`;
* almost surely, the images by `L (V t)` of the jumps of `X - B` have norm at most `d`. -/
theorem StronglyAdapted.exists_jump_le [NormedSpace ℝ E] [CompleteSpace E]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] {V : ι → Ω → F}
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (P : Measure Ω) [SFinite P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (hV : IsStronglyProgressive 𝓕 V) (L : F →L[ℝ] E →L[ℝ] G) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hfin : ∀ᵐ ω ∂P, ∀ t,
      ({s | d < ‖L (V s ω) (X s ω - leftLimProcess X s ω)‖} ∩ Iic t).Finite) :
    ∃ B : ι → Ω → E, StronglyAdapted 𝓕 B ∧ (∀ ω, IsCadlag (B · ω)) ∧
      (∀ ω, LocallyBoundedVariationOn (B · ω) univ) ∧ (∀ ω, B ⊥ ω = 0) ∧
      (∀ ω t (hv : BoundedVariationOn (fun s ↦ B (min s t) ω) univ),
        hv.stieltjesMeasure.Integrable (V · ω)) ∧
      (∀ ω t, ‖(X - B) t ω - leftLimProcess (X - B) t ω‖ ≤ c) ∧
      ∀ᵐ ω ∂P, ∀ t, ‖L (V t ω) ((X - B) t ω - leftLimProcess (X - B) t ω)‖ ≤ d := by
  classical
  let Y (t : ι) (ω : Ω) : E := X t ω - leftLimProcess X t ω
  have hY : IsStronglyProgressive 𝓕 Y := hX.isStronglyProgressive_jump hXc
  -- The event on which the jumps with a large image are locally finite is known at every time.
  let N : Set Ω := {ω | ∀ t, ({s | d < ‖L (V s ω) (Y s ω)‖} ∩ Iic t).Finite}
  have hN (t : ι) : MeasurableSet[𝓕 t] N :=
    (Filtration.IsComplete.measurableSet_of_null (μ := P) (ae_iff.1 hfin) t).of_compl
  let J₁ : Set (ι × Ω) := {p | c < ‖Y p.1 p.2‖}
  let J₂ : Set (ι × Ω) := {p | d < ‖N.indicator (fun ω ↦ L (V p.1 ω) (Y p.1 ω)) p.2‖}
  have hJ : MeasurableSet[𝓕.progressive] (J₁ ∪ J₂) := by
    have hLV : IsStronglyProgressive 𝓕 fun t ω ↦ L (V t ω) (Y t ω) := fun t ↦
      L.continuous₂.comp_stronglyMeasurable ((hV t).prodMk (hY t))
    exact (hY.measurableSet_progressive_lt_norm c).union
      ((hLV.indicator hN).measurableSet_progressive_lt_norm d)
  have hJ_fin (ω : Ω) (t : ι) : ({s | (s, ω) ∈ J₁ ∪ J₂} ∩ Iic t).Finite := by
    have h₁ : ({s | (s, ω) ∈ J₁} ∩ Iic t).Finite := finite_setOf_lt_norm_jump (hXc ω) hc t
    have h₂ : ({s | (s, ω) ∈ J₂} ∩ Iic t).Finite := by
      by_cases hω : ω ∈ N
      · simpa [J₂, hω] using hω t
      · simp [J₂, hω, hd.not_gt]
    refine (h₁.union h₂).subset ?_
    rintro s ⟨hs | hs, hst⟩
    exacts [.inl ⟨hs, hst⟩, .inr ⟨hs, hst⟩]
  obtain ⟨B, hB, hBc, hBv, hB₀, hBJ, hBs⟩ := hX.exists_jump_eq_ite_mem hXc P hJ hJ_fin
  -- The jumps of `X - B` are those of `X` outside `J₁ ∪ J₂`.
  have hjump (ω : Ω) (t : ι) : (X - B) t ω - leftLimProcess (X - B) t ω =
      if (t, ω) ∈ J₁ ∪ J₂ then 0 else Y t ω := by
    rw [leftLimProcess_sub ((hXc ω).tendsto_nhdsLT t) ((hBc ω).tendsto_nhdsLT t), Pi.sub_apply,
      Pi.sub_apply, sub_sub_sub_comm, hBJ ω t]
    split_ifs <;> simp [Y]
  refine ⟨B, hB, hBc, hBv, hB₀, fun ω _ hv ↦
    hv.integrable_stieltjesMeasure_of_eq_sum_inter_Iic (hJ_fin ω) (hBs ω) _, fun ω t ↦ ?_, ?_⟩
  · rw [hjump ω t]
    split_ifs with h
    · simpa using hc.le
    · exact not_lt.1 fun h' ↦ h (.inl h')
  · filter_upwards [hfin] with ω hω t
    rw [hjump ω t]
    split_ifs with h
    · simpa using hd
    · exact not_lt.1 fun h' ↦ h (.inr (by simpa [J₂, show ω ∈ N from hω] using h'))

end MeasureTheory
