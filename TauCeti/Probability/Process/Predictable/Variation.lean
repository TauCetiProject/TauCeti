/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Variation
import TauCeti.Topology.EMetricSpace.BoundedVariation.LeftApproximation
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# Predictability of the variation of a predictable process

Let `X` be a process with right-continuous paths, indexed by a second-countable linear order with a
least element, and with values in an extended pseudometric space. If `X` is predictable, then so
are its extended variation on `[a, t]`, as a process in `t`
(`MeasureTheory.IsStronglyPredictable.eVariationOn_Icc`), and its variation process from the initial
time (`MeasureTheory.IsStronglyPredictable.variationProcess`). In particular the variation process
of a predictable process of finite variation is predictable. There is no assumption on the
filtration, the values need not form a complete space, the variation can be infinite, and the index
can have points which cover another one. On `ℕ`, the statement is that the variation up to `n + 1`
is known at time `n` if `X` is predictable.

The variation is in general not left-continuous in `t` (for paths of locally bounded variation it is
only right-continuous), so its predictability does not follow from its adaptedness: it uses that `X`
itself is predictable. For an adapted `X`, the extended variation on `[a, t)` is predictable
(`MeasureTheory.StronglyAdapted.isStronglyPredictable_eVariationOn_Ico`).

## Proof

For a time `t > a` and a time `s < t` close to `t`, the variation on `[a, t]` is close to the
variation on `[a, s]` plus the last increment `edist (X s ω) (X t ω)`. Take for `s` the left steps
of `t` along an increasing sequence of finite sets of times. The variation on `[a, s]` and the value
of `X` at `s` are then predictable, because they are sampled from adapted processes in the strict
past, and the value of `X` at `t` is predictable by assumption. This does not use the left limits of
`X`, which may not exist if the values are not in a complete space.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Proposition I.3.3.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §23.2.

## Provenance

The predictability of the variation process of a predictable process is proved in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Compensator/PredictableVariation.lean` by Rémy Degenne, declaration
`HasFiniteVariation.isStronglyPredictable_variationProcess`. That proof is for processes of finite
variation with values in a complete space, and adds the jumps to the left-limit process. The
statements and proofs here are different, and no code was copied.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {m : MeasurableSpace Ω} {ℱ : Filtration ι m}
  [PseudoEMetricSpace E] {X : ι → Ω → E}

namespace MeasureTheory.StronglyAdapted

/-- The extended variation accumulated from time `a` strictly before time `t`, by a strongly adapted
process whose paths are right-continuous on `[a, ∞)`, is a predictable process, without any
finiteness assumption on the variation. -/
theorem isStronglyPredictable_eVariationOn_Ico (hX : StronglyAdapted ℱ X) {a : ι}
    (hc : ∀ ω, IsRightContinuousOn (X · ω) (Ici a)) :
    IsStronglyPredictable ℱ fun t ω ↦ eVariationOn (X · ω) (Ico a t) := by
  obtain ⟨s, -, hs, hs'⟩ := exists_seq_finset_tendsto_leftStep ι
  refine stronglyMeasurable_of_tendsto atTop
    (fun n ↦ (hX.eVariationOn_Icc hc).isStronglyPredictable_comp_leftStep (s n))
    (tendsto_pi_nhds.2 fun ⟨t, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  rcases le_or_gt t a with hta | hat
  · -- up to time `a`, all the variations are on sets with at most one point
    have h (n : ℕ) : eVariationOn (X · ω) (Icc a ((s n).leftStep t)) = 0 :=
      eVariationOn.subsingleton _ (subsingleton_Icc_of_ge ((Finset.leftStep_le _ _).trans hta))
    simp [h, Ico_eq_empty hta.not_gt]
  -- the variations on `[a, r]`, completed by their left limit at `t`
  let g : ι → ℝ≥0∞ :=
    Function.update (fun r ↦ eVariationOn (X · ω) (Icc a r)) t (eVariationOn (X · ω) (Ico a t))
  have hg {r : ι} (hr : r < t) : g r = eVariationOn (X · ω) (Icc a r) :=
    Function.update_of_ne hr.ne _ _
  have hgt : g t = eVariationOn (X · ω) (Ico a t) := Function.update_self _ _ _
  have hcont : ContinuousWithinAt g (Iio t) t := by
    have h := eVariationOn.tendsto_inter_Iic_nhdsLT (X · ω) (Ici a) t
    simp only [Ici_inter_Iic, Ici_inter_Iio] at h
    rw [ContinuousWithinAt, hgt]
    exact h.congr' (eventually_mem_nhdsWithin.mono fun r hr ↦ (hg hr).symm)
  have hcov (p : ι) (hp : p ⋖ t) : g t = g p := by
    rw [hgt, hg hp.lt, ← Ici_inter_Iio, ← Ici_inter_Iic, hp.Iio_eq]
  rw [← hgt]
  exact (hcont.tendsto_comp_leftStep hcov (fun p ↦ hs p t) (hs' t)).congr fun n ↦
    hg (Finset.leftStep_lt hat.ne_bot)

end MeasureTheory.StronglyAdapted

namespace MeasureTheory.IsStronglyPredictable

/-- The extended variation accumulated from time `a` by a predictable process whose paths are
right-continuous on `[a, ∞)` is predictable, without any finiteness assumption on the variation. -/
theorem eVariationOn_Icc (hX : IsStronglyPredictable ℱ X) {a : ι}
    (hc : ∀ ω, IsRightContinuousOn (X · ω) (Ici a)) :
    IsStronglyPredictable ℱ fun t ω ↦ eVariationOn (X · ω) (Icc a t) := by
  let : MeasurableSpace ι := borel ι
  have : BorelSpace ι := ⟨rfl⟩
  have hXa : StronglyAdapted ℱ X := hX.stronglyAdapted
  obtain ⟨s, -, hs, hs'⟩ := exists_seq_finset_tendsto_leftStep ι
  -- After time `a`, approximate by the variation up to the left step plus the last increment.
  have hmeas (n : ℕ) : StronglyMeasurable[ℱ.predictable] ((Ioi a ×ˢ univ).indicator
      fun p : ι × Ω ↦ eVariationOn (X · p.2) (Icc a ((s n).leftStep p.1)) +
        edist (X ((s n).leftStep p.1) p.2) (X p.1 p.2)) :=
    (StronglyMeasurable.add ((hXa.eVariationOn_Icc hc).isStronglyPredictable_comp_leftStep (s n))
      ((hXa.isStronglyPredictable_comp_leftStep (s n)).edist hX)).indicator
      (measurableSet_predictable_Ioi_prod .univ)
  refine stronglyMeasurable_of_tendsto atTop hmeas (tendsto_pi_nhds.2 fun ⟨t, ω⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  rcases le_or_gt t a with hta | hat
  · simp [hta.not_gt, eVariationOn.subsingleton _ (subsingleton_Icc_of_ge hta)]
  simp only [indicator_of_mem (show (t, ω) ∈ Ioi a ×ˢ (univ : Set Ω) from ⟨hat, mem_univ _⟩)]
  -- at time `t` itself the last increment vanishes, so the approximants are left-continuous at `t`
  let g (r : ι) : ℝ≥0∞ := eVariationOn (X · ω) (Icc a r) + edist (X r ω) (X t ω)
  have hgt : g t = eVariationOn (X · ω) (Icc a t) := by simp [g]
  have hcont : ContinuousWithinAt g (Iio t) t := by
    have h := eVariationOn.tendsto_inter_Iic_add_edist (X · ω) (s := Ici a) (x := t) hat.le
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat))] at h
    simp only [Ici_inter_Iic] at h
    rwa [ContinuousWithinAt, hgt]
  have hcov (p : ι) (hp : p ⋖ t) : g t = g p := by
    have h := eVariationOn.inter_Iic_eq_add_edist_of_isGreatest (X · ω) (s := Ici a) (x := t)
      ⟨⟨hp.le_of_lt hat, hp.lt⟩, fun _ hy ↦ hp.le_of_lt hy.2⟩ hat.le
    rw [Ici_inter_Iic, Ici_inter_Iic] at h
    exact hgt.trans h
  rw [← hgt]
  exact hcont.tendsto_comp_leftStep hcov (fun p ↦ hs p t) (hs' t)

/-- The variation process from the initial time of a predictable process with right-continuous paths
is predictable. In particular this holds for a predictable process of finite variation. The
filtration is arbitrary. For paths of locally bounded variation the values of the variation process
are the finite variations of the path, not an infinite-value fallback. -/
protected theorem variationProcess (hX : IsStronglyPredictable ℱ X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) :
    IsStronglyPredictable ℱ (TauCeti.variationProcess X ⊥) := by
  have h := (hX.eVariationOn_Icc (a := ⊥) fun ω ↦ (hc ω).isRightContinuousOn).measurable
  simpa only [IsStronglyPredictable, Function.uncurry_def, variationProcess_of_le bot_le] using
    h.ennreal_toReal.stronglyMeasurable

end MeasureTheory.IsStronglyPredictable
