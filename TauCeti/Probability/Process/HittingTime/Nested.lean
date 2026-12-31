/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.ConvolutionPower
public import TauCeti.Probability.Process.HittingTime.Disjoint
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Block.Sum
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.ProductMeasure

/-!
# Watching a random path on two nested sets

Let `B ⊆ A` be sets of states. A random path can be watched at its successive disjoint hits of `A`
(`TauCeti.Probability.disjointHits`), which gives a skeleton and durations, and that skeleton can in
turn be watched at its successive disjoint hits of `B`. As long as the disjoint hits of `B` by the
path exist, the result is the path watched on `B` directly: by
`TauCeti.Probability.skeleton_skeleton` the skeletons agree at every existing hit, and by
`TauCeti.Probability.durations_eq_sum_Ico` each duration on `B` that ends at an existing hit is the
sum of a random number of durations on `A`.

This file computes the laws. Suppose that the durations on `A` are independent with a common law
`μ`, and independent of the skeleton on `A`. Suppose also that, for the skeleton on `A`, the
durations on `B` are independent with laws `ρ j`, and independent of the skeleton on `B`, and that
every `ρ j` gives mass zero to `0`, so that almost surely no hit is missing. Then the durations of
the path on `B` are independent, and independent of its skeleton on `B`; the duration `j` has the
law of a sum of `N` independent variables with law `μ`, for `N` independent of them with law `ρ j`.

For random walks on a sequence of graphs, each approximating a self-similar set more finely than the
one before, this is the induction step that passes from two successive graphs to two arbitrary ones.
When `μ` is an offspring law and `ρ j` the law of a generation of its Galton–Watson process, the new
durations have the law of the next generation
(`MeasureTheory.Measure.gwKernel_pow_apply_bind_convolutionPower`).

## Main results

* `ProbabilityTheory.HasLaw.ae_forall_disjointHits_ne_top`: if the durations are independent of the
  skeleton and of each other, and almost surely not `0`, then almost surely every disjoint hit
  exists.
* `ProbabilityTheory.HasLaw.prodMk_skeleton_durations_of_subset`: the joint law of the skeleton and
  the durations on `B`.

## References

* M. T. Barlow, *Diffusions on fractals*, in *Lectures on probability theory and statistics*
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, §2, (2.9) and
  Proposition 2.17, where the nesting is stated without proof for the walks on the graphs
  approximating the Sierpiński gasket.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace ProbabilityTheory

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
  {A B : Set S} {X : Ω → ℕ → S} {Q η : Measure (ℕ → S)} {μ : Measure ℕ} {ρ : ℕ → Measure ℕ}

/-- If the skeleton and the durations on `B` of a path with law `Q` have the law `η ⊗ ⨂ j, ρ j`, and
no `ρ j` has an atom at `0`, then almost surely every disjoint hit of `B` exists. -/
theorem HasLaw.ae_forall_disjointHits_ne_top
    (hQ : HasLaw (fun y ↦ (skeleton B y, durations B y)) (η.prod (Measure.infinitePi ρ)) Q)
    (hρ : ∀ j, ρ j {0} = 0) : ∀ᵐ y ∂Q, ∀ k, disjointHits B y k ≠ ⊤ := by
  have hpos : ∀ᵐ d ∂Measure.infinitePi ρ, ∀ j, d j ≠ 0 := by
    by_cases h : ∀ j, IsProbabilityMeasure (ρ j)
    · exact ae_all_iff.2 fun j ↦ (measurePreserving_eval_infinitePi ρ j).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 (hρ j))
    · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure h]
  have hpair : ∀ᵐ y ∂Q, ∀ j, durations B y j ≠ 0 :=
    hQ.ae (p := fun z ↦ ∀ j, z.2 j ≠ 0) (Measure.quasiMeasurePreserving_snd.ae hpos)
  filter_upwards [hpair] with y hy k
  exact ne_top_of_le_ne_top (durations_pos_iff.1 (Nat.pos_of_ne_zero (hy k)))
    (monotone_disjointHits B y k.le_succ)

/-- If the durations on a measurable set `B` are almost everywhere measurable, then so are the hits,
a missing one read as `0`: they are found from the first entrance time by adding the durations. The
diagonal of `S` need not be measurable, unlike for `measurable_disjointHits`. -/
private theorem aemeasurable_untopD_disjointHits (hB : MeasurableSet B)
    (hD : AEMeasurable (fun y ↦ durations B y) Q) (j : ℕ) :
    AEMeasurable (fun y ↦ (disjointHits B y j).untopD 0) Q := by
  induction j with
  | zero =>
    simp only [disjointHits_zero]
    exact ((measurable_of_countable fun t : WithTop ℕ ↦ t.untopD 0).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter hB).measurable').aemeasurable
  | succ j ih =>
    -- The hit `j + 1` is missing exactly when the duration `j` is `0`.
    have hf := measurable_of_countable fun p : ℕ × ℕ ↦ if p.2 = 0 then 0 else p.1 + p.2
    refine (hf.comp_aemeasurable
      (ih.prodMk ((measurable_pi_apply j).comp_aemeasurable hD))).congr (.of_forall fun y ↦ ?_)
    have hdef := durations_def B y j
    by_cases h : disjointHits B y (j + 1) = ⊤
    · simp [durations_of_eq_top h, h]
    · have hpos := durations_pos_iff.2 h
      simp only [Function.comp_apply, hpos.ne', ite_false]
      omega

/-- **Watching a random path on two nested sets.** Let `B ⊆ A`, and suppose that the skeleton and
the durations of the random path `X` on `A` have the law `Q ⊗ μ^ℕ`: the durations are independent of
the skeleton and of each other, with common law `μ`. Suppose that the skeleton and the durations on
`B` of a path with law `Q` have the law `η ⊗ ⨂ j, ρ j`, where no `ρ j` has an atom at `0`, that is,
almost surely no hit is missing. Then the skeleton and the durations of `X` on `B` have the law
`η ⊗ ⨂ j, ρ j ∗ μ`, where `ρ j ∗ μ` stands for the law `(ρ j).bind μ.convolutionPower` of the sum of
a random number, with law `ρ j`, of independent variables with law `μ`. -/
theorem HasLaw.prodMk_skeleton_durations_of_subset [IsProbabilityMeasure P] (hBA : B ⊆ A)
    (hB : MeasurableSet B)
    (hX : HasLaw (fun ω ↦ (skeleton A (X ω), durations A (X ω)))
      (Q.prod (Measure.infinitePi fun _ ↦ μ)) P)
    (hQ : HasLaw (fun y ↦ (skeleton B y, durations B y)) (η.prod (Measure.infinitePi ρ)) Q)
    (hρ : ∀ j, ρ j {0} = 0) :
    HasLaw (fun ω ↦ (skeleton B (X ω), durations B (X ω)))
      (η.prod (Measure.infinitePi fun j ↦ (ρ j).bind μ.convolutionPower)) P := by
  -- An infinite product with a factor that is not a probability measure is `0`, so `μ` is a
  -- probability measure.
  have : IsProbabilityMeasure μ := by
    by_contra hμ
    have h := hX.isProbabilityMeasure_iff.1 ‹_›
    rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦ hμ (h 0),
      Measure.prod_zero] at h
    exact h.ne_zero _ rfl
  -- The skeleton on `A` has law `Q`, the durations on `A` have law `μ^ℕ`, and they are independent.
  have hs : HasLaw (fun ω ↦ skeleton A (X ω)) Q P := measurePreserving_fst.fun_comp_hasLaw hX
  have : IsProbabilityMeasure Q := hs.isProbabilityMeasure_iff.1 ‹_›
  have hD : HasLaw (fun ω ↦ durations A (X ω)) (Measure.infinitePi fun _ ↦ μ) P :=
    measurePreserving_snd.fun_comp_hasLaw hX
  have hDi (i : ℕ) : HasLaw (fun ω ↦ durations A (X ω) i) μ P :=
    (measurePreserving_eval_infinitePi (fun _ ↦ μ) i).fun_comp_hasLaw hD
  have hindep : IndepFun (fun ω ↦ skeleton A (X ω)) (fun ω ↦ durations A (X ω)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hs hD).2 hX
  have hfin : ∀ᵐ ω ∂P, ∀ k, disjointHits B (skeleton A (X ω)) k ≠ ⊤ :=
    hs.ae (hQ.ae_forall_disjointHits_ne_top hρ)
  -- The blocks are cut out by the disjoint hits of `B` by the skeleton on `A`.
  have hS : AEMeasurable (fun y j ↦ (disjointHits B y j).untopD 0) Q :=
    aemeasurable_pi_iff.2 (aemeasurable_untopD_disjointHits hB hQ.aemeasurable.snd)
  have hg : AEMeasurable (fun y ↦ (skeleton B y, fun j ↦ (disjointHits B y j).untopD 0))
      (P.map fun ω ↦ skeleton A (X ω)) := hs.map_eq ▸ hQ.aemeasurable.fst.prodMk hS
  refine (iIndepFun.hasLaw_prodMk_sum_Ico (X := fun i ω ↦ durations A (X ω) i)
    (U := fun ω ↦ skeleton B (skeleton A (X ω)))
    (S := fun ω j ↦ (disjointHits B (skeleton A (X ω)) j).untopD 0) ?_ hDi
    (hg.snd.comp_aemeasurable hs.aemeasurable) ?_ ?_
    (hindep.comp₀ hs.aemeasurable hD.aemeasurable hg aemeasurable_id)).congr ?_
  · exact (iIndepFun_iff_hasLaw_Pi_infinitePi hDi hD.aemeasurable).2 hD
  · filter_upwards [hfin] with ω hω j k hjk
    exact (WithTop.le_untopD_iff fun h ↦ (hω k h).elim).2
      ((WithTop.coe_untopD_le _ _).trans (monotone_disjointHits B _ hjk))
  · simpa only [← durations_def] using hQ.fun_comp hs
  · filter_upwards [hfin] with ω hω
    have hωB (k : ℕ) := disjointHits_ne_top_of_skeleton_succ (hω (k + 1))
    exact Prod.ext (funext fun k ↦ (skeleton_skeleton hBA (hωB k)).symm)
      (funext fun k ↦ durations_eq_sum_Ico hBA (hωB (k + 1)))

end ProbabilityTheory
