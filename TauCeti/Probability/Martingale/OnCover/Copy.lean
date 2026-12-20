/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.IdentDistrib.Conditional
public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Process.Filtration.Comap
import TauCeti.Probability.IdentDistrib.Copy
import TauCeti.Probability.IdentDistrib.Product
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Martingale.OnCover.Independent

/-!
# A common conditional copy of tangent increments

Let `f` be a martingale on a cover on a probability space `(Ω, μ)`, and let `g` be a process whose
increments are tangent to those of `f`: at each step the two increments have the same conditional
law given the past. Only these conditional laws are compared, not the joint law of the two
increments, so the increments of `f` and `g` need not be conditionally exchangeable.

A common conditional copy repairs this. On the product of `Ω` with a sequence of independent
uniform variables on the unit interval, the increment from time `j` to `j + 1` of the copy is
sampled from the common conditional law using the uniform variable of index `j + 1`. The
filtration reveals the original past together with the uniform variables of index at most the
current time, so the variable of index `j + 1` is still fresh at time `j`. The copy is a
martingale on a cover for this filtration, starts at the initial value of `f`, and each of its
increments is conditionally exchangeable with the corresponding increment of `f` and with that of
`g` (`TauCeti.MartingaleOnCover.exists_common_exchangeable_copy`). Comparison results for
exchangeable pairs then apply to `f` and the copy, and to the copy and `g`.

No separability of the space of values is required: each increment is sampled in the closure of
the ranges of strongly measurable versions, which is separable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
* T. R. McConnell, *Decoupling and stochastic integration in UMD Banach spaces*,
  Probab. Math. Statist. 10 (1989), 283–295, Theorem 2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.MartingaleOnCover

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Filtration ℕ m} {f g : ℕ → Ω → E}

/-- The law of a sequence of independent uniform variables on the unit interval. -/
private abbrev noiseMeasure : Measure (ℕ → I) := Measure.infinitePi fun _ ↦ volume

/-- The filtration on `Ω × (ℕ → I)` revealing `F j` and the uniform variables of index at most
`j`. -/
private def noiseFiltration (F : Filtration ℕ m) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → I))) :=
  F.comap measurable_fst ⊔ (Filtration.piLE (X := fun _ : ℕ ↦ I)).comap measurable_snd

/-- The step at time `j` reads the past and the uniform variable of index `j + 1`. -/
private theorem measurable_noise (F : Filtration ℕ m) (j : ℕ) :
    @Measurable (Ω × (ℕ → I)) (Ω × I) (noiseFiltration F (j + 1))
      (@Prod.instMeasurableSpace Ω I (F j) _) (fun w ↦ (w.1, w.2 (j + 1))) := by
  have h₁ : @Measurable _ _ (noiseFiltration F (j + 1)) (F j) Prod.fst :=
    Measurable.of_comap_le ((MeasurableSpace.comap_mono (F.mono j.le_succ)).trans
      ((F.comap_apply measurable_fst (j + 1)).symm.le.trans
        ((le_sup_left : F.comap _ ≤ noiseFiltration F) (j + 1))))
  have heval : MeasurableSpace.comap (fun u : ℕ → I ↦ u (j + 1)) inferInstance ≤
      Filtration.piLE (X := fun _ : ℕ ↦ I) (j + 1) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact (MeasurableSpace.comap_comp (f := fun x : Finset.Iic (j + 1) → I ↦
      x ⟨j + 1, Finset.mem_Iic.2 le_rfl⟩)
        (g := Preorder.frestrictLe (π := fun _ : ℕ ↦ I) (j + 1))).symm.le.trans
          (MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le)
  have h₂ : @Measurable _ I (noiseFiltration F (j + 1)) _ (fun w : Ω × (ℕ → I) ↦ w.2 (j + 1)) :=
    Measurable.of_comap_le ((MeasurableSpace.comap_comp (f := fun u : ℕ → I ↦ u (j + 1))
      (g := Prod.snd)).symm.le.trans ((MeasurableSpace.comap_mono heval).trans
        ((Filtration.comap_apply _ measurable_snd (j + 1)).symm.le.trans
          ((le_sup_right : _ ≤ noiseFiltration F) (j + 1)))))
  exact h₁.prodMk h₂

/-- The uniform variable of index `j + 1` is independent of the sample and of the uniform
variables of index at most `j`. -/
private theorem measurePreserving_noise [IsProbabilityMeasure μ] (j : ℕ) :
    MeasurePreserving (fun w : Ω × (ℕ → I) ↦ ((w.1, w.2 (j + 1)), Preorder.frestrictLe j w.2))
      (μ.prod noiseMeasure)
      ((μ.prod volume).prod (Measure.pi fun _ : Finset.Iic j ↦ (volume : Measure I))) :=
  (measurePreserving_prodAssoc μ volume _).symm.comp ((MeasurePreserving.id μ).prod
    (TauCeti.Probability.measurePreserving_eval_frestrictLe_infinitePi (fun _ ↦ volume)
      (Nat.not_succ_le_self j)))

/-- A pair that is conditionally exchangeable given `F j` on `Ω × I` stays conditionally
exchangeable on `Ω × (ℕ → I)` given the enlarged filtration, when the noise is read from the
uniform variable of index `j + 1`. -/
private theorem condIdentDistrib_noise {α : Type*} [MeasurableSpace α] [IsProbabilityMeasure μ]
    {j : ℕ} {D : Ω → α} {c : Ω → I → α}
    (h : CondIdentDistrib ((F j).comap Prod.fst) (fun q : Ω × I ↦ (D q.1, c q.1 q.2))
      (fun q ↦ (c q.1 q.2, D q.1)) (μ.prod volume)) :
    CondIdentDistrib (noiseFiltration F j) (fun w : Ω × (ℕ → I) ↦ (D w.1, c w.1 (w.2 (j + 1))))
      (fun w ↦ (c w.1 (w.2 (j + 1)), D w.1)) (μ.prod noiseMeasure) := by
  have hm : (F j).comap (Prod.fst : Ω × I → Ω) ≤ (inferInstance : MeasurableSpace (Ω × I)) :=
    (MeasurableSpace.comap_mono (F.le j)).trans measurable_fst.comap_le
  have h2 := h.comp_fst_prod (ν := Measure.pi fun _ : Finset.Iic j ↦ (volume : Measure I)) hm
  have h3 := h2.comp_measurePreserving
    (sup_le ((MeasurableSpace.comap_mono hm).trans measurable_fst.comap_le)
      measurable_snd.comap_le) (measurePreserving_noise (μ := μ) j)
  convert h3 using 1
  · -- The pulled-back conditioning σ-algebra is the level `j` of the enlarged filtration.
    simp only [noiseFiltration, Filtration.coeFn_sup, Pi.sup_apply, Filtration.comap_apply,
      Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    rfl
  · rfl
  · rfl

/-- Adding conditional copies of the increments of `f`, sampled from the uniform variables,
to the initial value of `f` gives a martingale on a cover for the enlarged filtration. -/
private theorem martingaleOnCover_copy [IsProbabilityMeasure μ] (hf : MartingaleOnCover f F μ)
    {e : ℕ → Ω × (ℕ → I) → E} (he : ∀ j, StronglyMeasurable[noiseFiltration F (j + 1)] (e j))
    (hx : ∀ j, CondIdentDistrib (noiseFiltration F j) (fun w ↦ (f (j + 1) w.1 - f j w.1, e j w))
      (fun w ↦ (e j w, f (j + 1) w.1 - f j w.1)) (μ.prod noiseMeasure)) :
    MartingaleOnCover (fun k w ↦ f 0 w.1 + ∑ j ∈ Finset.range k, e j w) (noiseFiltration F)
      (μ.prod noiseMeasure) := by
  have hF := hf.comp_fst_sup (ν := noiseMeasure) (Filtration.piLE (X := fun _ : ℕ ↦ I))
  have hm (j : ℕ) : CondIdentDistrib (noiseFiltration F j) (fun w ↦ f (j + 1) w.1 - f j w.1)
      (e j) (μ.prod noiseMeasure) := (hx j).comp measurable_fst
  refine martingaleOnCover_sum_range (u := f 0 ∘ Prod.fst) (hF.stronglyAdapted 0)
    (hF.sigmaIntegrable le_rfl) he (fun j ↦ ?_) (fun j ↦ ?_)
  · -- The copy is integrable wherever the original increment is.
    obtain ⟨A, hA, hAU, hint⟩ := sigmaIntegrable_def.1
      ((hF.sigmaIntegrable (Nat.zero_le (j + 1))).sub (hF.sigmaIntegrable (Nat.zero_le j)))
    exact sigmaIntegrable_def.2 ⟨A, hA, hAU, fun k ↦ (condIdentDistrib_iff.1 (hm j) (A k)
      ((noiseFiltration F).mono (Nat.zero_le j) _ (hA k))).integrable_iff.1 (hint k)⟩
  · -- The copy has the same integral as the original increment on every past event.
    refine ⟨⟨0, finStronglyMeasurable_zero, .rfl⟩, fun S hS hSint _ ↦ ?_⟩
    have hab := condIdentDistrib_iff.1 (hm j) S hS
    exact ((hF.isRelativeCondExp_sub (Nat.le_succ j)).setIntegral_eq hS
      (hab.integrable_iff.2 hSint) integrableOn_zero).trans hab.integral_eq

/-- **A common conditional copy of tangent increments.** Let `f` be a martingale on a cover on a
probability space, and let `g` be a process whose increments have the same conditional laws given
the past as those of `f`. On the product of the sample space with a sequence of independent
uniform variables there is a martingale on a cover `h` for the filtration that reveals the
original past together with the uniform variables of index at most the current time. It starts at
the initial value of `f`, and its increment from time `j` to `j + 1` is conditionally exchangeable
given the time-`j` information with the corresponding increments of `f` and of `g`. -/
theorem exists_common_exchangeable_copy [IsProbabilityMeasure μ] (hf : MartingaleOnCover f F μ)
    (htan : ∀ j, CondIdentDistrib (F j) (fun ω ↦ f (j + 1) ω - f j ω)
      (fun ω ↦ g (j + 1) ω - g j ω) μ) :
    ∃ h : ℕ → Ω × (ℕ → I) → E,
      MartingaleOnCover h
        (F.comap measurable_fst ⊔ (Filtration.piLE (X := fun _ : ℕ ↦ I)).comap measurable_snd)
        (μ.prod (Measure.infinitePi fun _ ↦ volume)) ∧
      h 0 = f 0 ∘ Prod.fst ∧
      (∀ j, CondIdentDistrib
        ((F.comap measurable_fst ⊔ (Filtration.piLE (X := fun _ : ℕ ↦ I)).comap measurable_snd) j)
        (fun w ↦ (f (j + 1) w.1 - f j w.1, h (j + 1) w - h j w))
        (fun w ↦ (h (j + 1) w - h j w, f (j + 1) w.1 - f j w.1))
        (μ.prod (Measure.infinitePi fun _ ↦ volume))) ∧
      ∀ j, CondIdentDistrib
        ((F.comap measurable_fst ⊔ (Filtration.piLE (X := fun _ : ℕ ↦ I)).comap measurable_snd) j)
        (fun w ↦ (h (j + 1) w - h j w, g (j + 1) w.1 - g j w.1))
        (fun w ↦ (g (j + 1) w.1 - g j w.1, h (j + 1) w - h j w))
        (μ.prod (Measure.infinitePi fun _ ↦ volume)) := by
  have hsm (j : ℕ) : AEStronglyMeasurable (fun ω ↦ f (j + 1) ω - f j ω) μ :=
    (((hf.stronglyAdapted (j + 1)).mono (F.le _)).sub
      ((hf.stronglyAdapted j).mono (F.le _))).aestronglyMeasurable
  -- Sample a common conditional copy of the `j`-th increments of `f` and `g`.
  choose c hcm hcf hcg using fun j ↦
    (htan j).exists_common_exchangeable_copy_of_aestronglyMeasurable (F.le j) (hsm j)
  have hxf (j : ℕ) := condIdentDistrib_noise (F := F) (j := j)
    (D := fun ω ↦ f (j + 1) ω - f j ω) (hcf j)
  have hinc (j : ℕ) (w : Ω × (ℕ → I)) :
      (f 0 w.1 + ∑ i ∈ Finset.range (j + 1), c i w.1 (w.2 (i + 1))) -
        (f 0 w.1 + ∑ i ∈ Finset.range j, c i w.1 (w.2 (i + 1))) = c j w.1 (w.2 (j + 1)) := by
    rw [Finset.sum_range_succ]
    abel
  refine ⟨_, martingaleOnCover_copy hf (e := fun j w ↦ c j w.1 (w.2 (j + 1)))
    (fun j ↦ (hcm j).comp_measurable (measurable_noise F j)) hxf, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · funext w
    simp
  · change CondIdentDistrib (noiseFiltration F j) _ _ (μ.prod noiseMeasure)
    simpa only [hinc] using hxf j
  · change CondIdentDistrib (noiseFiltration F j) _ _ (μ.prod noiseMeasure)
    simpa only [hinc] using (condIdentDistrib_noise (F := F) (j := j)
      (D := fun ω ↦ g (j + 1) ω - g j ω) (hcg j)).symm

end TauCeti.MartingaleOnCover
