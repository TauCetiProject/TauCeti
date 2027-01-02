/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import TauCeti.Probability.PointProcess.Poisson.Marking
public import TauCeti.Probability.PointProcess.Poisson.PointProcess
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Bernoulli.Measurability
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Map
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Independent thinning of Poisson random measures and temporal processes

Selecting occurrences from a marked Poisson random measure on `X × E` according to disjoint
measurable subsets produces mutually independent random measures on `X`; for composition-product
intensities `Λ ⊗ₘ κ`, each projected slice is a Poisson random measure whose intensity weights `Λ`
by the corresponding section masses. For a marking in law (`TauCeti.Probability.IsMarking`) by marks
`true` and `false` this is the thinning theorem `IsPoissonRandomMeasure.thinning`. Combining this
splitting mechanism with the Poisson Marking Theorem
(`IsPoissonRandomMeasure.exists_isMarkovKernel_marking`) yields independent thinning of an
uncoloured Poisson random measure `N` on a standard Borel space via realization-level Markov
kernels:

* For a Markov kernel `κ : Kernel X ι` into a countable discrete colour space `ι`, marking
  occurrences of `N` with `κ` and projecting each singleton colour slice produces a
  realization-level Markov kernel `η : Kernel (Measure X) (ι → Measure X)` whose output coordinates
  under `P ⊗ₘ η.comap N hN.measurable` are mutually independent Poisson random measures with
  intensities `Λ.withDensity (fun x ↦ κ x {i})` that superpose to `N` almost surely
  (`IsPoissonRandomMeasure.exists_categorical_thinning`).
* Specializing to `ι = Bool` and `Ber(true, false, p x)` yields location-dependent `p`-thinning
  (`IsPoissonRandomMeasure.exists_bernoulli_thinning_of_measurable`) and constant-probability
  Bernoulli thinning (`IsPoissonRandomMeasure.exists_bernoulli_thinning`), including `p = 0, 1` and
  zero ground intensity `Λ = 0`.
* Specializing to homogeneous temporal intensity `r • nnvolume` on `ℝ≥0` (including zero rate
  `r = 0` and boundary probabilities `p = 0, 1`) yields a realization-level Markov kernel
  `η : Kernel (Measure ℝ≥0) (Measure ℝ≥0 × Measure ℝ≥0)` producing independent Poisson random
  measures of rates `p * r` and `(1 - p) * r` that sum to `N` almost surely
  (`IsPoissonRandomMeasure.exists_bernoulli_thinning_smul_nnvolume`).

Thinning with the density of a smaller intensity compares Poisson point processes: an event of
point measures that persists when points are added is at least as likely for the larger intensity
(`IsPoissonPointProcess.measure_mem_le_of_le`). For upper sets in the space of all measures this is
`TauCeti.stochasticLE_poissonLaw_of_le`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Chapter 5 (Corollaries 5.8–5.9, independent thinning) and Chapter 7 (Poisson processes on
  the half-line).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

section MarkedProjection

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  {P : Measure Ω} {Λ : Measure X} {κ : Kernel X E} {M : Ω → Measure (X × E)}

/-- Restricting a Poisson random measure with composition-product intensity `Λ ⊗ₘ κ` to a
measurable set `A` and projecting onto `X` gives a Poisson random measure whose intensity weights
`Λ` by the section masses `x ↦ κ x (Prod.mk x ⁻¹' A)`. -/
theorem IsPoissonRandomMeasure.map_fst_restrict_compProd [SFinite Λ] [IsSFiniteKernel κ]
    (hM : IsPoissonRandomMeasure P M (Λ ⊗ₘ κ)) {A : Set (X × E)} (hA : MeasurableSet A) :
    IsPoissonRandomMeasure P (fun ω ↦ ((M ω).restrict A).map Prod.fst)
      (Λ.withDensity fun x ↦ κ x (Prod.mk x ⁻¹' A)) := by
  simpa only [Measure.map_fst_restrict_compProd_eq_withDensity Λ κ hA] using
    (hM.restrict hA).map measurable_fst

/-- Projecting occurrences whose marks fall in a measurable mark set `B` produces a Poisson random
measure on `X` with intensity `Λ.withDensity (fun x ↦ κ x B)`. -/
theorem IsPoissonRandomMeasure.map_fst_restrict_univ_prod_compProd [SFinite Λ] [IsSFiniteKernel κ]
    (hM : IsPoissonRandomMeasure P M (Λ ⊗ₘ κ)) {B : Set E} (hB : MeasurableSet B) :
    IsPoissonRandomMeasure P (fun ω ↦ ((M ω).restrict (univ ×ˢ B)).map Prod.fst)
      (Λ.withDensity fun x ↦ κ x B) := by
  simpa using hM.map_fst_restrict_compProd (MeasurableSet.univ.prod hB)

/-- **The thinning theorem for markings in law** (Last–Penrose, Corollary 5.9). If `M` is a marking
of a Poisson random measure `N` with s-finite intensity `Λ` by marks `true` and `false` with laws
`κ x`, then the retained points (mark `true`) and the deleted points (mark `false`) are independent
Poisson random measures, with intensities `κ x {true} Λ(dx)` and `κ x {false} Λ(dx)`. -/
theorem IsPoissonRandomMeasure.thinning {N : Ω → Measure X} {M : Ω → Measure (X × Bool)}
    {κ : Kernel X Bool} [SFinite Λ] [IsMarkovKernel κ] (hN : IsPoissonRandomMeasure P N Λ)
    (hM : IsMarking P N M κ) :
    IsPoissonRandomMeasure P (fun ω ↦ ((M ω).restrict (univ ×ˢ {true})).map Prod.fst)
        (Λ.withDensity fun x ↦ κ x {true}) ∧
      IsPoissonRandomMeasure P (fun ω ↦ ((M ω).restrict (univ ×ˢ {false})).map Prod.fst)
        (Λ.withDensity fun x ↦ κ x {false}) ∧
      IndepFun (fun ω ↦ ((M ω).restrict (univ ×ˢ {true})).map Prod.fst)
        (fun ω ↦ ((M ω).restrict (univ ×ˢ {false})).map Prod.fst) P := by
  have h := hN.isPoissonRandomMeasure_of_isMarking hM
  exact ⟨h.map_fst_restrict_univ_prod_compProd .of_discrete,
    h.map_fst_restrict_univ_prod_compProd .of_discrete,
    h.indepFun_map_fst_restrict_univ_prod .of_discrete .of_discrete (by simp)⟩

end MarkedProjection

section CategoricalAndBernoulliThinning

private def sliceFamily {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι] :
    Measure (X × ι) → ι → Measure X :=
  fun μ i ↦ ((μ.restrict (univ ×ˢ {i})).map Prod.fst)

private theorem measurable_sliceFamily {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] : Measurable (sliceFamily (X := X) (ι := ι)) :=
  measurable_pi_iff.2 fun i ↦
    (Measure.measurable_map _ measurable_fst).comp
      (Measure.measurable_restrict (MeasurableSet.univ.prod (measurableSet_singleton i)))

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]

/-- **Countable categorical thinning of an uncoloured Poisson random measure** (Last–Penrose,
Corollary 5.9). Independently classifying occurrences of `N` with a Markov kernel
`κ : Kernel X ι` into a countable discrete colour space `ι` yields a realization-level Markov kernel
`η : Kernel (Measure X) (ι → Measure X)` whose colour components under
`P ⊗ₘ η.comap N hN.measurable` are mutually independent Poisson random measures with intensities
`Λ.withDensity (fun x ↦ κ x {i})` that superpose to `N` almost surely. -/
theorem IsPoissonRandomMeasure.exists_categorical_thinning {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X ι) [IsMarkovKernel κ] :
    ∃ η : Kernel (Measure X) (ι → Measure X),
      IsMarkovKernel η ∧
      (∀ i, IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2 i)
        (Λ.withDensity fun x ↦ κ x {i})) ∧
      ProbabilityTheory.iIndepFun (fun i z ↦ z.2 i) (P ⊗ₘ η.comap N hN.measurable) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), Measure.sum z.2 = N z.1 := by
  let := hN.isProbabilityMeasure
  obtain ⟨η₀, _, hM₀, hproj⟩ := hN.exists_isMarkovKernel_marking κ
  have hη : IsMarkovKernel (η₀.map (sliceFamily (X := X) (ι := ι))) :=
    Kernel.IsMarkovKernel.map η₀ measurable_sliceFamily
  have hΦ : Measurable (Prod.map (id : Ω → Ω) (sliceFamily (X := X) (ι := ι))) :=
    measurable_id.prodMap measurable_sliceFamily
  have hmap :=
    Measure.compProd_comap_map P η₀ hN.measurable (measurable_sliceFamily (X := X) (ι := ι))
  have hslice (i : ι) := hM₀.map_fst_restrict_univ_prod_compProd (measurableSet_singleton i)
  have hind₀ := hM₀.iIndepFun_map_fst_restrict_univ_prod
    (fun i : ι ↦ measurableSet_singleton i) (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
  have hcoord (i : ι) : Measurable (fun z : Ω × (ι → Measure X) ↦ z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hd : IdentDistrib
      (fun (w : Ω × Measure (X × ι)) (i : ι) ↦ (w.2.restrict (univ ×ˢ {i})).map Prod.fst)
      (fun z i ↦ z.2 i) (P ⊗ₘ η₀.comap N hN.measurable)
      (P ⊗ₘ (η₀.map sliceFamily).comap N hN.measurable) := by
    refine ⟨(Measurable.of_eval fun i ↦ (hslice i).measurable).aemeasurable,
      (Measurable.of_eval hcoord).aemeasurable, ?_⟩
    rw [hmap, Measure.map_map (Measurable.of_eval hcoord) hΦ]
    -- The coordinates of `sliceFamily` are by definition the projected slices.
    rfl
  -- Push the marked Poisson law, slice independence, and ground recovery forward via `hmap`.
  refine ⟨η₀.map sliceFamily, hη,
    fun i ↦ (hslice i).of_identDistrib (hcoord i) (hd.comp (measurable_pi_apply i)),
    hind₀.of_identDistrib hd, ?_⟩
  · refine (hN.compProd_fst _).ae_eq_of_forall_ae_eq fun A hA ↦ ?_
    have hEA : MeasurableSet {z : Ω × (ι → Measure X) | Measure.sum z.2 A = N z.1 A} :=
      measurableSet_eq_fun
        ((Measure.measurable_coe hA).comp (Measure.measurable_sum.comp measurable_snd))
        ((Measure.measurable_coe hA).comp (hN.measurable.comp measurable_fst))
    rw [hmap]
    refine (ae_map_iff hΦ.aemeasurable hEA).2 ?_
    filter_upwards [hproj] with w hw
    dsimp only [Prod.map_fst, Prod.map_snd, id_eq]
    unfold sliceFamily
    rw [Measure.sum_map_fst_restrict_univ_prod_singleton, hw]

/-- Homogeneous categorical thinning specialization of
`IsPoissonRandomMeasure.exists_categorical_thinning` for a fixed colour distribution `Q`: each
colour `i` receives intensity `(Q {i}) • Λ`. -/
theorem IsPoissonRandomMeasure.exists_categorical_thinning_const {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hN : IsPoissonRandomMeasure P N Λ) (Q : Measure ι) [IsProbabilityMeasure Q] :
    ∃ η : Kernel (Measure X) (ι → Measure X),
      IsMarkovKernel η ∧
      (∀ i, IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2 i) (Q {i} • Λ)) ∧
      ProbabilityTheory.iIndepFun (fun i z ↦ z.2 i) (P ⊗ₘ η.comap N hN.measurable) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), Measure.sum z.2 = N z.1 := by
  obtain ⟨η, hη, hP, hind, hsum⟩ := hN.exists_categorical_thinning (Kernel.const X Q)
  simp only [Kernel.const_apply, withDensity_const] at hP
  exact ⟨η, hη, hP, hind, hsum⟩

/-- Binary specialization of `IsPoissonRandomMeasure.exists_categorical_thinning` transporting the
`Bool`-indexed output along `MeasurableEquiv.boolArrowEquivProd` into `(true, false)` order. -/
private theorem exists_bool_thinning
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X Bool) [IsMarkovKernel κ] :
    ∃ η : Kernel (Measure X) (Measure X × Measure X),
      IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.1)
        (Λ.withDensity fun x ↦ κ x {true}) ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.2)
        (Λ.withDensity fun x ↦ κ x {false}) ∧
      IndepFun (fun z ↦ z.2.1) (fun z ↦ z.2.2) (P ⊗ₘ η.comap N hN.measurable) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.1 + z.2.2 = N z.1 := by
  let := hN.isProbabilityMeasure
  obtain ⟨η₀, _, hP, hind, hsum⟩ := hN.exists_categorical_thinning κ
  let e := (MeasurableEquiv.boolArrowEquivProd (Measure X)).trans .prodComm
  let E := MeasurableEquiv.prodCongr (.refl Ω) e
  have hE_fst (w : Ω × (Bool → Measure X)) : (E w).1 = w.1 := by simp [E]
  have hE_snd_fst (w : Ω × (Bool → Measure X)) : (E w).2.1 = w.2 true := by simp [E, e]
  have hE_snd_snd (w : Ω × (Bool → Measure X)) : (E w).2.2 = w.2 false := by simp [E, e]
  -- Push the `Bool`-indexed thinning kernel forward to `Measure X × Measure X` via `e`.
  have hη : IsMarkovKernel (η₀.map e) := Kernel.IsMarkovKernel.map η₀ e.measurable
  have hmap : P ⊗ₘ (η₀.map e).comap N hN.measurable =
      (P ⊗ₘ η₀.comap N hN.measurable).map E := by
    simp only [E, MeasurableEquiv.coe_prodCongr, MeasurableEquiv.coe_refl,
      Measure.compProd_comap_map P η₀ hN.measurable e.measurable]
  refine ⟨η₀.map e, hη, ?_, ?_, ?_, ?_⟩
  -- Transfer the `true` and `false` Poisson laws, independence, and almost-sure sum along `E`.
  · refine (hP true).of_identDistrib measurable_snd.fst
      ⟨(hP true).measurable.aemeasurable, measurable_snd.fst.aemeasurable, ?_⟩
    rw [hmap, Measure.map_map measurable_snd.fst E.measurable]
    exact congrArg ((P ⊗ₘ η₀.comap N hN.measurable).map) (funext fun w ↦ (hE_snd_fst w).symm)
  · refine (hP false).of_identDistrib measurable_snd.snd
      ⟨(hP false).measurable.aemeasurable, measurable_snd.snd.aemeasurable, ?_⟩
    rw [hmap, Measure.map_map measurable_snd.snd E.measurable]
    exact congrArg ((P ⊗ₘ η₀.comap N hN.measurable).map) (funext fun w ↦ (hE_snd_snd w).symm)
  · rw [hmap, indepFun_map_iff_comp E.measurable.aemeasurable
      measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable]
    have hc₁ : ((fun z : Ω × (Measure X × Measure X) ↦ z.2.1) ∘ E) = fun w ↦ w.2 true :=
      funext hE_snd_fst
    have hc₂ : ((fun z : Ω × (Measure X × Measure X) ↦ z.2.2) ∘ E) = fun w ↦ w.2 false :=
      funext hE_snd_snd
    rw [hc₁, hc₂]
    exact hind.indepFun (i := true) (j := false) (by decide)
  · rw [hmap, E.measurableEmbedding.ae_map_iff]
    filter_upwards [hsum] with w hw
    rw [hE_snd_fst, hE_snd_snd, hE_fst, ← Measure.sum_bool]
    exact hw

/-- **Independent `p`-thinning of an uncoloured Poisson random measure** (Last–Penrose,
Corollary 5.8). For a measurable retention probability `p : X → unitInterval`, independently
marking occurrences of `N` with `Ber(true, false, p x)` and splitting by the mark produces a
realization-level Markov kernel `η : Kernel (Measure X) (Measure X × Measure X)` whose two output
coordinates under `P ⊗ₘ η.comap N hN.measurable` are independent Poisson random measures with
intensities weighted by `p` and `1 - p` that sum to `N` almost surely. -/
theorem IsPoissonRandomMeasure.exists_bernoulli_thinning_of_measurable
    (hN : IsPoissonRandomMeasure P N Λ) {p : X → unitInterval} (hp : Measurable p) :
    ∃ η : Kernel (Measure X) (Measure X × Measure X),
      IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.1)
        (Λ.withDensity fun x ↦ (unitInterval.toNNReal (p x) : ℝ≥0∞)) ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.2)
        (Λ.withDensity fun x ↦ ((1 - unitInterval.toNNReal (p x) : ℝ≥0) : ℝ≥0∞)) ∧
      IndepFun (fun z ↦ z.2.1) (fun z ↦ z.2.2) (P ⊗ₘ η.comap N hN.measurable) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.1 + z.2.2 = N z.1 := by
  let κ : Kernel X Bool := ⟨fun x ↦ bernoulliMeasure true false (p x), by fun_prop⟩
  have : IsMarkovKernel κ := ⟨fun x ↦ by dsimp [κ]; infer_instance⟩
  obtain ⟨η, hη, h₁, h₂, hind, hadd⟩ := exists_bool_thinning hN κ
  have htrue : (fun x ↦ κ x {true}) = fun x ↦ (unitInterval.toNNReal (p x) : ℝ≥0∞) :=
    funext fun x ↦ bernoulliMeasure_apply_of_mem_of_notMem (p x)
      (measurableSet_singleton true) rfl (by simp)
  have hfalse : (fun x ↦ κ x {false}) =
      fun x ↦ ((1 - unitInterval.toNNReal (p x) : ℝ≥0) : ℝ≥0∞) :=
    funext fun x ↦ by
      simp only [κ, Kernel.coe_mk]
      rw [bernoulliMeasure_apply_of_notMem_of_mem (p x) (measurableSet_singleton false)
          (by simp) rfl,
        ← unitInterval.toNNReal_add_toNNReal_symm (p x), add_tsub_cancel_left]
  exact ⟨η, hη, htrue ▸ h₁, hfalse ▸ h₂, hind, hadd⟩

/-- **Constant-probability Bernoulli thinning of an uncoloured Poisson random measure**, including
the boundary probabilities `p = 0` and `p = 1` and zero ground intensity `Λ = 0`. -/
theorem IsPoissonRandomMeasure.exists_bernoulli_thinning
    (hN : IsPoissonRandomMeasure P N Λ) (p : unitInterval) :
    ∃ η : Kernel (Measure X) (Measure X × Measure X),
      IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.1)
        ((unitInterval.toNNReal p : ℝ≥0∞) • Λ) ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.2)
        (((1 - unitInterval.toNNReal p : ℝ≥0) : ℝ≥0∞) • Λ) ∧
      IndepFun (fun z ↦ z.2.1) (fun z ↦ z.2.2) (P ⊗ₘ η.comap N hN.measurable) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.1 + z.2.2 = N z.1 := by
  obtain ⟨η, hη, h₁, h₂, hind, hadd⟩ :=
    hN.exists_bernoulli_thinning_of_measurable (measurable_const : Measurable fun _ : X ↦ p)
  simp only [withDensity_const] at h₁ h₂
  exact ⟨η, hη, h₁, h₂, hind, hadd⟩

/-- **Comparison of Poisson point processes.** If `N` and `N'` are Poisson point processes with
intensities `Λ' ≤ Λ`, then a measurable event `A` of point measures that persists when points are
added is at most as likely for `N'` as for `N`. -/
theorem IsPoissonPointProcess.measure_mem_le_of_le [TopologicalSpace X] {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} {N : Ω → PointMeasure X} {N' : Ω' → PointMeasure X}
    {Λ' : Measure X} (h : IsPoissonPointProcess P N Λ) (h' : IsPoissonPointProcess P' N' Λ')
    (hΛ : Λ' ≤ Λ) {A : Set (PointMeasure X)} (hA : MeasurableSet A)
    (hup : ∀ ⦃γ η : PointMeasure X⦄, (γ : Measure X) ≤ η → γ ∈ A → η ∈ A) :
    P' {ω | N' ω ∈ A} ≤ P {ω | N ω ∈ A} := by
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  have : SigmaFinite Λ' := Measure.sigmaFinite_of_le Λ hΛ
  -- Thin `N` with the density of `Λ'` with respect to `Λ`, which is at most one.
  obtain ⟨f, hf, hf0, hf1, hfΛ⟩ :=
    Measure.exists_eq_withDensity_of_le_smul (μ := Λ') (ν := Λ) zero_le_one (by simpa using hΛ)
  obtain ⟨η, hη, h₁, -, -, hadd⟩ := IsPoissonRandomMeasure.exists_bernoulli_thinning_of_measurable h
    (p := fun x ↦ ⟨f x, hf0 x, hf1 x⟩) hf.subtype_mk
  simp only [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, ← hfΛ] at h₁
  -- The σ-algebra of the point measures is induced from that of the measures.
  obtain ⟨T, hT, rfl⟩ :=
    (MeasurableSpace.measurableSet_comap (f := PointMeasure.toMeasure (S := X))).1 hA
  have hfst := Measure.fst_apply (ρ := P ⊗ₘ η.comap _ (IsPoissonRandomMeasure.measurable h))
    (IsPoissonPointProcess.measurable h hA)
  rw [Measure.fst_compProd] at hfst
  refine ((IsPoissonRandomMeasure.identDistrib h' h₁).measure_mem_eq hT).trans_le
    (le_trans (measure_mono_ae ?_) hfst.ge)
  filter_upwards [hadd, IsPoissonRandomMeasure.ae_isIntegerValued h₁] with z hz hint hzT
  -- The retained part `z.2.1` is a point measure below `N z.1`.
  have hle : z.2.1 ≤ N z.1 := hz ▸ Measure.le_add_right le_rfl
  have := isFiniteMeasureOnCompacts_of_le _ hle
  exact hup (γ := PointMeasure.mk z.2.1 hint) (by rwa [PointMeasure.toMeasure_mk])
    (by rwa [mem_preimage, PointMeasure.toMeasure_mk])

end CategoricalAndBernoulliThinning

section Temporal

/-- **Bernoulli thinning of a homogeneous temporal Poisson process on `ℝ≥0`**, including boundary
probabilities `p = 0, 1` and zero rate `r = 0`. Thinning a Poisson random measure of rate `r` with
success probability `p` produces a realization-level Markov kernel
`η : Kernel (Measure ℝ≥0) (Measure ℝ≥0 × Measure ℝ≥0)` whose two outputs under
`P ⊗ₘ η.comap N hN.measurable` are independent homogeneous Poisson random measures of rates
`p * r` and `(1 - p) * r` that sum to `N` almost surely; combined with
`ProbabilityTheory.IndepFun.natFloor_toNNReal` and
`IsPoissonRandomMeasure.ae_forall_nat_count_add_eq`, their cumulative-count paths are independent
and add to the original count path simultaneously for all `t : ℝ≥0`. -/
theorem IsPoissonRandomMeasure.exists_bernoulli_thinning_smul_nnvolume {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hN : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (p : unitInterval) :
    ∃ η : Kernel (Measure ℝ≥0) (Measure ℝ≥0 × Measure ℝ≥0),
      IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.1)
        (((unitInterval.toNNReal p * r : ℝ≥0) : ℝ≥0∞) • nnvolume) ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ z.2.2)
        ((((1 - unitInterval.toNNReal p) * r : ℝ≥0) : ℝ≥0∞) • nnvolume) ∧
      IndepFun (fun z ↦ z.2.1) (fun z ↦ z.2.2) (P ⊗ₘ η.comap N hN.measurable) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.1 + z.2.2 = N z.1 := by
  obtain ⟨η, hη, h₁, h₂, hind, hadd⟩ := hN.exists_bernoulli_thinning p
  rw [smul_smul, ← ENNReal.coe_mul] at h₁ h₂
  exact ⟨η, hη, h₁, h₂, hind, hadd⟩

end Temporal

end TauCeti.Probability
