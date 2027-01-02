/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Probability.ConditionalProbability

/-!
# Couplings of two measures

A *coupling*, or *transport plan*, of a measure `μ` on `X` and a measure `ν` on `Y` is a measure
`π` on `X × Y` whose two marginals are `μ` and `ν`. It is the primitive object of optimal
transport: the primal transport problem minimises a cost over the couplings of two fixed
measures, so every statement about that problem is a statement about the set defined here.

Apart from one closing lemma on metric spaces, nothing in this file needs a topology, a
metric, a density, or a normalisation, and the two factors may be different measurable spaces.
The relation is therefore stated for arbitrary measures, and the probability case is packaged
separately as a subtype of `MeasureTheory.ProbabilityMeasure (X × Y)`.

## Main definitions

* `TauCeti.IsCoupling π μ ν` — the plan-first coupling relation: `π.fst = μ` and
  `π.snd = ν`;
* `TauCeti.Coupling μ ν` — couplings of two probability measures, bundled as a subtype of
  `MeasureTheory.ProbabilityMeasure (X × Y)`;
* `TauCeti.Coupling.prod` — the independent coupling, and with it
  `TauCeti.Coupling.instNonempty`;
* `MeasureTheory.Measure.diagonalCoupling μ` — the pushforward of `μ` along the diagonal
  `x ↦ (x, x)`.

## Main statements

* `TauCeti.IsCoupling.measure_prod_univ` and `TauCeti.IsCoupling.measure_univ_prod` — the
  marginal formulas on measurable cylinders, with the converse
  `TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod`;
* `TauCeti.IsCoupling.measurePreserving_fst`, `TauCeti.IsCoupling.measurePreserving_snd`,
  `TauCeti.IsCoupling.integral_comp_fst`, and `TauCeti.IsCoupling.integral_comp_snd` — projection
  and integral-transfer forms of the marginal conditions;
* `TauCeti.IsCoupling.smul`, `TauCeti.IsCoupling.add`, `TauCeti.IsCoupling.smul_add_smul`,
  `TauCeti.IsCoupling.smul_add_smul_left`, `TauCeti.IsCoupling.smul_add_smul_right`,
  `TauCeti.IsCoupling.sum` and `TauCeti.isCoupling_zero` — the relation is compatible with the
  additive and scalar structure of measures, which is what mixtures of transport problems use;
* `TauCeti.IsCoupling.sub_add` — replacing a finite part of a coupling by a measure with the same
  two marginals keeps the coupling property, which is how a plan is perturbed locally;
* `TauCeti.IsCoupling.prodProdProdComm` — exchanging the two middle coordinates of a product of
  two couplings couples the two product measures;
* `TauCeti.IsCoupling.map_prod` — a coupling run alongside an independent sample, with measurable
  maps applied to both coordinates, couples the two pushed-forward products;
* `TauCeti.IsCoupling.pi` — independent couplings of the factors of two finite products couple the
  product measures;
* `TauCeti.exists_isCoupling_cond` — a probability measure has a coupling with its conditional law
  given an event of nonzero measure that moves no point of the event;
* `TauCeti.exists_isCoupling_iff` — a finite measure and any other measure admit a coupling
  exactly when they have the same total mass, the witness being their normalised product;
* `MeasureTheory.Measure.isCoupling_sum_map_permute` and
  `MeasureTheory.Measure.isCoupling_sum_map_restrict_add` — permuting the targets of jointly
  sampled pairs, either everywhere or on a measurable event, preserves both aggregate marginals;
* `TauCeti.isCoupling_sum_map_pi` — pairing the source of each of finitely many independent
  samples with the target of a permuted one preserves both total marginals;
* `TauCeti.isCoupling_withDensity_of_lintegral_eq` — a density against `μ.prod ν` with almost
  everywhere unit rows and almost everywhere constant columns is a coupling of a finite measure
  and a measure of the same mass;
* `TauCeti.isCoupling_map_swap_iff` and `TauCeti.isCoupling_map_prodMap_iff` —
  invariance of the relation under the coordinate swap and under measurable embeddings of the
  two factors;
* `TauCeti.IsCoupling.comap_prodMap` and `TauCeti.IsCoupling.map_comap_prodMap` — a coupling of
  the images of `μ` and `ν` under measurable embeddings is the pushforward of its pullback, which
  couples `μ` and `ν`;
* `TauCeti.isCoupling_map_prodMk_of_aemeasurable` and
  `TauCeti.isCoupling_map_prodMk_of_measurePreserving` — two almost everywhere measurable, in
  particular two measure-preserving, maps out of a common space induce a coupling of their
  targets;
* `MeasureTheory.Measure.isCoupling_diagonalCoupling` — the diagonal coupling couples a measure
  with itself;
* `TauCeti.isCoupling_toMeasure_iff` — the coupling condition on bundled probability measures,
  as the pair of equations for the two marginal pushforwards;
* `TauCeti.IsCoupling.eq_map_prodMk` — a coupling out of a Dirac measure is the
  pushforward of its target along `y ↦ (x, y)`, so it is unique; `IsCoupling.eq_dirac`
  specialises this to a pair of Dirac measures;
* `TauCeti.IsCoupling.ae_lt_dist` — a coupling of measures carried by two balls whose centres are
  far apart only pairs points that are far apart.

## Implementation notes

The argument order `IsCoupling π μ ν` takes the plan first, so that a hypothesis
`hπ : IsCoupling π μ ν` supports dot notation such as `hπ.swap` and `hπ.map`. This convention,
and the choice to state the relation for raw measures rather than only for bundled probability
measures, follow Joseph K. Miller's Apache-2.0 `Vlasov.IsCoupling`
(<https://github.com/Hydrodynamical/Vlasov_Meanfield_Formalization>), the closest existing Lean
development of the same relation; no code is taken from it. The bundled subtype mirrors
`TauCeti.MultiCoupling`, the multi-marginal analogue already in this repository.

The declarations sit in the bare `TauCeti` namespace rather than in `TauCeti.Measure`:
`scripts/lint-dot-notation.py` rejects a new declaration under `TauCeti.<Mathlib type
namespace>` that takes an explicit argument of that type, because `π.IsCoupling μ ν` would not
elaborate there anyway. Dot notation on `hπ` works under either namespace; the bare namespace is
forced by the lint rule and matches `TauCeti.MultiCoupling`. The diagonal coupling and the
joint-law permutation lemmas live in the root `MeasureTheory.Measure` namespace, where
`μ.diagonalCoupling` and `κ.isCoupling_sum_map_permute σ` elaborate.

`IsCoupling` is a `Prop`, never a typeclass: a coupling of two given marginals is not canonical,
and consumers such as transport costs and cut distances minimise over all of them, so instance
resolution must never pick one.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, 2009, Chapter 1
  ("Couplings and changes of variables"), Definition 1.1, which is this relation for two
  probability measures. `TauCeti.IsCoupling` states it for arbitrary measures, so the
  probability case is the bundled `TauCeti.Coupling`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

universe u v w

variable {X : Type u} {Y : Type v} {X' : Type w} {Y' : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
  {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}

/-- `IsCoupling π μ ν` says that the measure `π` on `X × Y` is a coupling, or transport plan,
of `μ` and `ν`: its first marginal is `μ` and its second marginal is `ν`. -/
structure IsCoupling (π : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop where
  /-- The first marginal of a coupling is the prescribed source measure. -/
  fst_eq : π.fst = μ
  /-- The second marginal of a coupling is the prescribed target measure. -/
  snd_eq : π.snd = ν

section Diagonal

/-- The **diagonal coupling** of a measure with itself: the pushforward of `μ` along
`x ↦ (x, x)`. -/
def _root_.MeasureTheory.Measure.diagonalCoupling (μ : Measure X) : Measure (X × X) :=
  μ.map fun x ↦ (x, x)

/-- The diagonal coupling of a measurable set is the measure of its diagonal slice. -/
theorem _root_.MeasureTheory.Measure.diagonalCoupling_apply (μ : Measure X) {s : Set (X × X)}
    (hs : MeasurableSet s) : μ.diagonalCoupling s = μ {x | (x, x) ∈ s} := by
  rw [Measure.diagonalCoupling, Measure.map_apply (measurable_id'.prodMk measurable_id') hs]
  rfl

/-- The diagonal is measure preserving onto the diagonal coupling.

This is the defining pushforward, packaged for the transport lemmas that ask for a
`MeasurePreserving` hypothesis. It is stated here because `diagonalCoupling` is not reducible
outside this module, so a caller cannot supply the pushforward identity by `rfl`. -/
theorem _root_.MeasureTheory.Measure.measurePreserving_diagonal (μ : Measure X) :
    MeasurePreserving (fun x ↦ (x, x)) μ μ.diagonalCoupling :=
  (measurable_id'.prodMk measurable_id').measurePreserving μ

/-- The diagonal coupling couples a measure with itself. -/
theorem _root_.MeasureTheory.Measure.isCoupling_diagonalCoupling (μ : Measure X) :
    IsCoupling μ.diagonalCoupling μ μ :=
  ⟨(Measure.fst_map_prodMk measurable_id' measurable_id').trans Measure.map_id,
    (Measure.snd_map_prodMk measurable_id' measurable_id').trans Measure.map_id⟩

/-- The diagonal coupling of a probability measure is a probability measure. -/
instance _root_.MeasureTheory.Measure.instIsProbabilityMeasureDiagonalCoupling (μ : Measure X)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure μ.diagonalCoupling :=
  by rw [Measure.diagonalCoupling]; infer_instance

end Diagonal

namespace IsCoupling

/-- The first projection out of a coupling is measure preserving. -/
theorem measurePreserving_fst (hπ : IsCoupling π μ ν) :
    MeasurePreserving Prod.fst π μ :=
  ⟨measurable_fst, hπ.fst_eq⟩

/-- The second projection out of a coupling is measure preserving. -/
theorem measurePreserving_snd (hπ : IsCoupling π μ ν) :
    MeasurePreserving Prod.snd π ν :=
  ⟨measurable_snd, hπ.snd_eq⟩

section Integral

section Composition

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- An integrable function of the first marginal remains integrable after composition with the
first projection from a coupling. -/
theorem integrable_comp_fst (hπ : IsCoupling π μ ν) {f : X → ε} (hf : Integrable f μ) :
    Integrable (fun p : X × Y ↦ f p.1) π :=
  hπ.measurePreserving_fst.integrable_comp_of_integrable hf

/-- An integrable function of the second marginal remains integrable after composition with the
second projection from a coupling. -/
theorem integrable_comp_snd (hπ : IsCoupling π μ ν) {f : Y → ε} (hf : Integrable f ν) :
    Integrable (fun p : X × Y ↦ f p.2) π :=
  hπ.measurePreserving_snd.integrable_comp_of_integrable hf

end Composition

section Sum

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε]

/-- The sum of two integrable marginal functions is integrable against every coupling. -/
theorem integrable_add_split (hπ : IsCoupling π μ ν) {f : X → ε} {g : Y → ε}
    (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : X × Y ↦ f p.1 + g p.2) π :=
  (hπ.integrable_comp_fst hf).add (hπ.integrable_comp_snd hg)

end Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function of the first coordinate integrates against a coupling as it does against the first
marginal. -/
theorem integral_comp_fst (hπ : IsCoupling π μ ν) {f : X → E}
    (hf : AEStronglyMeasurable f μ) : ∫ p, f p.1 ∂π = ∫ x, f x ∂μ := by
  rw [← hπ.measurePreserving_fst.map_eq] at hf ⊢
  exact (integral_map measurable_fst.aemeasurable hf).symm

/-- A function of the second coordinate integrates against a coupling as it does against the second
marginal. -/
theorem integral_comp_snd (hπ : IsCoupling π μ ν) {f : Y → E}
    (hf : AEStronglyMeasurable f ν) : ∫ p, f p.2 ∂π = ∫ y, f y ∂ν := by
  rw [← hπ.measurePreserving_snd.map_eq] at hf ⊢
  exact (integral_map measurable_snd.aemeasurable hf).symm

/-- The difference of two marginal integrals equals the integral of the difference
of the pulled-back functions against any coupling. -/
theorem integral_sub_integral_eq (hπ : IsCoupling π μ ν) {f : X → E} {g : Y → E}
    (hf : Integrable f μ) (hg : Integrable g ν) :
    ∫ x, f x ∂μ - ∫ y, g y ∂ν = ∫ z, (f z.1 - g z.2) ∂π := by
  rw [integral_sub (hπ.integrable_comp_fst hf) (hπ.integrable_comp_snd hg),
    hπ.integral_comp_fst hf.aestronglyMeasurable, hπ.integral_comp_snd hg.aestronglyMeasurable]

/-- A nonnegative a.e.-measurable function of the first coordinate has the same lower integral
against a coupling as against its first marginal. -/
theorem lintegral_comp_fst (hπ : IsCoupling π μ ν) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) : ∫⁻ p, f p.1 ∂π = ∫⁻ x, f x ∂μ := by
  rw [← hπ.measurePreserving_fst.map_eq] at hf ⊢
  exact (lintegral_map' hf measurable_fst.aemeasurable).symm

/-- A nonnegative a.e.-measurable function of the second coordinate has the same lower integral
against a coupling as against its second marginal. -/
theorem lintegral_comp_snd (hπ : IsCoupling π μ ν) {f : Y → ℝ≥0∞}
    (hf : AEMeasurable f ν) : ∫⁻ p, f p.2 ∂π = ∫⁻ y, f y ∂ν := by
  rw [← hπ.measurePreserving_snd.map_eq] at hf ⊢
  exact (lintegral_map' hf measurable_snd.aemeasurable).symm

/-- **Integrability from upper bounds and a nonnegative split sum.** Let `f` and `g` be almost
everywhere strongly measurable and bounded above almost everywhere by integrable functions of the
two marginals. If `f x + g y ≥ 0` for
`π`-almost every `(x, y)`, then `f` and `g` are both integrable. -/
theorem integrable_and_integrable_of_ae_add_nonneg (hπ : IsCoupling π μ ν) {f : X → ℝ}
    {g : Y → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) {U : X → ℝ}
    {V : Y → ℝ} (hU : Integrable U μ) (hV : Integrable V ν) (hfU : ∀ᵐ x ∂μ, f x ≤ U x)
    (hgV : ∀ᵐ y ∂ν, g y ≤ V y) (hfg : ∀ᵐ z ∂π, 0 ≤ f z.1 + g z.2) :
    Integrable f μ ∧ Integrable g ν := by
  have hG := hπ.integrable_add_split hU.abs hV.abs
  have hbound : ∀ᵐ z ∂π, |f z.1| ≤ |U z.1| + |V z.2| ∧ |g z.2| ≤ |U z.1| + |V z.2| := by
    filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae hfU,
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae hgV, hfg] with z hzU hzV hz
    have := le_abs_self (U z.1)
    have := le_abs_self (V z.2)
    have := abs_nonneg (U z.1)
    have := abs_nonneg (V z.2)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  exact ⟨(hπ.measurePreserving_fst.integrable_comp hf).1 <|
      hG.mono' (hf.comp_measurePreserving hπ.measurePreserving_fst) <|
        hbound.mono fun _ hz ↦ by simpa [Real.norm_eq_abs] using hz.1,
    (hπ.measurePreserving_snd.integrable_comp hg).1 <|
      hG.mono' (hg.comp_measurePreserving hπ.measurePreserving_snd) <|
        hbound.mono fun _ hz ↦ by simpa [Real.norm_eq_abs] using hz.2⟩

end Integral

/-- A coupling gives the measurable cylinder `s ×ˢ univ` the source mass of `s`. -/
theorem measure_prod_univ (hπ : IsCoupling π μ ν) {s : Set X} (hs : MeasurableSet s) :
    π (s ×ˢ univ) = μ s := by
  rw [prod_univ, ← Measure.fst_apply hs, hπ.fst_eq]

/-- A coupling gives the measurable cylinder `univ ×ˢ t` the target mass of `t`. -/
theorem measure_univ_prod (hπ : IsCoupling π μ ν) {t : Set Y} (ht : MeasurableSet t) :
    π (univ ×ˢ t) = ν t := by
  rw [univ_prod, ← Measure.snd_apply ht, hπ.snd_eq]

/-- **Transport up to an exceptional set.** If a coupling `π` gives mass at most `δ` to the pairs
of cost `c` at least `δ`, then it moves every measurable set `s` into the points at cost less than
`δ` from `s`, up to mass `δ`. -/
theorem measure_le_of_measure_setOf_le (hπ : IsCoupling π μ ν) {c : X → Y → ℝ≥0∞} {δ : ℝ≥0∞}
    (h : π {z | δ ≤ c z.1 z.2} ≤ δ) {s : Set X} (hs : MeasurableSet s) :
    μ s ≤ ν {y | ∃ x ∈ s, c x y < δ} + δ :=
  calc μ s = π (s ×ˢ univ) := (hπ.measure_prod_univ hs).symm
    _ ≤ π (Prod.snd ⁻¹' {y | ∃ x ∈ s, c x y < δ} ∪ {z | δ ≤ c z.1 z.2}) := by
        refine measure_mono fun z hz ↦ ?_
        rcases lt_or_ge (c z.1 z.2) δ with hlt | hge
        · exact .inl ⟨z.1, hz.1, hlt⟩
        · exact .inr hge
    _ ≤ π (Prod.snd ⁻¹' {y | ∃ x ∈ s, c x y < δ}) + π {z | δ ≤ c z.1 z.2} := measure_union_le _ _
    _ ≤ ν {y | ∃ x ∈ s, c x y < δ} + δ := by
        rw [← hπ.snd_eq]
        exact add_le_add (Measure.le_map_apply measurable_snd.aemeasurable _) h

/-- The source measure of a coupling has the total mass of the coupling. -/
theorem measure_univ_left (hπ : IsCoupling π μ ν) : μ univ = π univ := by
  rw [← hπ.fst_eq, Measure.fst_univ]

/-- The target measure of a coupling has the total mass of the coupling. -/
theorem measure_univ_right (hπ : IsCoupling π μ ν) : ν univ = π univ := by
  rw [← hπ.snd_eq, Measure.snd_univ]

/-- Coupled measures have equal total mass. Measures of different total mass are therefore not
coupled by anything. -/
theorem measure_univ_eq (hπ : IsCoupling π μ ν) : μ univ = ν univ :=
  hπ.measure_univ_left.trans hπ.measure_univ_right.symm

/-- A coupling of a finite measure is finite. -/
theorem isFiniteMeasure [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) : IsFiniteMeasure π :=
  ⟨by rw [← hπ.measure_univ_left]; exact measure_lt_top μ univ⟩

/-- A coupling of a probability measure is a probability measure. -/
theorem isProbabilityMeasure [IsProbabilityMeasure μ] (hπ : IsCoupling π μ ν) :
    IsProbabilityMeasure π :=
  ⟨by rw [← hπ.measure_univ_left, measure_univ]⟩

/-- A coupling with a finite target measure is finite. -/
theorem isFiniteMeasure_of_right [IsFiniteMeasure ν] (hπ : IsCoupling π μ ν) :
    IsFiniteMeasure π :=
  ⟨by rw [← hπ.measure_univ_right]; exact measure_lt_top ν univ⟩

/-- A coupling with a probability target measure is a probability measure. -/
theorem isProbabilityMeasure_of_right [IsProbabilityMeasure ν] (hπ : IsCoupling π μ ν) :
    IsProbabilityMeasure π :=
  ⟨by rw [← hπ.measure_univ_right, measure_univ]⟩

/-- The target of a coupling of a probability measure is a probability measure. -/
theorem isProbabilityMeasure_right [IsProbabilityMeasure μ] (hπ : IsCoupling π μ ν) :
    IsProbabilityMeasure ν :=
  ⟨by rw [← hπ.measure_univ_eq, measure_univ]⟩

/-- Exchanging the two coordinates of a coupling of `μ` and `ν` gives a coupling of `ν`
and `μ`. -/
protected theorem swap (hπ : IsCoupling π μ ν) : IsCoupling (π.map Prod.swap) ν μ where
  fst_eq := Measure.fst_map_swap.trans hπ.snd_eq
  snd_eq := Measure.snd_map_swap.trans hπ.fst_eq

/-- **Transport up to an exceptional set, from the target.** If a coupling `π` gives mass at most
`δ` to the pairs of cost `c` at least `δ`, then every measurable set `t` of the target is covered,
up to mass `δ`, by the points at cost less than `δ` from `t`. -/
theorem measure_le_of_measure_setOf_le_right (hπ : IsCoupling π μ ν) {c : X → Y → ℝ≥0∞}
    {δ : ℝ≥0∞} (h : π {z | δ ≤ c z.1 z.2} ≤ δ) {t : Set Y} (ht : MeasurableSet t) :
    ν t ≤ μ {x | ∃ y ∈ t, c x y < δ} + δ := by
  -- The swapped exceptional set is the preimage of `{z | δ ≤ c z.1 z.2}` under `Prod.swap`, a
  -- measurable embedding, so its mass is computed even if it is not measurable.
  have hswap : MeasurableEmbedding (Prod.swap : X × Y → Y × X) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have h' : π.map Prod.swap (Prod.swap ⁻¹' {z | δ ≤ c z.1 z.2}) ≤ δ := by
    rwa [hswap.map_apply, Prod.swap_leftInverse.preimage_preimage]
  exact hπ.swap.measure_le_of_measure_setOf_le (c := fun y x ↦ c x y) h' ht

/-- Pushing a coupling forward coordinatewise along measurable maps couples the two
pushforwards. -/
protected theorem map (hπ : IsCoupling π μ ν) {f : X → X'} {g : Y → Y'} (hf : Measurable f)
    (hg : Measurable g) : IsCoupling (π.map (Prod.map f g)) (μ.map f) (ν.map g) where
  fst_eq := by
    rw [← hπ.fst_eq]
    simp only [Measure.fst, Measure.map_map measurable_fst (hf.prodMap hg),
      Measure.map_map hf measurable_fst, Prod.map_fst']
  snd_eq := by
    rw [← hπ.snd_eq]
    simp only [Measure.snd, Measure.map_map measurable_snd (hf.prodMap hg),
      Measure.map_map hg measurable_snd, Prod.map_snd']

/-- For a monotone functional of a family of cost integrals, the infimum over couplings of
the target laws is bounded by the value on any source coupling with the costs pulled back
along the two measure-preserving maps. The costs need not be measurable. -/
theorem iInf_le_of_monotone_lintegral_map {ι α : Type*} [CompleteLattice α]
    {μ' : Measure X'} {ν' : Measure Y'} {f : X → X'} {g : Y → Y'}
    (hπ : IsCoupling π μ ν) (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν')
    (w : ι → X' × Y' → ℝ≥0∞) {F : (ι → ℝ≥0∞) → α} (hF : Monotone F) :
    ⨅ γ, ⨅ _ : IsCoupling γ μ' ν', F (fun i ↦ ∫⁻ z, w i z ∂γ) ≤
      F (fun i ↦ ∫⁻ z, w i (f z.1, g z.2) ∂π) := by
  have hγ := hπ.map hf.measurable hg.measurable
  rw [hf.map_eq, hg.map_eq] at hγ
  refine iInf₂_le_of_le _ hγ (hF fun i ↦ ?_)
  exact lintegral_map_le (w i) (hf.measurable.prodMap hg.measurable).aemeasurable

/-- For measurable costs, `IsCoupling.iInf_le_of_monotone_lintegral_map` holds for an arbitrary
function `F` of the integrals: mapping the coupling does not change them. -/
theorem iInf_le_of_lintegral_map {ι α : Type*} [CompleteLattice α]
    {μ' : Measure X'} {ν' : Measure Y'} {f : X → X'} {g : Y → Y'}
    (hπ : IsCoupling π μ ν) (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν')
    {w : ι → X' × Y' → ℝ≥0∞} (hw : ∀ i, Measurable (w i)) (F : (ι → ℝ≥0∞) → α) :
    ⨅ γ, ⨅ _ : IsCoupling γ μ' ν', F (fun i ↦ ∫⁻ z, w i z ∂γ) ≤
      F (fun i ↦ ∫⁻ z, w i (f z.1, g z.2) ∂π) := by
  have hγ := hπ.map hf.measurable hg.measurable
  rw [hf.map_eq, hg.map_eq] at hγ
  refine iInf₂_le_of_le _ hγ (congrArg F (funext fun i ↦ ?_)).le
  exact lintegral_map (hw i) (hf.measurable.prodMap hg.measurable)

/-- Scaling a coupling scales both of its marginals by the same factor. The factor may be any
scalar acting on measures through `ℝ≥0∞`, such as an `ℝ≥0` or an `ℝ≥0∞`. -/
protected theorem smul (hπ : IsCoupling π μ ν) {R : Type*} [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R) :
    IsCoupling (c • π) (c • μ) (c • ν) where
  fst_eq := by
    simpa only [Measure.fst, Measure.map_smul c measurable_fst.aemeasurable] using
      congrArg (c • ·) hπ.fst_eq
  snd_eq := by
    simpa only [Measure.snd, Measure.map_smul c measurable_snd.aemeasurable] using
      congrArg (c • ·) hπ.snd_eq

/-- The sum of a coupling of `μ, ν` and a coupling of `μ', ν'` couples `μ + μ'` and `ν + ν'`. -/
protected theorem add {σ : Measure (X × Y)} {μ' : Measure X} {ν' : Measure Y}
    (hπ : IsCoupling π μ ν) (hσ : IsCoupling σ μ' ν') :
    IsCoupling (π + σ) (μ + μ') (ν + ν') where
  fst_eq := by rw [Measure.fst_add, hπ.fst_eq, hσ.fst_eq]
  snd_eq := by rw [Measure.snd_add, hπ.snd_eq, hσ.snd_eq]

/-- A convex combination of two couplings of `μ` and `ν` is again a coupling of `μ` and `ν`.
The weights may lie in any semiring acting on measures through `ℝ≥0∞`, such as `ℝ≥0` or
`ℝ≥0∞`. -/
protected theorem smul_add_smul {σ : Measure (X × Y)} (hπ : IsCoupling π μ ν)
    (hσ : IsCoupling σ μ ν) {R : Type*} [Semiring R] [Module R ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] {a b : R} (hab : a + b = 1) :
    IsCoupling (a • π + b • σ) μ ν := by
  have h := (hπ.smul a).add (hσ.smul b)
  rwa [← add_smul, ← add_smul, hab, one_smul, one_smul] at h

/-- A convex combination of couplings with a common target marginal couples the convex combination
of their source marginals to that target. The weights may lie in any semiring acting on measures
through `ℝ≥0∞`. -/
protected theorem smul_add_smul_left {σ : Measure (X × Y)} {μ' : Measure X}
    (hπ : IsCoupling π μ ν) (hσ : IsCoupling σ μ' ν) {R : Type*} [Semiring R]
    [Module R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] {a b : R} (hab : a + b = 1) :
    IsCoupling (a • π + b • σ) (a • μ + b • μ') ν := by
  have h := (hπ.smul a).add (hσ.smul b)
  rwa [← add_smul, hab, one_smul] at h

/-- A convex combination of couplings with a common source marginal couples that source to the
convex combination of their target marginals. The weights may lie in any semiring acting on
measures through `ℝ≥0∞`. -/
protected theorem smul_add_smul_right {σ : Measure (X × Y)} {ν' : Measure Y}
    (hπ : IsCoupling π μ ν) (hσ : IsCoupling σ μ ν') {R : Type*} [Semiring R]
    [Module R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] {a b : R} (hab : a + b = 1) :
    IsCoupling (a • π + b • σ) μ (a • ν + b • ν') := by
  have h := (hπ.smul a).add (hσ.smul b)
  rwa [← add_smul, hab, one_smul] at h

/-- The sum of a family of couplings couples the sums of the two families of marginals. -/
protected theorem sum {ι : Type*} {πs : ι → Measure (X × Y)} {μs : ι → Measure X}
    {νs : ι → Measure Y} (h : ∀ i, IsCoupling (πs i) (μs i) (νs i)) :
    IsCoupling (Measure.sum πs) (Measure.sum μs) (Measure.sum νs) where
  fst_eq := (Measure.fst_sum πs).trans (congrArg Measure.sum (funext fun i ↦ (h i).fst_eq))
  snd_eq := (Measure.snd_sum πs).trans (congrArg Measure.sum (funext fun i ↦ (h i).snd_eq))

/-- **Rerouting part of a coupling.** Removing a finite part `κ ≤ π` of a coupling and putting
back any measure `κ'` with the same two marginals as `κ` gives again a coupling of the same
pair. -/
protected theorem sub_add {κ κ' : Measure (X × Y)} [IsFiniteMeasure κ] (hπ : IsCoupling π μ ν)
    (hκ : κ ≤ π) (hκ' : IsCoupling κ' κ.fst κ.snd) : IsCoupling (π - κ + κ') μ ν := by
  have h := (IsCoupling.mk rfl rfl : IsCoupling (π - κ) (π - κ).fst (π - κ).snd).add hκ'
  rwa [← Measure.fst_add, ← Measure.snd_add, Measure.sub_add_cancel_of_le hκ, hπ.fst_eq,
    hπ.snd_eq] at h

/-- Pushing a coupling forward along a measurable map of the source alone. -/
protected theorem map_left (hπ : IsCoupling π μ ν) {f : X → X'} (hf : Measurable f) :
    IsCoupling (π.map (Prod.map f id)) (μ.map f) ν := by
  simpa only [Measure.map_id] using hπ.map hf measurable_id

/-- Pushing a coupling forward along a measurable map of the target alone. -/
protected theorem map_right (hπ : IsCoupling π μ ν) {g : Y → Y'} (hg : Measurable g) :
    IsCoupling (π.map (Prod.map id g)) μ (ν.map g) := by
  simpa only [Measure.map_id] using hπ.map measurable_id hg

/-- Pushing a coupling forward coordinatewise along maps that are almost everywhere measurable for
the two marginals couples the two pushforwards. -/
protected theorem map₀ (hπ : IsCoupling π μ ν) {f : X → X'} {g : Y → Y'} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g ν) : IsCoupling (π.map (Prod.map f g)) (μ.map f) (ν.map g) := by
  have hfπ := hf.comp_quasiMeasurePreserving hπ.measurePreserving_fst.quasiMeasurePreserving
  have hgπ := hg.comp_quasiMeasurePreserving hπ.measurePreserving_snd.quasiMeasurePreserving
  constructor
  · calc
      _ = π.map (f ∘ Prod.fst) := Measure.fst_map_prodMk₀ hfπ hgπ
      _ = μ.map f := by
        rw [← AEMeasurable.map_map_of_aemeasurable
          (hπ.measurePreserving_fst.map_eq.symm ▸ hf) measurable_fst.aemeasurable]
        exact congrArg (Measure.map f) hπ.measurePreserving_fst.map_eq
  · calc
      _ = π.map (g ∘ Prod.snd) := Measure.snd_map_prodMk₀ hfπ hgπ
      _ = ν.map g := by
        rw [← AEMeasurable.map_map_of_aemeasurable
          (hπ.measurePreserving_snd.map_eq.symm ▸ hg) measurable_snd.aemeasurable]
        exact congrArg (Measure.map g) hπ.measurePreserving_snd.map_eq

/-- **Rearranging a product of plans.** Exchanging the two middle coordinates of the product of a
coupling of `μ, ν` and an s-finite coupling of `μ', ν'` gives a coupling of `μ ⊗ μ'` and
`ν ⊗ ν'`. The first plan may be an arbitrary measure. -/
protected theorem prodProdProdComm {π' : Measure (X' × Y')} {μ' : Measure X'} {ν' : Measure Y'}
    [SFinite π'] (hπ : IsCoupling π μ ν) (hπ' : IsCoupling π' μ' ν') :
    IsCoupling ((π.prod π').map fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2)))
      (μ.prod μ') (ν.prod ν') := by
  have hX : Measurable (Prod.map Prod.fst Prod.fst : (X × Y) × X' × Y' → X × X') :=
    measurable_fst.prodMap measurable_fst
  have hY : Measurable (Prod.map Prod.snd Prod.snd : (X × Y) × X' × Y' → Y × Y') :=
    measurable_snd.prodMap measurable_snd
  constructor
  · have h : ((π.prod π').map fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))).fst
        = (π.prod π').map (Prod.map Prod.fst Prod.fst) :=
      Measure.fst_map_prodMk hX hY
    rw [h, ← Measure.map_prod_map π π' measurable_fst measurable_fst]
    exact congrArg₂ Measure.prod hπ.fst_eq hπ'.fst_eq
  · have h : ((π.prod π').map fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))).snd
        = (π.prod π').map (Prod.map Prod.snd Prod.snd) :=
      Measure.snd_map_prodMk hX hY
    rw [h, ← Measure.map_prod_map π π' measurable_snd measurable_snd]
    exact congrArg₂ Measure.prod hπ.snd_eq hπ'.snd_eq

/-- **Running a coupling alongside an independent sample.** If `π` couples `μ` and `ν`, then
sampling `(x, y) ∼ π` and an independent `z ∼ η` for an s-finite measure `η` and applying
`f (·, z)` and `g (·, z)` to the two coordinates couples the pushforwards of `μ ⊗ η` along `f`
and of `ν ⊗ η` along `g`. No s-finiteness assumption on `π` is needed. -/
protected theorem map_prod {H : Type*} [MeasurableSpace H] (hπ : IsCoupling π μ ν)
    (η : Measure H) [SFinite η] {f : X × H → X'} {g : Y × H → Y'} (hf : Measurable f)
    (hg : Measurable g) :
    IsCoupling ((π.prod η).map fun w ↦ (f (w.1.1, w.2), g (w.1.2, w.2)))
      ((μ.prod η).map f) ((ν.prod η).map g) := by
  -- Pair `π` with the diagonal plan of `η`, rearrange, and push forward coordinatewise.
  let _ : SFinite η.diagonalCoupling := by
    rw [← η.measurePreserving_diagonal.map_eq]
    infer_instance
  have h := (hπ.prodProdProdComm η.isCoupling_diagonalCoupling).map hf hg
  have hprod : π.prod η.diagonalCoupling =
      (π.prod η).map (Prod.map id fun z ↦ (z, z)) := by
    simpa only [Measure.map_id, η.measurePreserving_diagonal.map_eq] using
      Measure.map_prod_map π η measurable_id η.measurePreserving_diagonal.measurable
  rwa [hprod, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h

section Metric

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] {q : Measure (Z × Z)}
  {μ' ν' : Measure Z} {x y : Z} {r r' D : ℝ}

/-- If the marginals of a coupling `q` are carried by the balls `B(x, r)` and `B(y, r')`, whose
centres are at distance at least `D + r + r'`, then `q`-almost every pair is at distance more
than `D`. -/
theorem ae_lt_dist (hq : IsCoupling q μ' ν') (hμ : ∀ᵐ x' ∂μ', x' ∈ Metric.ball x r)
    (hν : ∀ᵐ y' ∂ν', y' ∈ Metric.ball y r') (hxy : D + r + r' ≤ dist x y) :
    ∀ᵐ z ∂q, D < dist z.1 z.2 := by
  filter_upwards [hq.measurePreserving_fst.quasiMeasurePreserving.ae hμ,
    hq.measurePreserving_snd.quasiMeasurePreserving.ae hν] with z hz₀ hz₁
  rw [Metric.mem_ball] at hz₀ hz₁
  linarith [dist_triangle x z.1 y, dist_triangle z.1 z.2 y, dist_comm x z.1]

end Metric

end IsCoupling

/-- The converse of `TauCeti.IsCoupling.measure_prod_univ` and
`TauCeti.IsCoupling.measure_univ_prod`: the coupling relation can be checked on measurable
cylinders, one for each factor. -/
theorem isCoupling_of_measure_prod_univ_of_measure_univ_prod
    (hs : ∀ s, MeasurableSet s → π (s ×ˢ univ) = μ s)
    (ht : ∀ t, MeasurableSet t → π (univ ×ˢ t) = ν t) : IsCoupling π μ ν where
  fst_eq := Measure.ext fun s hsm ↦ by rw [Measure.fst_apply hsm, ← prod_univ]; exact hs s hsm
  snd_eq := Measure.ext fun t htm ↦ by rw [Measure.snd_apply htm, ← univ_prod]; exact ht t htm

/-- A density `f` against `μ.prod ν` whose rows integrate to `1` against `ν` for `μ`-almost every
`x`, and whose columns integrate to a constant against `μ` for `ν`-almost every `y`, defines a
coupling of `μ` and `ν`, when `μ` is a finite measure and `ν` has the same total mass. -/
theorem isCoupling_withDensity_of_lintegral_eq [IsFiniteMeasure μ]
    (hμν : μ univ = ν univ) {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν))
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, f (x, y) ∂ν = 1) {κ : ℝ≥0∞}
    (hcol : ∀ᵐ y ∂ν, ∫⁻ x, f (x, y) ∂μ = κ) :
    IsCoupling ((μ.prod ν).withDensity f) μ ν := by
  have : IsFiniteMeasure ν := ⟨by rw [← hμν]; exact measure_lt_top μ univ⟩
  by_cases hν : ν = 0
  · have hμ : μ = 0 := by rwa [← Measure.measure_univ_eq_zero, hμν, Measure.measure_univ_eq_zero]
    subst hμ hν
    exact ⟨by simp, by simp⟩
  have hfst : ((μ.prod ν).withDensity f).fst = μ := by
    ext s hs
    rw [Measure.fst_apply hs, ← prod_univ, withDensity_apply _ (hs.prod MeasurableSet.univ),
      setLIntegral_prod _ hf.restrict]
    simp_rw [Measure.restrict_univ]
    rw [setLIntegral_congr_fun_ae hs (hrow.mono fun x hx _ ↦ hx), setLIntegral_const, one_mul]
  have hsnd (t : Set Y) (ht : MeasurableSet t) : ((μ.prod ν).withDensity f).snd t = κ * ν t := by
    rw [Measure.snd_apply ht, ← univ_prod, withDensity_apply _ (MeasurableSet.univ.prod ht),
      setLIntegral_prod_symm _ hf.restrict]
    simp_rw [Measure.restrict_univ]
    rw [setLIntegral_congr_fun_ae ht (hcol.mono fun y hy _ ↦ hy), setLIntegral_const]
  -- Comparing total masses forces `κ = 1`.
  have hκ : κ = 1 := by
    have h₁ := hsnd univ MeasurableSet.univ
    rw [Measure.snd_univ, ← Measure.fst_univ, hfst, hμν] at h₁
    exact (ENNReal.mul_eq_right (Measure.measure_univ_ne_zero.2 hν) (measure_ne_top _ _)).1
      h₁.symm
  refine ⟨hfst, ?_⟩
  ext t ht
  rw [hsnd t ht, hκ, one_mul]

/-- The coupling relation is invariant under exchanging the two coordinates. -/
@[simp]
theorem isCoupling_map_swap_iff : IsCoupling (π.map Prod.swap) ν μ ↔ IsCoupling π μ ν :=
  ⟨fun h ↦ ⟨Measure.snd_map_swap.symm.trans h.snd_eq, Measure.fst_map_swap.symm.trans h.fst_eq⟩,
    IsCoupling.swap⟩

/-- The coupling relation is invariant under measurable embeddings of the two factors. -/
@[simp]
theorem isCoupling_map_prodMap_iff {e : X → X'} {f : Y → Y'} (he : MeasurableEmbedding e)
    (hf : MeasurableEmbedding f) :
    IsCoupling (π.map (Prod.map e f)) (μ.map e) (ν.map f) ↔ IsCoupling π μ ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map he.measurable hf.measurable⟩
  -- `π` couples its own marginals, whose images are then the marginals of `μ.map e`, `ν.map f`.
  have h' := (IsCoupling.mk rfl rfl : IsCoupling π π.fst π.snd).map he.measurable hf.measurable
  exact ⟨he.map_injective (h'.fst_eq.symm.trans h.fst_eq),
    hf.map_injective (h'.snd_eq.symm.trans h.snd_eq)⟩

/-- A coupling of the images of `μ` and `ν` under measurable embeddings `e` and `f` gives full
mass to the range of `Prod.map e f`, so it is the pushforward of its pullback. -/
theorem IsCoupling.map_comap_prodMap {σ : Measure (X' × Y')} {e : X → X'} {f : Y → Y'}
    (hσ : IsCoupling σ (μ.map e) (ν.map f)) (he : MeasurableEmbedding e)
    (hf : MeasurableEmbedding f) : (σ.comap (Prod.map e f)).map (Prod.map e f) = σ := by
  rw [(he.prodMap hf).map_comap, Measure.restrict_eq_self_of_ae_mem]
  filter_upwards [hσ.measurePreserving_fst.quasiMeasurePreserving.ae
      (ae_map_mem_range he.measurableSet_range he.measurable.aemeasurable),
    hσ.measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_map_mem_range hf.measurableSet_range hf.measurable.aemeasurable)] with w hw1 hw2
  rw [range_prodMap]
  exact ⟨hw1, hw2⟩

/-- A coupling of the images of `μ` and `ν` under measurable embeddings `e` and `f` pulls back
along `Prod.map e f` to a coupling of `μ` and `ν`. -/
theorem IsCoupling.comap_prodMap {σ : Measure (X' × Y')} {e : X → X'} {f : Y → Y'}
    (hσ : IsCoupling σ (μ.map e) (ν.map f)) (he : MeasurableEmbedding e)
    (hf : MeasurableEmbedding f) : IsCoupling (σ.comap (Prod.map e f)) μ ν :=
  (isCoupling_map_prodMap_iff he hf).1 (by rwa [hσ.map_comap_prodMap he hf])

/-- Two almost everywhere measurable maps `f` and `g` out of a common space `(Ω, γ)`, pushing `γ`
to `μ` and to `ν`, induce the coupling `(f, g)_# γ` of `μ` and `ν`. -/
theorem isCoupling_map_prodMk_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {γ : Measure Ω} {f : Ω → X} {g : Ω → Y} (hf : AEMeasurable f γ) (hg : AEMeasurable g γ)
    (hfμ : γ.map f = μ) (hgν : γ.map g = ν) : IsCoupling (γ.map fun w ↦ (f w, g w)) μ ν :=
  ⟨(Measure.fst_map_prodMk₀ hf hg).trans hfμ, (Measure.snd_map_prodMk₀ hf hg).trans hgν⟩

/-- Two measure-preserving maps `f` and `g` out of a common space `(Ω, γ)` induce the coupling
`(f, g)_# γ` of their targets. -/
theorem isCoupling_map_prodMk_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    {γ : Measure Ω} {f : Ω → X} {g : Ω → Y} (hf : MeasurePreserving f γ μ)
    (hg : MeasurePreserving g γ ν) : IsCoupling (γ.map fun w ↦ (f w, g w)) μ ν :=
  isCoupling_map_prodMk_of_aemeasurable hf.measurable.aemeasurable hg.measurable.aemeasurable
    hf.map_eq hg.map_eq

/-- **Independent couplings of the factors couple the products.** If each `ρ i` couples the
σ-finite measures `μ i` and `ν i`, then drawing the pairs `w i ∼ ρ i` independently and collecting
the first and the second coordinates couples `Measure.pi μ` and `Measure.pi ν`. -/
theorem IsCoupling.pi {ι : Type*} [Fintype ι] {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] {ρ : ∀ i, Measure (X i × Y i)}
    {μ : ∀ i, Measure (X i)} {ν : ∀ i, Measure (Y i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, IsCoupling (ρ i) (μ i) (ν i)) :
    IsCoupling ((Measure.pi ρ).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))
      (Measure.pi μ) (Measure.pi ν) := by
  have hfst : Measurable fun (w : ∀ i, X i × Y i) i ↦ (w i).1 := by fun_prop
  have hsnd : Measurable fun (w : ∀ i, X i × Y i) i ↦ (w i).2 := by fun_prop
  have hμ (i : ι) : (ρ i).map Prod.fst = μ i := (h i).fst_eq
  have hν (i : ι) : (ρ i).map Prod.snd = ν i := (h i).snd_eq
  have (i : ι) : SigmaFinite ((ρ i).map Prod.fst) := by rw [hμ]; infer_instance
  have (i : ι) : SigmaFinite ((ρ i).map Prod.snd) := by rw [hν]; infer_instance
  refine isCoupling_map_prodMk_of_aemeasurable hfst.aemeasurable hsnd.aemeasurable ?_ ?_
  · rw [Measure.pi_map_pi (f := fun _ ↦ Prod.fst) fun _ ↦ measurable_fst.aemeasurable,
      funext hμ]
  · rw [Measure.pi_map_pi (f := fun _ ↦ Prod.snd) fun _ ↦ measurable_snd.aemeasurable,
      funext hν]

/-- The zero measure couples the two zero measures. -/
@[simp]
theorem isCoupling_zero : IsCoupling (0 : Measure (X × Y)) (0 : Measure X) (0 : Measure Y) :=
  ⟨Measure.fst_zero, Measure.snd_zero⟩

/-- The product measure couples two probability measures, so probability measures always have
a coupling. -/
@[simp]
theorem isCoupling_prod (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsCoupling (μ.prod ν) μ ν :=
  ⟨Measure.fst_prod, Measure.snd_prod⟩

/-- If `μ` is a probability measure and `s` is a measurable set with `μ s ≠ 0`, then `μ` has a
coupling with its conditional law `μ[|s]` that moves no point of `s`: almost surely, if the first
coordinate lies in `s` then the second coordinate equals it. -/
theorem exists_isCoupling_cond {X : Type*} [MeasurableSpace X] [MeasurableEq X] (μ : Measure X)
    [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s) (h0 : μ s ≠ 0) :
    ∃ γ, IsCoupling γ μ (ProbabilityTheory.cond μ s) ∧ ∀ᵐ z ∂γ, z.1 ∈ s → z.2 = z.1 := by
  classical
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) :=
    ProbabilityTheory.cond_isProbabilityMeasure h0
  have hg : Measurable fun z : X × X ↦ if z.1 ∈ s then z.1 else z.2 :=
    .ite (measurable_fst hs) measurable_fst measurable_snd
  -- Draw `x ∼ μ`, keep it if it lies in `s`, and otherwise replace it by an independent draw from
  -- the conditional law.
  refine ⟨(μ.prod (ProbabilityTheory.cond μ s)).map fun z ↦ (z.1, if z.1 ∈ s then z.1 else z.2),
    isCoupling_map_prodMk_of_aemeasurable (f := Prod.fst) (by fun_prop) hg.aemeasurable
      measurePreserving_fst.map_eq ?_, ?_⟩
  · ext t ht
    have hpre : (fun z : X × X ↦ if z.1 ∈ s then z.1 else z.2) ⁻¹' t =
        ((s ∩ t) ×ˢ univ) ∪ (sᶜ ×ˢ t) := by
      ext z
      by_cases hz : z.1 ∈ s <;> simp [hz]
    rw [Measure.map_apply hg ht, hpre, measure_union _ (hs.compl.prod ht), Measure.prod_prod,
      Measure.prod_prod, measure_univ, mul_one]
    · rw [ProbabilityTheory.cond_apply hs]
      calc μ (s ∩ t) + μ sᶜ * ((μ s)⁻¹ * μ (s ∩ t))
          = μ s * ((μ s)⁻¹ * μ (s ∩ t)) + μ sᶜ * ((μ s)⁻¹ * μ (s ∩ t)) := by
            rw [← mul_assoc (μ s), ENNReal.mul_inv_cancel h0 (measure_ne_top μ s), one_mul]
        _ = (μ s + μ sᶜ) * ((μ s)⁻¹ * μ (s ∩ t)) := (add_mul _ _ _).symm
        _ = (μ s)⁻¹ * μ (s ∩ t) := by
            rw [measure_add_measure_compl hs, measure_univ, one_mul]
    · exact Set.disjoint_left.2 fun z hz hz' ↦ hz'.1 hz.1.1
  · rw [ae_map_iff (measurable_fst.prodMk hg).aemeasurable]
    · exact .of_forall fun z hz ↦ ite_eq_left hz
    · exact (measurable_fst hs).himp (measurableSet_eq_fun measurable_snd measurable_fst)

/-- A finite measure and a measure of equal total mass are coupled by their normalised product.
The equality makes the second measure finite. The statement includes the zero measures, where
the normalising factor is `∞` and the plan is `0`. -/
theorem isCoupling_inv_smul_prod [IsFiniteMeasure μ] (h : μ univ = ν univ) :
    IsCoupling ((μ univ)⁻¹ • μ.prod ν) μ ν := by
  let _ : IsFiniteMeasure ν := ⟨by rw [← h]; exact measure_lt_top μ univ⟩
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    have hν : ν = 0 := Measure.measure_univ_eq_zero.mp (h ▸ h0)
    subst hμ
    subst hν
    exact ⟨by simp, by simp⟩
  · have hinv : (μ univ)⁻¹ * μ univ = 1 := ENNReal.inv_mul_cancel h0 (measure_ne_top μ univ)
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod,
        smul_smul, ← h, hinv, one_smul]
    · rw [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
        smul_smul, hinv, one_smul]

/-- A finite measure and any measure admit a coupling exactly when they have the same total
mass. -/
theorem exists_isCoupling_iff [IsFiniteMeasure μ] :
    (∃ π : Measure (X × Y), IsCoupling π μ ν) ↔ μ univ = ν univ :=
  ⟨fun ⟨_, hπ⟩ ↦ hπ.measure_univ_eq, fun h ↦ ⟨_, isCoupling_inv_smul_prod h⟩⟩

/-- **Complete a partial plan.** A measure whose marginals are dominated by finite measures of
equal mass can be completed to a coupling by adding a coupling of the residual marginals.
The added mass is exactly the missing mass. -/
theorem exists_isCoupling_add_of_le_marginals [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (hfst : π.fst ≤ μ) (hsnd : π.snd ≤ ν) :
    ∃ ρ : Measure (X × Y), IsCoupling ρ (μ - π.fst) (ν - π.snd) ∧
      IsCoupling (π + ρ) μ ν ∧ ρ univ = μ univ - π univ := by
  have : IsFiniteMeasure π.fst := isFiniteMeasure_of_le μ hfst
  have : IsFiniteMeasure ν := ⟨by rw [← hmass]; exact measure_lt_top μ univ⟩
  have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hsnd
  have hres : (μ - π.fst) univ = (ν - π.snd) univ := by
    rw [Measure.sub_apply MeasurableSet.univ hfst,
      Measure.sub_apply MeasurableSet.univ hsnd, Measure.fst_univ, Measure.snd_univ, hmass]
  obtain ⟨ρ, hρ⟩ := exists_isCoupling_iff.2 hres
  refine ⟨ρ, hρ, ?_, ?_⟩
  · have h := (IsCoupling.mk rfl rfl : IsCoupling π π.fst π.snd).add hρ
    rwa [add_comm π.fst, add_comm π.snd, Measure.sub_add_cancel_of_le hfst,
      Measure.sub_add_cancel_of_le hsnd] at h
  · rw [← hρ.measure_univ_left, Measure.sub_apply MeasurableSet.univ hfst, Measure.fst_univ]

/-- Permuting the target coordinates of a joint law of pairs preserves both marginals of the
sum of the coordinate laws. The pairs may be dependent. -/
theorem _root_.MeasureTheory.Measure.isCoupling_sum_map_permute {ι : Type*}
    (κ : Measure (ι → X × Y)) (σ : Equiv.Perm ι) :
    IsCoupling (Measure.sum fun i ↦ κ.map fun w ↦ ((w i).1, (w (σ i)).2))
      (Measure.sum fun i ↦ κ.map (Function.eval i)).fst
      (Measure.sum fun i ↦ κ.map (Function.eval i)).snd := by
  rw [Measure.fst_sum, Measure.snd_sum,
    ← Measure.sum_comp_equiv σ (fun i ↦ (κ.map (Function.eval i)).snd)]
  refine IsCoupling.sum fun i ↦ ?_
  exact isCoupling_map_prodMk_of_aemeasurable
    (measurable_pi_apply i).fst.aemeasurable (measurable_pi_apply (σ i)).snd.aemeasurable
    (Measure.map_map measurable_fst (measurable_pi_apply i)).symm
    (Measure.map_map measurable_snd (measurable_pi_apply (σ i))).symm

/-- Rerouting the targets on a measurable set of tuples preserves the aggregate marginals.
Outside this set the original pairing is retained. -/
theorem _root_.MeasureTheory.Measure.isCoupling_sum_map_restrict_add {ι : Type*}
    (κ : Measure (ι → X × Y)) (σ : Equiv.Perm ι) {s : Set (ι → X × Y)} (hs : MeasurableSet s) :
    IsCoupling
      ((Measure.sum fun i ↦ (κ.restrict s).map fun w ↦ ((w i).1, (w (σ i)).2)) +
        (Measure.sum fun i ↦ (κ.restrict sᶜ).map (Function.eval i)))
      (Measure.sum fun i ↦ κ.map (Function.eval i)).fst
      (Measure.sum fun i ↦ κ.map (Function.eval i)).snd := by
  have hsplit :
      (Measure.sum fun i ↦ (κ.restrict s).map (Function.eval i)) +
        (Measure.sum fun i ↦ (κ.restrict sᶜ).map (Function.eval i)) =
          Measure.sum fun i ↦ κ.map (Function.eval i) := by
    rw [Measure.sum_add_sum]
    simp_rw [← Measure.map_add _ _ (measurable_pi_apply _), Measure.restrict_add_restrict_compl hs]
  let rest := Measure.sum fun i ↦ (κ.restrict sᶜ).map (Function.eval i)
  have hrest : IsCoupling rest rest.fst rest.snd := ⟨rfl, rfl⟩
  have h := ((κ.restrict s).isCoupling_sum_map_permute σ).add hrest
  dsimp only [rest] at h
  rwa [← Measure.fst_add, ← Measure.snd_add, hsplit] at h

/-- Draw independent samples `w i ∼ ρ i` of pairs and pair the source of `w i` with the target of
`w (σ i)`. Summed over `i`, the laws of these permuted pairs have the same two marginals as
`∑ i, ρ i`. -/
theorem isCoupling_sum_map_pi {ι : Type*} [Fintype ι] (ρ : ι → Measure (X × Y))
    [∀ i, IsProbabilityMeasure (ρ i)] (σ : Equiv.Perm ι) :
    IsCoupling (Measure.sum fun i ↦ (Measure.pi ρ).map fun w ↦ ((w i).1, (w (σ i)).2))
      (Measure.sum ρ).fst (Measure.sum ρ).snd := by
  have hmap (i : ι) : (Measure.pi ρ).map (Function.eval i) = ρ i :=
    (measurePreserving_eval ρ i).map_eq
  simpa only [hmap] using (Measure.pi ρ).isCoupling_sum_map_permute σ

section Dirac

/-- A Dirac measure and a probability measure are coupled by the pushforward of the latter
along `y ↦ (x, y)`. -/
@[simp]
theorem isCoupling_map_prodMk (x : X) (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsCoupling (ν.map (Prod.mk x)) (Measure.dirac x) ν := by
  rw [← Measure.dirac_prod (ν := ν) x]
  exact isCoupling_prod (Measure.dirac x) ν

/-- Two Dirac measures are coupled by the Dirac measure at the pair. -/
@[simp]
theorem isCoupling_dirac_dirac (x : X) (y : Y) :
    IsCoupling (Measure.dirac (x, y)) (Measure.dirac x) (Measure.dirac y) := by
  rw [← Measure.dirac_prod_dirac]
  exact isCoupling_prod (Measure.dirac x) (Measure.dirac y)

variable {x : X} {y : Y}

/-- A plan whose source marginal is a Dirac measure is the pushforward of its target marginal
along `y ↦ (x, y)`. Together with `TauCeti.isCoupling_map_prodMk` this says that a Dirac source
has exactly one coupling with each probability target. -/
theorem IsCoupling.eq_map_prodMk (hπ : IsCoupling π (Measure.dirac x) ν) :
    π = ν.map (Prod.mk x) := by
  have := hπ.isProbabilityMeasure_right
  rw [← Measure.dirac_prod]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Set.prod_eq]
  by_cases hxs : x ∈ s
  · rw [Measure.dirac_apply_of_mem hxs, one_mul,
      Measure.measure_inter_eq_of_ae
        (hπ.measurePreserving_fst.quasiMeasurePreserving.ae ((ae_dirac_iff hs).2 hxs)),
      ← Measure.snd_apply ht, hπ.snd_eq]
  · have hs₀ : Measure.dirac x s = 0 := by
      rw [Measure.dirac_apply' x hs, indicator_of_notMem hxs]
    rw [hs₀, zero_mul]
    exact measure_inter_null_of_null_left _
      (by rwa [← hπ.fst_eq, Measure.fst_apply hs] at hs₀)

/-- For a cost function almost everywhere strongly measurable under a coupling with a Dirac
first marginal, the extended Lᵖ cost is the cost of the slice under the second marginal. -/
theorem IsCoupling.eLpNorm_dirac_left {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (hπ : IsCoupling π (Measure.dirac x) ν) {f : X × Y → ε}
    (hf : AEStronglyMeasurable f π) (p : ℝ≥0∞) :
    eLpNorm f p π = eLpNorm (fun y ↦ f (x, y)) p ν := by
  rw [hπ.eq_map_prodMk] at hf ⊢
  exact eLpNorm_map_measure hf measurable_prodMk_left.aemeasurable

/-- Two Dirac measures have exactly one coupling, the Dirac measure at the pair. -/
theorem IsCoupling.eq_dirac (hπ : IsCoupling π (Measure.dirac x) (Measure.dirac y)) :
    π = Measure.dirac (x, y) := by
  rw [hπ.eq_map_prodMk, Measure.map_dirac' measurable_prodMk_left]

end Dirac

/-- Being a coupling, read on bundled probability measures: the two marginal pushforwards are the
prescribed marginals. This is the form in which the coupling condition is a pair of preimages of
points under the marginal maps. -/
@[simp]
theorem isCoupling_toMeasure_iff {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {π : ProbabilityMeasure (X × Y)} :
    IsCoupling π.toMeasure μ.toMeasure ν.toMeasure ↔
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν := by
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff (a := π.map Prod.fst),
    ← ProbabilityMeasure.toMeasure_injective.eq_iff (a := π.map Prod.snd),
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  exact ⟨fun h ↦ ⟨h.fst_eq, h.snd_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Couplings of two probability measures, bundled as a subtype of the probability measures on
the product. The unbundled relation `TauCeti.IsCoupling` is the one to use for raw
measures; this type is the domain over which the probability transport problem is optimised. -/
abbrev Coupling (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : Type _ :=
  {π : ProbabilityMeasure (X × Y) // IsCoupling π.toMeasure μ.toMeasure ν.toMeasure}

namespace Coupling

variable {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}

/-- Two bundled couplings are equal when their underlying measures are equal. -/
@[ext]
theorem ext {π σ : Coupling μ ν} (h : π.val.toMeasure = σ.val.toMeasure) : π = σ :=
  Subtype.ext (ProbabilityMeasure.toMeasure_injective h)

/-- The independent coupling of two probability measures: their product. -/
def prod (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : Coupling μ ν :=
  ⟨μ.prod ν, by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact isCoupling_prod _ _⟩

/-- The underlying probability measure of the independent coupling is the product probability
measure. -/
@[simp]
theorem coe_prod (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (prod μ ν : ProbabilityMeasure (X × Y)) = μ.prod ν :=
  (rfl)

/-- Any two probability measures are coupled, by their product. -/
instance instNonempty : Nonempty (Coupling μ ν) :=
  ⟨prod μ ν⟩

/-- The first marginal of a bundled coupling. -/
def fst (π : Coupling μ ν) : ProbabilityMeasure X :=
  π.val.map Prod.fst

/-- The second marginal of a bundled coupling. -/
def snd (π : Coupling μ ν) : ProbabilityMeasure Y :=
  π.val.map Prod.snd

/-- The underlying measure of the first marginal is the pushforward along the first projection.
This is not a `simp` lemma: `simp` rewrites `π.fst` to `μ` via `fst_eq` instead. -/
theorem coe_fst (π : Coupling μ ν) :
    (π.fst).toMeasure = π.val.toMeasure.map Prod.fst :=
  (rfl)

/-- The underlying measure of the second marginal is the pushforward along the second projection.
This is not a `simp` lemma: `simp` rewrites `π.snd` to `ν` via `snd_eq` instead. -/
theorem coe_snd (π : Coupling μ ν) :
    (π.snd).toMeasure = π.val.toMeasure.map Prod.snd :=
  (rfl)

/-- The first marginal of a bundled coupling is its prescribed source. -/
@[simp]
theorem fst_eq (π : Coupling μ ν) : π.fst = μ :=
  ProbabilityMeasure.toMeasure_injective <| by
    rw [fst, ProbabilityMeasure.toMeasure_map]
    exact π.property.fst_eq

/-- The second marginal of a bundled coupling is its prescribed target. -/
@[simp]
theorem snd_eq (π : Coupling μ ν) : π.snd = ν :=
  ProbabilityMeasure.toMeasure_injective <| by
    rw [snd, ProbabilityMeasure.toMeasure_map]
    exact π.property.snd_eq

/-- Exchanging the two coordinates of a bundled coupling. -/
def swap (π : Coupling μ ν) : Coupling ν μ :=
  ⟨π.val.map Prod.swap, by
    rw [ProbabilityMeasure.toMeasure_map]
    exact π.property.swap⟩

/-- The underlying probability measure of the exchanged coupling is the pushforward along the
coordinate swap. -/
@[simp]
theorem coe_swap (π : Coupling μ ν) :
    (π.swap : ProbabilityMeasure (Y × X)) = π.val.map Prod.swap :=
  (rfl)

/-- Exchanging the coordinates twice is the identity. -/
@[simp]
theorem swap_swap (π : Coupling μ ν) : π.swap.swap = π := by
  apply ext
  simp only [coe_swap, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- Exchanging the coordinates of the independent coupling gives the independent coupling of the
exchanged pair. -/
@[simp]
theorem swap_prod (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (prod μ ν).swap = prod ν μ := by
  apply ext
  simp only [coe_swap, ProbabilityMeasure.toMeasure_map, coe_prod,
    ProbabilityMeasure.toMeasure_prod, Measure.prod_swap]

end Coupling

end TauCeti
