/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.MeasureTheory.Measure.Module
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Graph plans: the transport plan induced by a transport map

A *transport map* from `μ` to `ν` is a map `T : X → Y` that pushes `μ` forward to `ν`. Mathlib
already has the predicate for this, `ProbabilityTheory.HasLaw T ν μ`, which asks for
`μ`-almost-everywhere measurability of `T` together with `μ.map T = ν`; this file adds no second
predicate. What it adds is the optimal-transport interface around it: the *graph plan*
`TauCeti.graphPlan T μ`, the pushforward of `μ` along `x ↦ (x, T x)`, which is the transport
plan that moves all the mass sitting at `x` to the single point `T x`.

Two facts organise the file. First, `TauCeti.isCoupling_graphPlan_iff`: for an
almost-everywhere measurable `T`, the graph plan couples `μ` and `ν` exactly when `T` is a
transport map from `μ` to `ν`. This is the passage from the Monge problem to the Kantorovich
problem, whose effect on values is the change of variables `TauCeti.lintegral_graphPlan`; the
resulting inequality of transport costs belongs to the cost theory and is stated in
`TauCeti/MeasureTheory/OptimalTransport/Cost/Basic.lean`. Second, `TauCeti.eq_graphPlan_iff`: a plan
is a graph plan exactly when it is *deterministic*, that is, concentrated on the graph of `T`.
With `TauCeti.graphPlan_eq_graphPlan_iff`, which says that the map is determined `μ`-almost
everywhere by its graph plan, this makes the graph construction a bijection between transport
maps modulo `μ`-a.e. equality and deterministic plans.

Nothing here needs a topology, a metric or a normalisation, and the two factors are arbitrary
measurable spaces. The determinism statements do ask that the diagonal of `Y × Y` be
measurable, `MeasurableEq Y`, because "`π` is carried by the graph of `T`" is otherwise not a
statement about a measurable set. That hypothesis holds for every standard Borel space, every
second-countable Hausdorff space with measurable open sets and every countable measurable space
with measurable singletons.

## Main definitions

* `TauCeti.graphPlan T μ` — the graph plan, or Monge plan, of `T`: the pushforward of `μ` along
  `x ↦ (x, T x)`;
* `TauCeti.Coupling.graph` — the graph plan of a transport map between two probability
  measures, bundled as an element of `TauCeti.Coupling`; `TauCeti.Coupling.coe_graph` identifies
  its underlying probability measure with the bundled pushforward
  `MeasureTheory.ProbabilityMeasure.map` along `x ↦ (x, T x)`, which
  `TauCeti.toMeasure_map_prodMk_self` identifies with the graph plan.

## Main statements

* `TauCeti.fst_graphPlan` and `TauCeti.snd_graphPlan` — when `T` is `μ`-a.e. measurable, the two
  marginals of its graph plan are `μ` and `μ.map T`;
* `TauCeti.isCoupling_graphPlan_iff` — the graph plan of an a.e. measurable `T` couples `μ` and
  `ν` exactly when `ProbabilityTheory.HasLaw T ν μ`;
* `TauCeti.lintegral_graphPlan` — the change of variables
  `∫⁻ z, c z ∂graphPlan T μ = ∫⁻ x, c (x, T x) ∂μ`, which feeds the Monge-to-Kantorovich
  inequality `TauCeti.transportCost_le_lintegral_of_hasLaw` in
  `TauCeti/MeasureTheory/OptimalTransport/Cost/Basic.lean`, and its Bochner version
  `TauCeti.integral_graphPlan`, together with its almost-everywhere counterpart
  `TauCeti.ae_graphPlan_iff`;
* `TauCeti.eq_graphPlan_iff` — a plan is the graph plan of `T` exactly when it is concentrated
  on the graph of `T`, with `TauCeti.graphPlan_eq_graphPlan_iff` the uniqueness of the map that
  induces a given deterministic plan;
* `TauCeti.eq_graphPlan_of_absolutelyContinuous` — a plan absolutely continuous with respect to
  the graph plan of `T` is itself a graph plan of `T`;
* `TauCeti.isCoupling_smul_graphPlan_add_graphPlan` — the average of two graph plans over `μ`
  couples `μ` and the average of the two pushforwards;
* `TauCeti.smul_graphPlan_add_graphPlan_ne_graphPlan` — the average of the graph plans of two maps
  that differ on a set of positive measure is not a graph plan;
* `TauCeti.comp_ae_eq_id_of_map_swap_graphPlan_eq` — when the coordinate swap of the graph plan
  of `T` is the graph plan of `R`, the maps are two-sided inverses almost everywhere;
* `TauCeti.ae_eq_comp_of_map_prodMk_eq_graphPlan` — a pair `(U, t)` of random variables whose
  joint law is the graph plan of `S` satisfies `t = S ∘ U` almost everywhere, with
  `TauCeti.ae_eq_comp_of_map_swap_map_prodMk_eq_graphPlan` its form for the law of `(t, U)`;
* `TauCeti.eq_dirac_of_hasLaw_dirac` — a transport map out of a Dirac measure forces the target
  to be a Dirac measure, so the unique plan out of an atom is deterministic only in that case.

## Implementation notes

`TauCeti.graphPlan` records the map in the *second* coordinate, matching the plan-first
convention of `TauCeti.IsCoupling π μ ν`, in which the source is the first factor. The opposite
convention is available as `TauCeti.map_swap_graphPlan`, which identifies the coordinate swap
of a graph plan with the pushforward along `x ↦ (T x, x)`.

Measurability hypotheses are `AEMeasurable` rather than `Measurable` throughout, because that
is what `ProbabilityTheory.HasLaw` supplies and what the pushforward really uses. Both marginal
formulas need `T` to be a.e. measurable: `Measure.map` sends a function that is not a.e.
measurable to a junk Dirac mass, which neither marginal formula survives.

This module needs nothing from the transport cost, so it sits below it: the Monge-to-Kantorovich
relaxation inequality, which the change of variables here supplies, is stated
with the cost itself in `TauCeti/MeasureTheory/OptimalTransport/Cost/Basic.lean`.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, 2009, Chapter 1: a coupling is
  called deterministic when it is of the form `(id, T)_# μ`, and the discussion following
  Definition 1.2 records that this happens exactly when the coupling is concentrated on the
  graph of a map.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, 2003,
  §1.1.1, where the Monge problem is relaxed to the Kantorovich problem precisely by sending a
  transport map to its graph plan.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {T S : X → Y} {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)} {c : X × Y → ℝ≥0∞}

/-- The **graph plan**, or Monge plan, of a map `T : X → Y` and a measure `μ` on `X`: the
pushforward of `μ` along `x ↦ (x, T x)`. It is the transport plan that sends all the mass at
`x` to the single point `T x`; `TauCeti.isCoupling_graphPlan_iff` says that it couples `μ` and
`ν` exactly when `T` pushes `μ` forward to `ν`. -/
def graphPlan (T : X → Y) (μ : Measure X) : Measure (X × Y) :=
  μ.map fun x ↦ (x, T x)

/-- The graph plan is the pushforward along the graph map. The definition's body is not exposed,
so this is the lemma downstream modules should rewrite with. -/
theorem graphPlan_def (T : X → Y) (μ : Measure X) :
    graphPlan T μ = μ.map fun x ↦ (x, T x) := (rfl)

/-- A graph plan over an s-finite measure is s-finite, with no measurability assumption on
the map. -/
instance [SFinite μ] : SFinite (graphPlan T μ) := by
  rw [graphPlan_def]
  infer_instance

/-- A graph plan over a finite measure is finite, with no measurability assumption on the
map. -/
instance [IsFiniteMeasure μ] : IsFiniteMeasure (graphPlan T μ) := by
  rw [graphPlan_def]
  infer_instance

/-- A graph plan over a probability measure is a probability measure, with no measurability
assumption on the map, as for Mathlib's totalized pushforward. -/
instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (graphPlan T μ) := by
  rw [graphPlan_def]
  infer_instance

/-- The graph map `x ↦ (x, T x)` is a.e. measurable as soon as `T` is. -/
theorem aemeasurable_prodMk_self (hT : AEMeasurable T μ) :
    AEMeasurable (fun x ↦ (x, T x)) μ :=
  aemeasurable_id.prodMk hT

/-- The graph plan of a measurable set is the mass of the set of points whose graph point lies
in it. -/
theorem graphPlan_apply (hT : AEMeasurable T μ) {s : Set (X × Y)} (hs : MeasurableSet s) :
    graphPlan T μ s = μ {x | (x, T x) ∈ s} :=
  Measure.map_apply_of_aemeasurable (aemeasurable_prodMk_self hT) hs

/-- The graph plan of a measurable rectangle is the mass of the part of its base that `T` maps
into its height. -/
theorem graphPlan_prod (hT : AEMeasurable T μ) {s : Set X} {t : Set Y}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    graphPlan T μ (s ×ˢ t) = μ (s ∩ T ⁻¹' t) :=
  graphPlan_apply hT (hs.prod ht)

/-- The graph plan over the zero measure is the zero measure. -/
@[simp]
theorem graphPlan_zero (T : X → Y) : graphPlan T (0 : Measure X) = 0 := by
  rw [graphPlan_def]
  exact Measure.map_zero _

/-- The second marginal of the graph plan of an a.e. measurable `T` is the pushforward of `μ`
along `T`. -/
@[simp]
theorem snd_graphPlan (hT : AEMeasurable T μ) : (graphPlan T μ).snd = μ.map T :=
  Measure.snd_map_prodMk₀ aemeasurable_id hT

/-- The first marginal of the graph plan of an a.e. measurable `T` is `μ`. -/
@[simp]
theorem fst_graphPlan (hT : AEMeasurable T μ) : (graphPlan T μ).fst = μ :=
  (Measure.fst_map_prodMk₀ aemeasurable_id hT).trans Measure.map_id

/-- A graph plan over a measure finite on compact sets is finite on compact sets, with no
measurability assumption on the map. -/
instance [TopologicalSpace X] [TopologicalSpace Y] [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (graphPlan T μ) := by
  by_cases hT : AEMeasurable T μ
  · have : IsFiniteMeasureOnCompacts ((graphPlan T μ).map Prod.fst) := by
      -- `Measure.fst` is by definition the pushforward along `Prod.fst`.
      rw [← Measure.fst, fst_graphPlan hT]
      infer_instance
    exact Measure.isFiniteMeasureOnCompacts_of_map _ continuous_fst measurable_fst.aemeasurable
  · -- The pushforward along a map that is not a.e. measurable is a point mass.
    have hT' : ¬AEMeasurable (fun x ↦ (x, T x)) μ := fun h ↦ hT h.snd
    have hμ : μ ≠ 0 := by
      rintro rfl
      exact hT aemeasurable_zero_measure
    rw [graphPlan_def, Measure.map_of_not_aemeasurable_of_ne_zero hT' hμ]
    infer_instance

/-- The graph plan of an a.e. measurable `T` couples `μ` and the pushforward `μ.map T`. -/
theorem isCoupling_graphPlan_map (hT : AEMeasurable T μ) :
    IsCoupling (graphPlan T μ) μ (μ.map T) :=
  ⟨fst_graphPlan hT, snd_graphPlan hT⟩

/-- **From the Monge problem to the Kantorovich problem**: the graph plan of a transport map
from `μ` to `ν` is a coupling of `μ` and `ν`. -/
theorem isCoupling_graphPlan (hT : HasLaw T ν μ) : IsCoupling (graphPlan T μ) μ ν :=
  hT.map_eq ▸ isCoupling_graphPlan_map hT.aemeasurable

/-- The graph plan of an a.e. measurable map couples `μ` and `ν` exactly when the map is a
transport map from `μ` to `ν`. The Monge problem is therefore the Kantorovich problem
restricted to the graph plans. -/
theorem isCoupling_graphPlan_iff (hT : AEMeasurable T μ) :
    IsCoupling (graphPlan T μ) μ ν ↔ HasLaw T ν μ :=
  ⟨fun h ↦ ⟨hT, by rw [← snd_graphPlan hT, h.snd_eq]⟩, isCoupling_graphPlan⟩

/-- A map transports `μ` to `ν` exactly when its graph plan has second marginal `ν`. -/
theorem hasLaw_iff_snd_graphPlan_eq (hT : AEMeasurable T μ) :
    HasLaw T ν μ ↔ (graphPlan T μ).snd = ν := by
  rw [snd_graphPlan hT]
  exact ⟨fun h ↦ h.map_eq, fun h ↦ ⟨hT, h⟩⟩

/-- The second marginal of the graph plan of a transport map is its target. -/
theorem snd_graphPlan_of_hasLaw (hT : HasLaw T ν μ) : (graphPlan T μ).snd = ν := by
  rw [snd_graphPlan hT.aemeasurable, hT.map_eq]

/-- Chaining two transport maps chains the targets of their graph plans. -/
theorem snd_graphPlan_comp {R : Y → Z} {ρ : Measure Z} (hR : HasLaw R ρ ν)
    (hT : HasLaw T ν μ) : (graphPlan (R ∘ T) μ).snd = ρ :=
  snd_graphPlan_of_hasLaw (hR.comp hT)

/-- The second marginal of the graph plan of a measure-preserving map is its target. -/
theorem snd_graphPlan_of_measurePreserving (hT : MeasurePreserving T μ ν) :
    (graphPlan T μ).snd = ν :=
  snd_graphPlan_of_hasLaw hT.hasLaw

/-- The second marginal of the graph plan of the identity is the original measure. -/
theorem snd_graphPlan_id (μ : Measure X) : (graphPlan (id : X → X) μ).snd = μ :=
  snd_graphPlan_of_hasLaw HasLaw.id

/-- The identity is a transport map from `μ` to itself, so its graph plan — the diagonal plan,
carried by the diagonal of `X × X` — couples `μ` with itself. -/
theorem isCoupling_graphPlan_id (μ : Measure X) : IsCoupling (graphPlan id μ) μ μ :=
  isCoupling_graphPlan (MeasurePreserving.id μ).hasLaw

/-- A measurable equivalence is a transport map from `μ` to `μ.map e`. -/
theorem isCoupling_graphPlan_measurableEquiv (e : X ≃ᵐ Y) (μ : Measure X) :
    IsCoupling (graphPlan e μ) μ (μ.map e) :=
  isCoupling_graphPlan_map e.measurable.aemeasurable

/-- A function of the first coordinate is a.e. measurable for a graph plan as soon as it is
a.e. measurable for the source measure. -/
theorem aemeasurable_comp_fst_graphPlan (hT : AEMeasurable T μ) (hS : AEMeasurable S μ) :
    AEMeasurable (fun z : X × Y ↦ S z.1) (graphPlan T μ) := by
  have hfst : (graphPlan T μ).map Prod.fst = μ := fst_graphPlan hT
  exact AEMeasurable.comp_aemeasurable' (by rw [hfst]; exact hS) measurable_fst.aemeasurable

/-- Two maps that agree `μ`-almost everywhere have the same graph plan. -/
theorem graphPlan_congr (h : T =ᵐ[μ] S) : graphPlan T μ = graphPlan S μ :=
  Measure.map_congr <| h.mono fun _ hx ↦ Prod.ext rfl hx

section Functoriality

/-- Taking the graph plan of a fixed map is additive in the source measure. -/
@[simp]
theorem graphPlan_add {μ₁ μ₂ : Measure X} (hT₁ : AEMeasurable T μ₁)
    (hT₂ : AEMeasurable T μ₂) :
    graphPlan T (μ₁ + μ₂) = graphPlan T μ₁ + graphPlan T μ₂ :=
  AEMeasurable.map_add₀ (aemeasurable_prodMk_self hT₁) (aemeasurable_prodMk_self hT₂)

/-- Taking the graph plan of a fixed map commutes with rescaling the source measure. -/
@[simp]
theorem graphPlan_smul (c : ℝ≥0∞) {μ : Measure X} (hT : AEMeasurable T μ) :
    graphPlan T (c • μ) = c • graphPlan T μ :=
  Measure.map_smul c (aemeasurable_prodMk_self hT)

/-- Restricting a graph plan to the pairs with first coordinate in a measurable set restricts its
source measure to that set. -/
theorem restrict_graphPlan (hT : AEMeasurable T μ) {s : Set X} (hs : MeasurableSet s) :
    (graphPlan T μ).restrict (Prod.fst ⁻¹' s) = graphPlan T (μ.restrict s) :=
  Measure.restrict_map_of_aemeasurable (aemeasurable_prodMk_self hT) (measurable_fst hs)

/-- Exchanging the coordinates of a graph plan gives the pushforward of `μ` along
`x ↦ (T x, x)`, the graph plan for the opposite convention. -/
theorem map_swap_graphPlan (hT : AEMeasurable T μ) :
    (graphPlan T μ).map Prod.swap = μ.map fun x ↦ (T x, x) := by
  rw [graphPlan_def, AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
    (aemeasurable_prodMk_self hT)]
  rfl

/-- Postcomposing a transport map with a map that is a.e. measurable for the transported measure
pushes its graph plan forward in the second coordinate. Together with
`ProbabilityTheory.HasLaw.comp` this is how transport maps compose. -/
theorem map_prodMap_id_graphPlan {R : Y → Z} (hR : AEMeasurable R (μ.map T))
    (hT : AEMeasurable T μ) :
    (graphPlan T μ).map (Prod.map id R) = graphPlan (R ∘ T) μ := by
  have hsnd : (graphPlan T μ).map Prod.snd = μ.map T := snd_graphPlan hT
  have hR' : AEMeasurable (Prod.map id R) (graphPlan T μ) :=
    measurable_fst.aemeasurable.prodMk
      (AEMeasurable.comp_aemeasurable' (by rw [hsnd]; exact hR) measurable_snd.aemeasurable)
  rw [graphPlan_def, AEMeasurable.map_map_of_aemeasurable hR' (aemeasurable_prodMk_self hT)]
  rfl

/-- Pushing the graph plan of `T` forward along `f` is pushing `μ` forward along
`x ↦ f (x, T x)`. -/
theorem map_graphPlan (hT : AEMeasurable T μ) {f : X × Y → Z}
    (hf : AEMeasurable f (graphPlan T μ)) :
    (graphPlan T μ).map f = μ.map fun x ↦ f (x, T x) := by
  rw [graphPlan_def] at hf ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hf (aemeasurable_prodMk_self hT)]
  rfl

/-- Reparametrizing the source measure pushes the graph plan through the first coordinate. -/
theorem graphPlan_map {f : Z → X} {μ : Measure Z} (hf : AEMeasurable f μ)
    (hT : AEMeasurable T (μ.map f)) :
    graphPlan T (μ.map f) = (graphPlan (T ∘ f) μ).map (Prod.map f id) := by
  have hTf : AEMeasurable (T ∘ f) μ := hT.comp_aemeasurable hf
  have hf' : AEMeasurable f (graphPlan (T ∘ f) μ).fst := by rwa [fst_graphPlan hTf]
  have hmap : AEMeasurable (Prod.map f (id : Y → Y)) (μ.map fun z ↦ (z, (T ∘ f) z)) :=
    (hf'.comp_aemeasurable' measurable_fst.aemeasurable).prodMk measurable_snd.aemeasurable
  simp only [graphPlan_def]
  rw [AEMeasurable.map_map_of_aemeasurable
    (aemeasurable_prodMk_self hT) hf,
    AEMeasurable.map_map_of_aemeasurable hmap (aemeasurable_prodMk_self hTf)]
  rfl

/-- A measurable equivalence and its inverse have graph plans exchanged by coordinate swap. -/
theorem map_swap_graphPlan_symm (e : X ≃ᵐ Y) (μ : Measure X) :
    (graphPlan e μ).map Prod.swap = graphPlan e.symm (μ.map e) := by
  rw [map_swap_graphPlan e.measurable.aemeasurable, graphPlan_def,
    Measure.map_map (g := fun x : Y ↦ (x, e.symm x))
      (measurable_id.prodMk e.symm.measurable) e.measurable]
  simp [Function.comp_def]

end Functoriality

section ChangeOfVariables

/-- **Change of variables along a graph plan**: integrating a cost against the graph plan of `T`
is integrating the cost of moving `x` to `T x`. -/
theorem lintegral_graphPlan (hT : AEMeasurable T μ) (hc : AEMeasurable c (graphPlan T μ)) :
    ∫⁻ z, c z ∂graphPlan T μ = ∫⁻ x, c (x, T x) ∂μ :=
  lintegral_map' hc (aemeasurable_prodMk_self hT)

/-- **Change of variables along a graph plan**, Bochner version: integrating a vector-valued
function against the graph plan of `T` is integrating its values at the graph points. -/
theorem integral_graphPlan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X × Y → E}
    (hT : AEMeasurable T μ) (hf : AEStronglyMeasurable f (graphPlan T μ)) :
    ∫ z, f z ∂graphPlan T μ = ∫ x, f (x, T x) ∂μ :=
  integral_map (aemeasurable_prodMk_self hT) hf

/-- A property holding almost everywhere for the graph plan of `T` holds at the graph points
`(x, T x)` for `μ`-almost every `x`. -/
theorem ae_of_ae_graphPlan (hT : AEMeasurable T μ) {P : X × Y → Prop}
    (h : ∀ᵐ z ∂graphPlan T μ, P z) : ∀ᵐ x ∂μ, P (x, T x) :=
  ae_of_ae_map (aemeasurable_prodMk_self hT) h

/-- A measurable property holds almost everywhere for the graph plan of `T` exactly when it
holds at the graph points `(x, T x)` for `μ`-almost every `x`. -/
theorem ae_graphPlan_iff (hT : AEMeasurable T μ) {P : X × Y → Prop}
    (hP : MeasurableSet {z | P z}) :
    (∀ᵐ z ∂graphPlan T μ, P z) ↔ ∀ᵐ x ∂μ, P (x, T x) :=
  ae_map_iff (aemeasurable_prodMk_self hT) hP

end ChangeOfVariables

section Determinism

variable [MeasurableEq Y]

/-- The mass a graph plan of `T` gives to the complement of the graph of `S` is the mass of the
set where `T` and `S` differ. -/
theorem graphPlan_apply_compl_graph (hT : AEMeasurable T μ) (hS : AEMeasurable S μ) :
    graphPlan T μ {z : X × Y | ¬ z.2 = S z.1} = μ {x | ¬ T x = S x} := by
  have h : NullMeasurableSet {z : X × Y | ¬ z.2 = S z.1} (graphPlan T μ) :=
    (nullMeasurableSet_eq_fun measurable_snd.aemeasurable
      (aemeasurable_comp_fst_graphPlan hT hS)).compl
  calc graphPlan T μ {z : X × Y | ¬ z.2 = S z.1}
      = μ ((fun x ↦ (x, T x)) ⁻¹' {z : X × Y | ¬ z.2 = S z.1}) :=
        Measure.map_apply₀ (aemeasurable_prodMk_self hT) h
    _ = μ {x | ¬ T x = S x} := rfl

/-- A graph plan of `T` is carried by the graph of `S` exactly when `S` agrees with `T`
almost everywhere. -/
theorem ae_snd_eq_graphPlan_iff (hT : AEMeasurable T μ) :
    (∀ᵐ z ∂graphPlan T μ, z.2 = S z.1) ↔ T =ᵐ[μ] S := by
  refine ⟨fun h ↦ ae_of_ae_map (aemeasurable_prodMk_self hT) h, fun h ↦ ?_⟩
  have hS : AEMeasurable S μ := hT.congr h
  have h₁ : (∀ᵐ z ∂graphPlan T μ, z.2 = S z.1) ↔
      graphPlan T μ {z : X × Y | ¬ z.2 = S z.1} = 0 := ae_iff
  have h₂ : (∀ᵐ x ∂μ, T x = S x) ↔ μ {x | ¬ T x = S x} = 0 := ae_iff
  rw [h₁, graphPlan_apply_compl_graph hT hS, ← h₂]
  exact h

/-- A graph plan is carried by the graph of its map: almost every point of `graphPlan T μ` has
second coordinate the value of `T` at its first. -/
theorem ae_snd_eq_graphPlan (hT : AEMeasurable T μ) :
    ∀ᵐ z ∂graphPlan T μ, z.2 = T z.1 :=
  (ae_snd_eq_graphPlan_iff hT).2 (Filter.EventuallyEq.refl _ _)

omit [MeasurableEq Y] in
/-- A plan carried by the graph of `T` is the graph plan of `T` over its own first marginal.
This direction needs no hypothesis on `Y`. -/
theorem eq_graphPlan_of_ae_snd_eq (hT : AEMeasurable T π.fst) (h : ∀ᵐ z ∂π, z.2 = T z.1) :
    π = graphPlan T π.fst := by
  have hfst : π.map Prod.fst = π.fst := (rfl)
  have haem : AEMeasurable (fun x ↦ (x, T x)) (π.map Prod.fst) := by
    rw [hfst]; exact aemeasurable_prodMk_self hT
  have hmap : (π.map Prod.fst).map (fun x ↦ (x, T x)) = π.map fun z : X × Y ↦ (z.1, T z.1) :=
    AEMeasurable.map_map_of_aemeasurable haem measurable_fst.aemeasurable
  have hid : π = π.map fun z : X × Y ↦ (z.1, T z.1) := by
    conv_lhs => rw [← Measure.map_id' (μ := π)]
    exact Measure.map_congr <| h.mono fun z hz ↦ Prod.ext rfl hz
  calc π = π.map fun z : X × Y ↦ (z.1, T z.1) := hid
    _ = (π.map Prod.fst).map (fun x ↦ (x, T x)) := hmap.symm
    _ = graphPlan T π.fst := (rfl)

/-- **A plan is deterministic exactly when it is a graph plan**: a plan is the graph plan of `T`
over its own first marginal if and only if it is concentrated on the graph of `T`. -/
theorem eq_graphPlan_iff (hT : AEMeasurable T π.fst) :
    π = graphPlan T π.fst ↔ ∀ᵐ z ∂π, z.2 = T z.1 :=
  ⟨fun h ↦ h ▸ ae_snd_eq_graphPlan hT, eq_graphPlan_of_ae_snd_eq hT⟩

/-- **The map of a deterministic plan is unique**: two a.e. measurable maps have the same graph
plan exactly when they agree `μ`-almost everywhere. -/
theorem graphPlan_eq_graphPlan_iff (hT : AEMeasurable T μ) (hS : AEMeasurable S μ) :
    graphPlan T μ = graphPlan S μ ↔ T =ᵐ[μ] S :=
  ⟨fun h ↦ (ae_snd_eq_graphPlan_iff hT).1 (h ▸ ae_snd_eq_graphPlan hS), graphPlan_congr⟩

/-- **A plan dominated by a graph plan is a graph plan of the same map.** If `π` is absolutely
continuous with respect to the graph plan of `T` over `μ`, then `π` is carried by the graph of `T`,
so it is the graph plan of `T` over its own first marginal. -/
theorem eq_graphPlan_of_absolutelyContinuous (hT : AEMeasurable T μ)
    (h : π ≪ graphPlan T μ) : π = graphPlan T π.fst := by
  -- `Measure.fst` is by definition the pushforward along `Prod.fst`.
  have hfst : π.fst ≪ (graphPlan T μ).fst := h.map measurable_fst
  rw [fst_graphPlan hT] at hfst
  exact eq_graphPlan_of_ae_snd_eq (hT.mono_ac hfst) (h.ae_le (ae_snd_eq_graphPlan hT))

omit [MeasurableEq Y] in
/-- The average of the graph plans of two a.e. measurable maps couples `μ` and the average of the
two pushforwards of `μ`. -/
theorem isCoupling_smul_graphPlan_add_graphPlan {T₁ T₂ : X → Y} (hT₁ : AEMeasurable T₁ μ)
    (hT₂ : AEMeasurable T₂ μ) :
    IsCoupling ((2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ)) μ
      ((2⁻¹ : ℝ≥0∞) • (μ.map T₁ + μ.map T₂)) := by
  have h := ((isCoupling_graphPlan_map hT₁).add (isCoupling_graphPlan_map hT₂)).smul
    (2⁻¹ : ℝ≥0∞)
  rwa [← two_smul ℝ≥0∞ μ, smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_smul] at h

/-- **An average of two distinct graph plans is no graph plan.** If two a.e. measurable maps differ
on a set of positive `μ`-measure, the average of their graph plans over `μ` is the graph plan of no
map. -/
theorem smul_graphPlan_add_graphPlan_ne_graphPlan [MeasurableSingletonClass X] {T₁ T₂ : X → Y}
    (hT₁ : AEMeasurable T₁ μ) (hT₂ : AEMeasurable T₂ μ) {A : Set X} (hA : μ A ≠ 0)
    (hne : ∀ x ∈ A, T₁ x ≠ T₂ x) (T : X → Y) :
    (2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ) ≠ graphPlan T μ := by
  intro hT
  have hfst : ((2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ)).fst = μ :=
    (isCoupling_smul_graphPlan_add_graphPlan hT₁ hT₂).fst_eq
  have hTm : AEMeasurable T μ := by
    -- Otherwise the graph plan, hence `μ`, is a Dirac mass, for which every map is almost
    -- everywhere measurable.
    by_contra h
    have hμ0 : μ ≠ 0 := fun h0 => hA (by simp [h0])
    have hπd := hT.trans (graphPlan_def T μ)
    rw [Measure.map_of_not_aemeasurable_of_ne_zero
      (fun h' : AEMeasurable (fun x => (x, T x)) μ => h (measurable_snd.comp_aemeasurable h'))
      hμ0] at hπd
    rw [← hfst, hπd, Measure.fst, Measure.map_dirac' measurable_fst] at h
    exact h aemeasurable_dirac
  -- Both graph plans are carried by the graph of `T`, so `T₁ = T = T₂` almost everywhere.
  have hae := hT ▸ ae_snd_eq_graphPlan hTm
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top),
    ae_add_measure_iff] at hae
  have h₁₂ : T₁ =ᵐ[μ] T₂ :=
    ((ae_snd_eq_graphPlan_iff hT₁).1 hae.1).trans ((ae_snd_eq_graphPlan_iff hT₂).1 hae.2).symm
  exact hA (measure_mono_null (fun x hx => hne x hx) (ae_iff.1 h₁₂))

/-- **Inverse graph plans come from inverse maps.** If exchanging the coordinates of the graph
plan of `T : X → Y` over `μ` gives the graph plan of `R : Y → X` over `ν`, then `R ∘ T = id`
`μ`-almost everywhere and `T ∘ R = id` `ν`-almost everywhere. -/
theorem comp_ae_eq_id_of_map_swap_graphPlan_eq [MeasurableEq X] {R : Y → X} {ν : Measure Y}
    (hT : AEMeasurable T μ) (hR : AEMeasurable R ν)
    (h : (graphPlan T μ).map Prod.swap = graphPlan R ν) :
    R ∘ T =ᵐ[μ] id ∧ T ∘ R =ᵐ[ν] id := by
  constructor
  · -- `R` is a left inverse: read the graph of `R` back along the exchange and the graph of `T`.
    have h₁ : ∀ᵐ w ∂(graphPlan T μ).map Prod.swap, w.2 = R w.1 := by
      rw [h]
      exact ae_snd_eq_graphPlan hR
    filter_upwards [ae_of_ae_graphPlan hT (ae_of_ae_map measurable_swap.aemeasurable h₁)]
      with x hx
    simpa using hx.symm
  · -- `R` is a right inverse: push the graph of `T` forward along the exchange, which is a
    -- measurable equivalence, then read it back along the graph of `R`.
    have h₁ : ∀ᵐ w ∂(graphPlan T μ).map Prod.swap, w.1 = T w.2 :=
      (MeasurableEquiv.map_ae MeasurableEquiv.prodComm (graphPlan T μ)).ge
        (ae_snd_eq_graphPlan hT)
    rw [h] at h₁
    filter_upwards [ae_of_ae_graphPlan hR h₁] with y hy
    simpa using hy.symm

/-- **A pair of random variables with a graph plan as joint law is a graph.** If the joint law of
`(U, t)` under `m` is the graph plan of `S` over `μ`, then `t = S ∘ U` holds `m`-almost
everywhere. -/
theorem ae_eq_comp_of_map_prodMk_eq_graphPlan {α : Type*} [MeasurableSpace α] {m : Measure α}
    {U : α → X} {t : α → Y} (hS : AEMeasurable S μ) (hU : AEMeasurable U m)
    (ht : AEMeasurable t m) (heq : m.map (fun ω ↦ (U ω, t ω)) = graphPlan S μ) :
    t =ᵐ[m] S ∘ U := by
  have hae := ae_snd_eq_graphPlan hS
  rw [← heq] at hae
  exact ae_of_ae_map (hU.prodMk ht) hae

/-- The form of `TauCeti.ae_eq_comp_of_map_prodMk_eq_graphPlan` for the joint law of `(t, U)`: if
exchanging its coordinates gives the graph plan of `S` over `μ`, then `t = S ∘ U` holds
`m`-almost everywhere. -/
theorem ae_eq_comp_of_map_swap_map_prodMk_eq_graphPlan {α : Type*} [MeasurableSpace α]
    {m : Measure α} {U : α → X} {t : α → Y} (hS : AEMeasurable S μ) (ht : AEMeasurable t m)
    (hU : AEMeasurable U m) (heq : (m.map fun ω ↦ (t ω, U ω)).map Prod.swap = graphPlan S μ) :
    t =ᵐ[m] S ∘ U := by
  refine ae_eq_comp_of_map_prodMk_eq_graphPlan hS hU ht ?_
  rw [← heq, AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (ht.prodMk hU)]
  rfl

end Determinism

section Dirac

/-- A transport map out of a Dirac measure forces the target to be the Dirac measure at its
value. So the unique coupling of `Measure.dirac x` with a non-Dirac probability measure `ν`,
namely the pushforward of `ν` along `y ↦ (x, y)`, is not a graph plan: the Monge problem out of
an atom is infeasible unless the target is an atom too. -/
theorem eq_dirac_of_hasLaw_dirac {x : X} (h : HasLaw T ν (Measure.dirac x)) :
    ν = Measure.dirac (T x) := by
  rw [← h.map_eq, Measure.map_dirac_of_aemeasurable h.aemeasurable]

/-- The graph plan of an a.e. measurable map at a Dirac measure is the Dirac measure at the
graph point. -/
@[simp]
theorem graphPlan_dirac {x : X} (hT : AEMeasurable T (Measure.dirac x)) :
    graphPlan T (Measure.dirac x) = Measure.dirac (x, T x) :=
  Measure.map_dirac_of_aemeasurable (aemeasurable_prodMk_self hT)

end Dirac

/-- The bundled pushforward of a probability measure along the graph map `x ↦ (x, T x)` is the
graph plan of `T`. -/
theorem toMeasure_map_prodMk_self (T : X → Y) (μ : ProbabilityMeasure X) :
    ((μ.map fun x ↦ (x, T x) : ProbabilityMeasure (X × Y)) : Measure (X × Y)) = graphPlan T μ := by
  rw [ProbabilityMeasure.toMeasure_map, graphPlan_def]

namespace Coupling

variable {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}

/-- The graph plan of a transport map between two probability measures, bundled as an element of
`TauCeti.Coupling`. -/
def graph (hT : HasLaw T ν.toMeasure μ.toMeasure) : Coupling μ ν :=
  ⟨μ.map (fun x ↦ (x, T x)), by
    rw [toMeasure_map_prodMk_self]
    exact isCoupling_graphPlan hT⟩

/-- The underlying probability measure of a bundled graph plan is the pushforward of `μ` along
the graph map `x ↦ (x, T x)`. -/
@[simp]
theorem coe_graph (hT : HasLaw T ν.toMeasure μ.toMeasure) :
    (graph hT : ProbabilityMeasure (X × Y)) = μ.map fun x ↦ (x, T x) :=
  (rfl)

end Coupling

end TauCeti
