/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.MappingSpace.Based
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

/-!
# Measurable evaluations of continuous maps

Evaluations on a dense subset generate the Borel sigma algebra of continuous maps
when the domain is second-countable and locally compact and the codomain is second-countable
and regular, the assumptions of Mathlib's `ContinuousMap.borel_eq_iSup_comap_eval`.
Under the same assumptions this sigma algebra is the pullback of the product sigma algebra on
functions (`ContinuousMap.measurableSpace_eq_comap_coe`), or on functions restricted to a dense
subset (`Dense.continuousMap_measurableSpace_eq_comap`). For maps into a topological additive group,
again under these assumptions, the value at one point and the increments generate it
(`ContinuousMap.measurableSpace_eq_comap_eval_sup_iSup_comap_sub`).
For an arbitrary domain, the value at a point together with the centred map is measurable in the map
if the codomain has a continuous subtraction and its Borel sigma algebra
(`ContinuousMap.measurable_eval_prodMk_sub_const_eval`).
A random continuous map is a.e. measurable exactly when all its evaluations are a.e.
measurable under the same topological assumptions, and the evaluations at the points of a dense
subset suffice (`ContinuousMap.aemeasurable_iff_eval_of_dense`). The evaluation criteria at all
points and measurable finite-dimensional restrictions are also available for based continuous
maps.
Under the same assumptions the sigma algebra of based continuous maps is the pullback of the product
sigma algebra (`TauCeti.BasedMap.measurableSpace_eq_comap_coe`).

A continuous map on an order interval extends to the ambient linearly ordered space by its
endpoint values. Evaluation of this extension at a fixed point is measurable for the Borel
structure on the space of continuous maps. No compatibility between the order and topology
of the domain is needed.
-/

public section

open Set MeasureTheory TopologicalSpace
open scoped Topology

namespace ContinuousMap

/-- Evaluations on a dense subset generate the Borel sigma algebra of continuous maps, for a
second-countable locally compact domain and a second-countable regular codomain. -/
theorem borel_eq_iSup_comap_eval_of_dense {X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
    {D : Set X} (hD : Dense D) :
    borel C(X, Y) = ⨆ x ∈ D, (borel Y).comap (fun f : C(X, Y) ↦ f x) := by
  borelize Y
  refine le_antisymm ?_ (iSup₂_le fun x _ ↦ (measurable_eval (Y := Y) x).comap_le)
  rw [borel_eq_iSup_comap_eval]
  refine iSup_le fun x ↦ ?_
  let : MeasurableSpace C(X, Y) := ⨆ x ∈ D, (borel Y).comap (fun f : C(X, Y) ↦ f x)
  apply measurable_iff_comap_le.1
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (hD x)
  apply measurable_of_tendsto_metrizable (f := fun n f ↦ f (s n))
  · intro n
    exact (comap_measurable _).mono (le_iSup₂_of_le (s n) (hs n) le_rfl) le_rfl
  · exact tendsto_pi_nhds.2 fun f ↦ f.continuous.continuousAt.tendsto.comp hlim

/-- Forgetting continuity is measurable for the product sigma algebra. -/
theorem measurable_coeFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    Measurable (DFunLike.coe : C(X, Y) → (X → Y)) :=
  Measurable.of_eval measurable_eval

/-- The Borel sigma algebra of continuous maps is the pullback of the product sigma algebra on
functions, under the hypotheses of Mathlib's `ContinuousMap.measurableSpace_eq_iSup_comap_eval`. -/
theorem measurableSpace_eq_comap_coe {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [RegularSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    (measurableSpace : MeasurableSpace C(X, Y)) = MeasurableSpace.pi.comap DFunLike.coe := by
  rw [measurableSpace_eq_iSup_comap_eval]
  exact (MeasurableSpace.comap_process_pi fun x (f : C(X, Y)) ↦ f x).symm

/-- The value at one point `x₀` and all increments `f y - f x` generate the Borel sigma algebra of
continuous maps into a topological additive group, for a second-countable locally compact domain and
a second-countable codomain. In general the increments alone do not suffice, since they do not
change when a constant is added to `f` on the right. -/
theorem measurableSpace_eq_comap_eval_sup_iSup_comap_sub {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [AddGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [SecondCountableTopology Y] [mY : MeasurableSpace Y] [BorelSpace Y]
    (x₀ : X) :
    (measurableSpace : MeasurableSpace C(X, Y)) = mY.comap (fun f ↦ f x₀) ⊔
      ⨆ p : X × X, mY.comap fun f ↦ f p.2 - f p.1 := by
  refine le_antisymm ?_ (sup_le (measurable_eval x₀).comap_le (iSup_le fun p ↦
    ((measurable_eval p.2).sub (measurable_eval p.1)).comap_le))
  rw [measurableSpace_eq_iSup_comap_eval]
  refine iSup_le fun x ↦ measurable_iff_comap_le.1 ?_
  let : MeasurableSpace C(X, Y) := mY.comap (fun f ↦ f x₀) ⊔
    ⨆ p : X × X, mY.comap fun f ↦ f p.2 - f p.1
  have h₀ : Measurable fun f : C(X, Y) ↦ f x₀ := measurable_iff_comap_le.2 le_sup_left
  have h : Measurable fun f : C(X, Y) ↦ f x - f x₀ :=
    measurable_iff_comap_le.2 (le_sup_of_le_right (le_iSup_of_le (x₀, x) le_rfl))
  simpa [Pi.add_def] using h.add h₀

/-- The value `f x₀` and the centred map `f - f x₀` depend measurably on the continuous map `f`, if
the codomain has a continuous subtraction and its Borel sigma algebra. -/
theorem measurable_eval_prodMk_sub_const_eval {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Sub Y] [ContinuousSub Y] [MeasurableSpace Y] [BorelSpace Y] (x₀ : X) :
    Measurable fun f : C(X, Y) ↦ (f x₀, f - const X (f x₀)) :=
  (measurable_eval x₀).prodMk ((continuous_postcomp (.mk fun q : Y × Y ↦ q.2 - q.1)).comp
    (continuous_prodMk_const.comp ((continuous_eval_const x₀).prodMk continuous_id))).measurable

/-- The Borel sigma algebra of continuous maps is the pullback of the product sigma algebra under
restriction to a dense set `D`, under the hypotheses of `borel_eq_iSup_comap_eval_of_dense`. -/
theorem _root_.Dense.continuousMap_measurableSpace_eq_comap {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [RegularSpace Y] [MeasurableSpace Y] [BorelSpace Y] {D : Set X}
    (hD : Dense D) :
    (measurableSpace : MeasurableSpace C(X, Y)) = MeasurableSpace.pi.comap fun f (d : D) ↦ f d := by
  simp_rw [BorelSpace.measurable_eq, borel_eq_iSup_comap_eval_of_dense hD,
    ← BorelSpace.measurable_eq, ← iSup_subtype'' D]
  exact (MeasurableSpace.comap_process_pi fun (d : D) (f : C(X, Y)) ↦ f d).symm

/-- Restricting a continuous map to finitely many evaluation points is measurable. -/
theorem measurable_finsetRestrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (I : Finset X) :
    Measurable (fun γ : C(X, Y) ↦ I.restrict (γ : X → Y)) :=
  (Finset.measurable_restrict I).comp measurable_coeFun

/-- For a second-countable locally compact domain and a second-countable regular Borel
codomain, a random continuous map is a.e. measurable exactly when every evaluation is. -/
theorem aemeasurable_iff_eval {X Y Ω : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → C(X, Y)} :
    AEMeasurable f μ ↔ ∀ x, AEMeasurable (fun ω ↦ f ω x) μ := by
  constructor
  · intro hf x
    exact (measurable_eval x).comp_aemeasurable hf
  · intro hf
    classical
    cases isEmpty_or_nonempty Ω
    · exact (measurable_of_empty f).aemeasurable
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
    let := hDc.to_subtype
    let N := {ω | ¬ ∀ d : D, f ω d = (hf d).mk (fun ω ↦ f ω d) ω}
    have hN : μ N = 0 := by
      apply ae_iff.1
      simpa only [N, not_not] using
        (ae_all_iff.2 fun d : D ↦ (hf d).ae_eq_mk)
    -- Replace entire paths on a measurable null set, preserving their continuity.
    let S := toMeasurable μ N
    let g : Ω → C(X, Y) := S.piecewise (fun _ ↦ f ω₀) f
    have hgD (d : D) : Measurable (fun ω ↦ g ω d) := by
      have heq : (fun ω ↦ g ω d) =
          S.piecewise (fun _ ↦ f ω₀ d) ((hf d).mk (fun ω ↦ f ω d)) := by
        funext ω
        by_cases hω : ω ∈ S
        · simp [g, hω]
        · have hωN : ω ∉ N := fun h ↦ hω (subset_toMeasurable μ N h)
          simpa [g, hω] using (not_not.1 hωN) d
      rw [heq]
      exact measurable_const.piecewise (measurableSet_toMeasurable μ N) (hf d).measurable_mk
    -- Recover the other measurable evaluations by limits, without uniqueness of limits.
    have hgm : Measurable g := measurable_iff_eval.2 fun x ↦ by
      obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (hDd x)
      apply measurable_of_tendsto_metrizable (f := fun n ω ↦ g ω (s n))
      · exact fun n ↦ hgD ⟨s n, hs n⟩
      · exact tendsto_pi_nhds.2 fun ω ↦ (g ω).continuous.continuousAt.tendsto.comp hlim
    apply hgm.aemeasurable.congr
    have hS : μ S = 0 := (measure_toMeasurable N).trans hN
    have hSae : ∀ᵐ ω ∂μ, ω ∉ S := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hS
    filter_upwards [hSae] with ω hω
    simp [g, hω]

/-- For a second-countable locally compact domain and a second-countable regular Borel
codomain, a random continuous map is a.e. measurable exactly when its evaluations at the points of a
dense subset are. -/
theorem aemeasurable_iff_eval_of_dense {X Y Ω : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → C(X, Y)} {D : Set X} (hD : Dense D) :
    AEMeasurable f μ ↔ ∀ x ∈ D, AEMeasurable (fun ω ↦ f ω x) μ := by
  refine ⟨fun hf x _ ↦ (measurable_eval x).comp_aemeasurable hf,
    fun hf ↦ aemeasurable_iff_eval.2 fun x ↦ ?_⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hD x)
  exact aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ hf _ (hu n))
    (.of_forall fun ω ↦ ((f ω).continuous.tendsto x).comp hlim)

end ContinuousMap

namespace TauCeti.BasedMap

variable {T E Ω : Type*} [TopologicalSpace T] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E] {t₀ : T} {x₀ : E}

/-- The inclusion of based continuous maps into continuous maps is a measurable embedding
when singletons in the codomain are measurable. -/
theorem measurableEmbedding_val [MeasurableSingletonClass E] :
    MeasurableEmbedding (Subtype.val : BasedMap T E t₀ x₀ → C(T, E)) :=
  MeasurableEmbedding.subtypeVal ((ContinuousMap.measurable_eval t₀) (measurableSet_singleton x₀))

/-- Evaluation at a fixed time is measurable on based continuous maps. -/
theorem measurable_eval (t : T) : Measurable fun γ : BasedMap T E t₀ x₀ ↦ γ.val t :=
  (ContinuousMap.measurable_eval t).comp measurable_subtypeVal

/-- Restriction to finitely many times is measurable on based continuous maps. -/
theorem measurable_finsetRestrict (I : Finset T) :
    Measurable (fun γ : BasedMap T E t₀ x₀ ↦ I.restrict (γ.val : T → E)) :=
  (ContinuousMap.measurable_finsetRestrict I).comp measurable_subtypeVal

variable [SecondCountableTopology T] [LocallyCompactSpace T]
  [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace Ω]

/-- The sigma algebra of based continuous maps is the pullback of the product sigma algebra on
functions, under the hypotheses of `ContinuousMap.measurableSpace_eq_comap_coe`. -/
theorem measurableSpace_eq_comap_coe :
    (Subtype.instMeasurableSpace : MeasurableSpace (BasedMap T E t₀ x₀)) =
      MeasurableSpace.pi.comap fun γ ↦ (γ.val : T → E) := by
  rw [Subtype.instMeasurableSpace, ContinuousMap.measurableSpace_eq_comap_coe,
    MeasurableSpace.comap_comp, Function.comp_def]

/-- A map into based continuous maps is measurable exactly when every evaluation is. -/
theorem measurable_iff_eval {f : Ω → BasedMap T E t₀ x₀} :
    Measurable f ↔ ∀ t, Measurable (fun ω ↦ (f ω).val t) := by
  exact ⟨fun hf ↦ ContinuousMap.measurable_iff_eval.1 hf.subtypeVal,
    fun hf ↦ (ContinuousMap.measurable_iff_eval.2 hf).subtype_mk⟩

/-- A map into based continuous maps is a.e. measurable exactly when every evaluation is. -/
theorem aemeasurable_iff_eval {μ : Measure Ω} {f : Ω → BasedMap T E t₀ x₀} :
    AEMeasurable f μ ↔ ∀ t, AEMeasurable (fun ω ↦ (f ω).val t) μ := by
  rw [aemeasurable_comap_iff Subtype.val_injective, ContinuousMap.aemeasurable_iff_eval]
  rfl

end TauCeti.BasedMap

namespace TauCeti

/-- On the space `C([a, b], X)` of continuous maps, evaluating the map extended by endpoint
values outside the order interval `[a, b]` at a fixed point is measurable. -/
theorem measurable_IccExtend_apply {α X : Type*} [LinearOrder α] [TopologicalSpace α]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {a b : α} (hab : a ≤ b) (t : α) :
    Measurable fun γ : C(Icc a b, X) ↦ IccExtend hab γ t := by
  simp only [IccExtend_apply]
  exact (continuous_eval_const _).measurable

end TauCeti
