/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.WeakPreStability
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

/-!
# The topology on weak pre-stability conditions

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` a class map, for
any `[AddZeroClass Λ]`. The weak pre-stability conditions `σ = (P, Z)` with respect to `v` carry
the coarsest topology for which the central charge `σ ↦ Z` and, for every nonzero object `E`, the
extreme phases `σ ↦ φ⁺_σ(E)` and `σ ↦ φ⁻_σ(E)` are continuous (BMS, Appendix B, the paragraph
before Proposition B.2, where it is defined for very weak stability conditions on a threefold,
over all objects). Here `Λ →+ ℂ` carries the topology of pointwise convergence, the scoped
instance `TauCeti.PointwiseTopology.addTopology`, which is defined for `[AddZeroClass Λ]`;
statements about `σ ↦ Z` need `open scoped TauCeti.PointwiseTopology`.

The extreme phases of a zero object are `0` for every slicing, so `σ ↦ φ⁺_σ(E)` and
`σ ↦ φ⁻_σ(E)` are continuous for every object `E`, zero or not.

The topology is coarser than the one that Piyaratne and Toda use (PT, §2.1, for very weak
stability conditions, as a subspace of `Hom(Γ, ℂ) × Slice(D)`), induced from the central charge
and the slicing with Bridgeland's generalised metric on slicings
(`TauCeti.Slicing.instEMetricSpace`): a family whose central charges vary continuously, and whose
slicings vary continuously for that metric, is continuous.

## Main definitions

* `TauCeti.WeakPreStabilityCondition.instTopologicalSpace`: the topology on weak pre-stability
  conditions, with its defining formula `TauCeti.WeakPreStabilityCondition.topologicalSpace_eq`.

## Main results

* `TauCeti.WeakPreStabilityCondition.continuous_Z`,
  `TauCeti.WeakPreStabilityCondition.continuous_phiPlus`,
  `TauCeti.WeakPreStabilityCondition.continuous_phiMinus`: the central charge and the extreme
  phases of every object are continuous.
* `Continuous.weakPreStabilityCondition_phiPlus`,
  `Continuous.weakPreStabilityCondition_phiMinus`: the extreme phases are continuous along every
  continuous map into the weak pre-stability conditions, in the form `fun_prop` and `continuity`
  compose.
* `TauCeti.WeakPreStabilityCondition.continuous_iff`: a map into the weak pre-stability conditions
  is continuous exactly when its central charge and the extreme phases of every nonzero object are.
* `TauCeti.WeakPreStabilityCondition.le_instTopologicalSpace_iff`: the topology is the coarsest one
  for which the central charge and the extreme phases of every nonzero object are continuous.
* `TauCeti.WeakPreStabilityCondition.nhds_eq`,
  `TauCeti.WeakPreStabilityCondition.tendsto_nhds_iff`: the neighbourhoods of a weak pre-stability
  condition, and convergence to it, through the central charge and the extreme phases of every
  nonzero object.
* `TauCeti.WeakPreStabilityCondition.continuous_of_continuous_Z_of_continuous_slicing`: a family
  whose central charge is continuous, and whose slicing is continuous for Bridgeland's generalised
  metric, is continuous.

## References

* Arend Bayer, Emanuele Macrì and Paolo Stellari, *The space of stability conditions on abelian
  threefolds, and on some Calabi-Yau threefolds*, Invent. Math. 206 (2016), Appendix B, the
  paragraph before Proposition B.2.
* Dulip Piyaratne and Yukinobu Toda, *Moduli of Bridgeland semistable objects on 3-folds and
  Donaldson-Thomas invariants*, J. reine angew. Math. 747 (2019), §2.1.
-/

public section

namespace TauCeti

open CategoryTheory Filter Limits
open scoped TauCeti.PointwiseTopology Topology

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZeroClass Λ] {v : TriangulatedK0.{w} C →+ Λ}

namespace WeakPreStabilityCondition

/-- The topology on the weak pre-stability conditions with respect to `v` (BMS, Appendix B, the
paragraph before Proposition B.2, for very weak stability conditions on a threefold): the coarsest
topology for which the central charge `σ ↦ Z`, for the topology of pointwise convergence on
`Λ →+ ℂ`, and the extreme phases `σ ↦ φ⁺_σ(E)` and `σ ↦ φ⁻_σ(E)` of every nonzero object `E` are
continuous. -/
@[no_expose]
noncomputable instance instTopologicalSpace : TopologicalSpace (WeakPreStabilityCondition v) :=
  .induced (fun σ ↦ σ.Z) inferInstance ⊓
    ⨅ (E : C) (_ : ¬ IsZero E), (.induced (fun σ ↦ σ.slicing.phiPlus E) inferInstance ⊓
      .induced (fun σ ↦ σ.slicing.phiMinus E) inferInstance)

/-- The topology on weak pre-stability conditions is the infimum of the topologies induced by the
central charge and by the extreme phases of each nonzero object. -/
theorem topologicalSpace_eq :
    (instTopologicalSpace : TopologicalSpace (WeakPreStabilityCondition v)) =
      .induced (fun σ ↦ σ.Z) inferInstance ⊓
        ⨅ (E : C) (_ : ¬ IsZero E), (.induced (fun σ ↦ σ.slicing.phiPlus E) inferInstance ⊓
          .induced (fun σ ↦ σ.slicing.phiMinus E) inferInstance) :=
  -- The instance is defined as this infimum. `(rfl)` rather than `rfl`: the instance is
  -- `@[no_expose]`, and this lemma is the supported unfolding interface instead.
  (rfl)

/-- **The universal property of the topology.** A map `f` into the weak pre-stability conditions
is continuous exactly when its central charge `x ↦ (f x).Z` is continuous, and so are the extreme
phases `x ↦ φ⁺_{f x}(E)` and `x ↦ φ⁻_{f x}(E)` of every nonzero object `E`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → WeakPreStabilityCondition v} :
    Continuous f ↔ Continuous (fun x ↦ (f x).Z) ∧ ∀ E : C, ¬ IsZero E →
      Continuous (fun x ↦ (f x).slicing.phiPlus E) ∧
        Continuous (fun x ↦ (f x).slicing.phiMinus E) := by
  simp only [continuous_iff_le_induced, topologicalSpace_eq, induced_inf, induced_iInf,
    induced_compose, le_inf_iff, le_iInf_iff, Function.comp_def]

/-- **The topology is the coarsest** for which the central charge and the extreme phases of every
nonzero object are continuous: a topology `t` on the weak pre-stability conditions makes them all
continuous exactly when it is finer than `instTopologicalSpace`. -/
theorem le_instTopologicalSpace_iff {t : TopologicalSpace (WeakPreStabilityCondition v)} :
    t ≤ instTopologicalSpace ↔ Continuous[t, inferInstance] (fun σ ↦ σ.Z) ∧ ∀ E : C, ¬ IsZero E →
      Continuous[t, inferInstance] (fun σ ↦ σ.slicing.phiPlus E) ∧
        Continuous[t, inferInstance] (fun σ ↦ σ.slicing.phiMinus E) := by
  rw [← continuous_id_iff_le, continuous_iff]
  simp only [id_eq]

/-- **The neighbourhoods of `σ`.** The neighbourhood filter of `σ` is generated by the preimages of
the neighbourhoods of its central charge `σ.Z`, for the topology of pointwise convergence on
`Λ →+ ℂ`, and of the neighbourhoods of its extreme phases `φ⁺_σ(E)` and `φ⁻_σ(E)`, for every
nonzero object `E`. -/
theorem nhds_eq (σ : WeakPreStabilityCondition v) :
    𝓝 σ = comap (fun τ ↦ τ.Z) (𝓝 σ.Z) ⊓ ⨅ (E : C) (_ : ¬ IsZero E),
      (comap (fun τ ↦ τ.slicing.phiPlus E) (𝓝 (σ.slicing.phiPlus E)) ⊓
        comap (fun τ ↦ τ.slicing.phiMinus E) (𝓝 (σ.slicing.phiMinus E))) := by
  -- Rewrite one layer at a time, naming each topology: `simp` with `nhds_induced` would also
  -- rewrite the neighbourhoods of `σ.Z` for the topology of pointwise convergence.
  refine (congrArg (@nhds _ · σ) topologicalSpace_eq).trans ?_
  refine (nhds_inf (t₁ := .induced (fun τ : WeakPreStabilityCondition v ↦ τ.Z) inferInstance)
    (t₂ := ⨅ (E : C) (_ : ¬ IsZero E),
      (.induced (fun τ : WeakPreStabilityCondition v ↦ τ.slicing.phiPlus E) inferInstance ⊓
        .induced (fun τ : WeakPreStabilityCondition v ↦ τ.slicing.phiMinus E)
          inferInstance))).trans ?_
  refine congrArg₂ (· ⊓ ·) (nhds_induced _ _) ?_
  refine nhds_iInf.trans (iInf_congr fun E ↦ nhds_iInf.trans (iInf_congr fun _ ↦ ?_))
  exact (nhds_inf
    (t₁ := .induced (fun τ : WeakPreStabilityCondition v ↦ τ.slicing.phiPlus E) inferInstance)
    (t₂ := .induced (fun τ : WeakPreStabilityCondition v ↦ τ.slicing.phiMinus E)
      inferInstance)).trans (congrArg₂ (· ⊓ ·) (nhds_induced _ _) (nhds_induced _ _))

/-- **Convergence to `σ`.** A map `f` tends to `σ` along a filter `l` exactly when its central
charges `(f a).Z` tend to `σ.Z`, for the topology of pointwise convergence on `Λ →+ ℂ`, and its
extreme phases `φ⁺_{f a}(E)` and `φ⁻_{f a}(E)` tend to those of `σ`, for every nonzero object
`E`. -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} {f : α → WeakPreStabilityCondition v}
    {σ : WeakPreStabilityCondition v} :
    Tendsto f l (𝓝 σ) ↔ Tendsto (fun a ↦ (f a).Z) l (𝓝 σ.Z) ∧ ∀ E : C, ¬ IsZero E →
      Tendsto (fun a ↦ (f a).slicing.phiPlus E) l (𝓝 (σ.slicing.phiPlus E)) ∧
        Tendsto (fun a ↦ (f a).slicing.phiMinus E) l (𝓝 (σ.slicing.phiMinus E)) := by
  rw [nhds_eq]
  simp only [tendsto_inf, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

/-- The central charge `σ ↦ Z` is continuous, for the topology of pointwise convergence on
`Λ →+ ℂ`. -/
@[continuity, fun_prop]
theorem continuous_Z : Continuous fun σ : WeakPreStabilityCondition v ↦ σ.Z :=
  (continuous_iff.1 continuous_id').1

/-- The extreme phases of every object, zero or not, are continuous: those of a zero object are
`0` for every slicing. -/
private theorem continuous_phiPlus_and_continuous_phiMinus (E : C) :
    Continuous (fun σ : WeakPreStabilityCondition v ↦ σ.slicing.phiPlus E) ∧
      Continuous (fun σ : WeakPreStabilityCondition v ↦ σ.slicing.phiMinus E) := by
  by_cases hE : IsZero E
  · simp [hE, continuous_const]
  · exact (continuous_iff.1 continuous_id').2 E hE

/-- The extreme phase `σ ↦ φ⁺_σ(E)` of every object `E` is continuous. -/
@[continuity, fun_prop]
theorem continuous_phiPlus (E : C) :
    Continuous fun σ : WeakPreStabilityCondition v ↦ σ.slicing.phiPlus E :=
  (continuous_phiPlus_and_continuous_phiMinus E).1

/-- The extreme phase `σ ↦ φ⁻_σ(E)` of every object `E` is continuous. -/
@[continuity, fun_prop]
theorem continuous_phiMinus (E : C) :
    Continuous fun σ : WeakPreStabilityCondition v ↦ σ.slicing.phiMinus E :=
  (continuous_phiPlus_and_continuous_phiMinus E).2

/-- Along a continuous map `f` into the weak pre-stability conditions, the extreme phase
`x ↦ φ⁺_{f x}(E)` of every object `E` is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.weakPreStabilityCondition_phiPlus {X : Type*} [TopologicalSpace X]
    {f : X → WeakPreStabilityCondition v} (hf : Continuous f) (E : C) :
    Continuous fun x ↦ (f x).slicing.phiPlus E :=
  (continuous_phiPlus E).comp' hf

/-- Along a continuous map `f` into the weak pre-stability conditions, the extreme phase
`x ↦ φ⁻_{f x}(E)` of every object `E` is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.weakPreStabilityCondition_phiMinus {X : Type*} [TopologicalSpace X]
    {f : X → WeakPreStabilityCondition v} (hf : Continuous f) (E : C) :
    Continuous fun x ↦ (f x).slicing.phiMinus E :=
  (continuous_phiMinus E).comp' hf

/-- **Continuity from the central charge and the slicing.** A map `f` into the weak pre-stability
conditions is continuous when its central charge `x ↦ (f x).Z` is continuous and its slicing
`x ↦ (f x).slicing` is continuous for Bridgeland's generalised metric on slicings. So the topology
of Piyaratne and Toda (PT, §2.1, defined there on very weak stability conditions), induced from
the central charge and the slicing with that metric, is finer than this one. -/
theorem continuous_of_continuous_Z_of_continuous_slicing {X : Type*} [TopologicalSpace X]
    {f : X → WeakPreStabilityCondition v} (hZ : Continuous fun x ↦ (f x).Z)
    (hP : Continuous fun x ↦ (f x).slicing) : Continuous f :=
  continuous_iff.2 ⟨hZ, fun E _ ↦ ⟨(Slicing.lipschitzWith_phiPlus E).continuous.comp' hP,
    (Slicing.lipschitzWith_phiMinus E).continuous.comp' hP⟩⟩

end WeakPreStabilityCondition

end TauCeti
