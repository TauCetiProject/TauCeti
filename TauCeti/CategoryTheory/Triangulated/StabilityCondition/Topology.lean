/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.SeparatedMap
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.WeakPreStability.Topology
import TauCeti.CategoryTheory.Triangulated.StabilityCondition.LocalInjectivity

/-!
# The topology on the space of stability conditions

Let `C` be an essentially small pretriangulated category, `Λ` an additive commutative group and
`v : K₀(C) →+ Λ` a class map. The stability conditions `σ = (P, Z)` with respect to `v` carry the
coarsest topology for which the central charge `σ ↦ Z` and the slicing `σ ↦ P` are continuous
(Bayer, §2). Here `Λ →+ ℂ` carries the topology of pointwise convergence, the scoped instance
`TauCeti.PointwiseTopology.addTopology`, and the slicings carry the topology of Bridgeland's
generalised metric, `TauCeti.Slicing.instEMetricSpace`. Statements about `σ ↦ Z` need
`open scoped TauCeti.PointwiseTopology`.

Two stability conditions with the same central charge whose slicings are at distance less than `1`
are equal (Bridgeland, Lemma 6.4), so the central charge is a locally injective function of the
stability condition. The extreme phases `φ⁺(E)` and `φ⁻(E)` of every object `E` are continuous
functions of it, and the stability conditions with a slice that contains `E` form a closed set. For
nonzero `E` these are the stability conditions in which `E` is semistable.

## Main definitions

* `TauCeti.StabilityCondition.instTopologicalSpace`: the topology on stability conditions, with
  its defining formula `TauCeti.StabilityCondition.topologicalSpace_eq`.

## Main results

* `TauCeti.StabilityCondition.continuous_Z`, `TauCeti.StabilityCondition.continuous_slicing`: the
  central charge and the slicing are continuous; `Continuous.stabilityCondition_Z` and
  `Continuous.stabilityCondition_slicing` say so along every continuous map into the stability
  conditions, in the form that `fun_prop` and `continuity` compose.
* `TauCeti.StabilityCondition.continuous_iff`: a map into the stability conditions is continuous
  exactly when its central charge and its slicing are.
* `TauCeti.StabilityCondition.le_instTopologicalSpace_iff`: the topology is the coarsest one for
  which the central charge and the slicing are continuous.
* `TauCeti.StabilityCondition.nhds_eq`, `TauCeti.StabilityCondition.tendsto_nhds_iff`: the
  neighbourhoods of a stability condition, and convergence to it, through the central charge and
  the slicing.
* `TauCeti.StabilityCondition.isEmbedding_Z_slicing`: `σ ↦ (Z, P)` is an embedding. In particular
  the space of stability conditions is Hausdorff.
* `TauCeti.StabilityCondition.eq_of_Z_eq_of_edist_lt_one`: Bridgeland's Lemma 6.4 for stability
  conditions.
* `TauCeti.StabilityCondition.isLocallyInjective_Z`: the central charge is locally injective.
* `TauCeti.StabilityCondition.continuous_phiPlus`,
  `TauCeti.StabilityCondition.continuous_phiMinus`: the extreme phases of every object are
  continuous; `Continuous.stabilityCondition_phiPlus` and `Continuous.stabilityCondition_phiMinus`
  are the composed forms.
* `TauCeti.StabilityCondition.isClosed_setOf_exists_slicing_P`: the stability conditions with a
  slice that contains a given object form a closed set.
* `TauCeti.StabilityCondition.continuous_toWeakPreStabilityCondition`: reading a stability
  condition as a weak pre-stability condition is continuous, with the composed form
  `Continuous.stabilityCondition_toWeakPreStabilityCondition`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §6, Lemma 6.4, and §8, the paragraph after Proposition 8.1.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), §2.
-/

public section

namespace TauCeti.StabilityCondition

open CategoryTheory Filter Limits Topology
open scoped TauCeti.PointwiseTopology

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- The topology on the stability conditions with respect to `v` (Bayer, §2): the coarsest topology
for which the central charge `σ ↦ Z`, for the topology of pointwise convergence on `Λ →+ ℂ`, and
the slicing `σ ↦ P`, for Bridgeland's generalised metric on slicings, are continuous. -/
@[no_expose]
noncomputable instance instTopologicalSpace : TopologicalSpace (StabilityCondition v) :=
  .induced (fun σ ↦ σ.Z) inferInstance ⊓ .induced (fun σ ↦ σ.slicing) inferInstance

/-- The topology on stability conditions is the infimum of the topologies induced by the central
charge and by the slicing. -/
theorem topologicalSpace_eq :
    (instTopologicalSpace : TopologicalSpace (StabilityCondition v)) =
      .induced (fun σ ↦ σ.Z) inferInstance ⊓ .induced (fun σ ↦ σ.slicing) inferInstance :=
  -- The instance is defined as this infimum. `(rfl)` rather than `rfl`: the instance is
  -- `@[no_expose]`, and this lemma is the supported unfolding interface instead.
  (rfl)

/-- **The central charge and the slicing embed the space of stability conditions** in the product
of `Λ →+ ℂ`, with the topology of pointwise convergence, and the space of slicings. -/
theorem isEmbedding_Z_slicing :
    IsEmbedding fun σ : StabilityCondition v ↦ (σ.Z, σ.slicing) where
  eq_induced := by
    simp only [topologicalSpace_eq, instTopologicalSpaceProd, induced_inf, induced_compose,
      Function.comp_def]
  injective _ _ h := StabilityCondition.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- The space of stability conditions is Hausdorff. -/
instance instT2Space : T2Space (StabilityCondition v) :=
  isEmbedding_Z_slicing.t2Space

/-- **The universal property of the topology.** A map `f` into the stability conditions is
continuous exactly when its central charge `x ↦ (f x).Z` and its slicing `x ↦ (f x).slicing` are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → StabilityCondition v} :
    Continuous f ↔ Continuous (fun x ↦ (f x).Z) ∧ Continuous (fun x ↦ (f x).slicing) :=
  isEmbedding_Z_slicing.continuous_iff.trans continuous_prodMk

/-- **The topology is the coarsest** for which the central charge and the slicing are continuous: a
topology `t` on the stability conditions makes both continuous exactly when it is finer than
`instTopologicalSpace`. -/
theorem le_instTopologicalSpace_iff {t : TopologicalSpace (StabilityCondition v)} :
    t ≤ instTopologicalSpace ↔ Continuous[t, inferInstance] (fun σ ↦ σ.Z) ∧
      Continuous[t, inferInstance] (fun σ ↦ σ.slicing) := by
  rw [← continuous_id_iff_le, continuous_iff]
  simp only [id_eq]

/-- **The neighbourhoods of `σ`.** The neighbourhood filter of `σ` is generated by the preimages of
the neighbourhoods of its central charge `σ.Z`, for the topology of pointwise convergence on
`Λ →+ ℂ`, and of the neighbourhoods of its slicing, for Bridgeland's generalised metric. -/
theorem nhds_eq (σ : StabilityCondition v) :
    𝓝 σ = comap (fun τ ↦ τ.Z) (𝓝 σ.Z) ⊓ comap (fun τ ↦ τ.slicing) (𝓝 σ.slicing) := by
  simp only [isEmbedding_Z_slicing.nhds_eq_comap, nhds_prod_eq, comap_prod, Function.comp_def]

/-- **Convergence to `σ`.** A map `f` tends to `σ` along a filter `l` exactly when its central
charges `(f a).Z` tend to `σ.Z`, for the topology of pointwise convergence on `Λ →+ ℂ`, and its
slicings `(f a).slicing` tend to that of `σ`, for Bridgeland's generalised metric. -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} {f : α → StabilityCondition v}
    {σ : StabilityCondition v} :
    Tendsto f l (𝓝 σ) ↔ Tendsto (fun a ↦ (f a).Z) l (𝓝 σ.Z) ∧
      Tendsto (fun a ↦ (f a).slicing) l (𝓝 σ.slicing) := by
  simp only [nhds_eq, tendsto_inf, tendsto_comap_iff, Function.comp_def]

/-- The central charge `σ ↦ Z` is continuous, for the topology of pointwise convergence on
`Λ →+ ℂ`. -/
@[continuity, fun_prop]
theorem continuous_Z : Continuous fun σ : StabilityCondition v ↦ σ.Z :=
  (continuous_iff.1 continuous_id').1

/-- The slicing `σ ↦ P` is continuous, for Bridgeland's generalised metric on slicings. -/
@[continuity, fun_prop]
theorem continuous_slicing : Continuous fun σ : StabilityCondition v ↦ σ.slicing :=
  (continuous_iff.1 continuous_id').2

/-- Along a continuous map `f` into the stability conditions, the central charge `x ↦ (f x).Z` is
continuous, for the topology of pointwise convergence on `Λ →+ ℂ`. -/
@[continuity, fun_prop]
theorem _root_.Continuous.stabilityCondition_Z {X : Type*} [TopologicalSpace X]
    {f : X → StabilityCondition v} (hf : Continuous f) : Continuous fun x ↦ (f x).Z :=
  continuous_Z.comp' hf

/-- Along a continuous map `f` into the stability conditions, the slicing `x ↦ (f x).slicing` is
continuous, for Bridgeland's generalised metric on slicings. -/
@[continuity, fun_prop]
theorem _root_.Continuous.stabilityCondition_slicing {X : Type*} [TopologicalSpace X]
    {f : X → StabilityCondition v} (hf : Continuous f) : Continuous fun x ↦ (f x).slicing :=
  continuous_slicing.comp' hf

/-- **Continuity of phases** (Bridgeland, the paragraph after Proposition 8.1): for every object
`E`, the extreme phase `σ ↦ φ⁺_σ(E)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_phiPlus (E : C) :
    Continuous fun σ : StabilityCondition v ↦ σ.slicing.phiPlus E :=
  (Slicing.continuous_phiPlus E).comp' continuous_slicing

/-- **Continuity of phases** (Bridgeland, the paragraph after Proposition 8.1): for every object
`E`, the extreme phase `σ ↦ φ⁻_σ(E)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_phiMinus (E : C) :
    Continuous fun σ : StabilityCondition v ↦ σ.slicing.phiMinus E :=
  (Slicing.continuous_phiMinus E).comp' continuous_slicing

/-- Along a continuous map `f` into the stability conditions, the extreme phase `x ↦ φ⁺_{f x}(E)` of
every object `E` is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.stabilityCondition_phiPlus {X : Type*} [TopologicalSpace X]
    {f : X → StabilityCondition v} (hf : Continuous f) (E : C) :
    Continuous fun x ↦ (f x).slicing.phiPlus E :=
  (continuous_phiPlus E).comp' hf

/-- Along a continuous map `f` into the stability conditions, the extreme phase `x ↦ φ⁻_{f x}(E)` of
every object `E` is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.stabilityCondition_phiMinus {X : Type*} [TopologicalSpace X]
    {f : X → StabilityCondition v} (hf : Continuous f) (E : C) :
    Continuous fun x ↦ (f x).slicing.phiMinus E :=
  (continuous_phiMinus E).comp' hf

/-- **The semistable locus is closed.** For every object `E`, the stability conditions with a slice
that contains `E` form a closed set. For nonzero `E` these are the stability conditions in which
`E` is semistable; a zero object lies in every slice. -/
theorem isClosed_setOf_exists_slicing_P (E : C) :
    IsClosed {σ : StabilityCondition v | ∃ φ, σ.slicing.P φ E} :=
  (Slicing.isClosed_setOf_exists_P E).preimage continuous_slicing

/-- **Bridgeland, Lemma 6.4.** Two stability conditions with the same central charge whose slicings
are at distance less than `1` are equal. -/
theorem eq_of_Z_eq_of_edist_lt_one {σ τ : StabilityCondition v} (hZ : σ.Z = τ.Z)
    (h : edist σ.slicing τ.slicing < 1) : σ = τ :=
  StabilityCondition.ext (PreStabilityCondition.slicing_eq_of_edist_lt_one (by rw [hZ]) h) hZ

/-- **The central charge is locally injective** (Bridgeland, Lemma 6.4): every stability condition
has an open neighbourhood on which `σ ↦ Z` is injective. -/
theorem isLocallyInjective_Z : IsLocallyInjective fun σ : StabilityCondition v ↦ σ.Z := by
  refine fun σ ↦ ⟨(fun τ ↦ τ.slicing) ⁻¹' Metric.eball σ.slicing 2⁻¹,
    Metric.isOpen_eball.preimage continuous_slicing, by simp, fun τ hτ τ' hτ' hZ ↦ ?_⟩
  rw [Set.mem_preimage, Metric.mem_eball] at hτ hτ'
  exact eq_of_Z_eq_of_edist_lt_one hZ <| calc
    edist τ.slicing τ'.slicing ≤ edist τ.slicing σ.slicing + edist τ'.slicing σ.slicing :=
      edist_triangle_right _ _ _
    _ < 2⁻¹ + 2⁻¹ := ENNReal.add_lt_add hτ hτ'
    _ = 1 := ENNReal.inv_two_add_inv_two

/-- The map that reads a stability condition as a weak pre-stability condition is continuous. -/
@[continuity, fun_prop]
theorem continuous_toWeakPreStabilityCondition :
    Continuous fun σ : StabilityCondition v ↦ σ.toWeakPreStabilityCondition :=
  WeakPreStabilityCondition.continuous_of_continuous_Z_of_continuous_slicing
    (by simpa using continuous_Z) (by simpa using continuous_slicing)

/-- Along a continuous map `f` into the stability conditions, the weak pre-stability condition
`x ↦ (f x).toWeakPreStabilityCondition` is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.stabilityCondition_toWeakPreStabilityCondition {X : Type*}
    [TopologicalSpace X] {f : X → StabilityCondition v} (hf : Continuous f) :
    Continuous fun x ↦ (f x).toWeakPreStabilityCondition :=
  continuous_toWeakPreStabilityCondition.comp' hf

end TauCeti.StabilityCondition
