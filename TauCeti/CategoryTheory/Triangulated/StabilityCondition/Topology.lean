/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.SeparatedMap
public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.CategoryTheory.Triangulated.StabilityCondition.LocalInjectivity

/-!
# The topology on stability conditions

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` a class map. The
stability conditions `σ = (Z, P)` with respect to `v` carry the coarsest topology for which the
central charge `σ ↦ Z` and the slicing `σ ↦ P` are continuous (Bayer, §2; Bridgeland, §6), the
latter for Bridgeland's generalised metric on slicings (`TauCeti.Slicing.instEMetricSpace`). Here
`Λ →+ ℂ` carries the topology of pointwise convergence, the scoped instance
`TauCeti.PointwiseTopology.addTopology`; statements about `σ ↦ Z` need
`open scoped TauCeti.PointwiseTopology`.

A stability condition is determined by its central charge and its slicing, so the topology is
that of a subspace of `(Λ →+ ℂ) × Slicing C`, and it is Hausdorff. The extreme phases
`σ ↦ φ⁺_σ(E)` and `σ ↦ φ⁻_σ(E)` of every object are continuous, since they are `1`-Lipschitz in the
slicing, and so the set of stability conditions in which `E` is semistable, the locus
`φ⁺_σ(E) = φ⁻_σ(E)`, is closed (Bridgeland, the paragraph after Proposition 8.1).

By Bridgeland's Lemma 6.4 (`TauCeti.PreStabilityCondition.eq_of_Z_eq_of_edist_lt_one`), two
stability conditions with the same central charge whose slicings are at distance less than `1` are
equal. So the central charge is injective on the stability conditions whose slicings lie in a ball
of radius `1/2`, a neighbourhood of each point: the central charge map is locally injective, the
injectivity part of Bridgeland's deformation theorem, by which it is a local homeomorphism.

## Main definitions

* `TauCeti.StabilityCondition.instTopologicalSpace`: the topology on stability conditions.

## Main results

* `TauCeti.StabilityCondition.isEmbedding_Z_slicing`: the topology is that of a subspace of
  `(Λ →+ ℂ) × Slicing C`.
* `TauCeti.StabilityCondition.continuous_iff`: a map into the stability conditions is continuous
  exactly when its central charge and its slicing are.
* `TauCeti.StabilityCondition.continuous_phiPlus`, `TauCeti.StabilityCondition.continuous_phiMinus`:
  the extreme phases of every object are continuous, with `Continuous.stabilityCondition_phiPlus`
  and `Continuous.stabilityCondition_phiMinus` their forms along a continuous map.
* `TauCeti.StabilityCondition.isClosed_setOf_exists_P`: the stability conditions in which an object
  is semistable form a closed set.
* `TauCeti.StabilityCondition.injOn_Z_of_edist_lt_one`,
  `TauCeti.StabilityCondition.isLocallyInjective_Z`: the central charge is injective on every set of
  stability conditions whose slicings are pairwise at distance less than `1`, so it is locally
  injective.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007), §6,
  Lemma 6.4, and the paragraph after Proposition 8.1.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), §2, the topology on `Stab_Λ(D)`.
-/

public section

namespace TauCeti.StabilityCondition

open CategoryTheory Limits Topology
open scoped TauCeti.PointwiseTopology ENNReal

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- The topology on the stability conditions with respect to `v` (Bayer, §2): the coarsest topology
for which the central charge `σ ↦ Z`, for the topology of pointwise convergence on `Λ →+ ℂ`, and the
slicing `σ ↦ P`, for Bridgeland's generalised metric on slicings, are continuous. -/
@[no_expose]
noncomputable instance instTopologicalSpace : TopologicalSpace (StabilityCondition v) :=
  .induced (fun σ ↦ (σ.Z, σ.slicing)) inferInstance

/-- The topology on stability conditions is induced by the pair of the central charge and the
slicing. -/
theorem isInducing_Z_slicing :
    IsInducing fun σ : StabilityCondition v ↦ (σ.Z, σ.slicing) :=
  -- The instance is defined as this induced topology. `(rfl)` rather than `rfl`: the instance is
  -- `@[no_expose]`, and this lemma is the supported unfolding interface instead.
  ⟨(rfl)⟩

/-- A stability condition is determined by its central charge and its slicing. -/
theorem injective_Z_slicing :
    Function.Injective fun σ : StabilityCondition v ↦ (σ.Z, σ.slicing) := fun _ _ h ↦
  StabilityCondition.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1

/-- The stability conditions form a subspace of `(Λ →+ ℂ) × Slicing C`, through their central
charges and slicings. -/
theorem isEmbedding_Z_slicing :
    IsEmbedding fun σ : StabilityCondition v ↦ (σ.Z, σ.slicing) :=
  ⟨isInducing_Z_slicing, injective_Z_slicing⟩

/-- The space of stability conditions is Hausdorff. -/
instance instT2Space : T2Space (StabilityCondition v) :=
  isEmbedding_Z_slicing.t2Space

/-- **The universal property of the topology.** A map `f` into the stability conditions is
continuous exactly when its central charge `x ↦ (f x).Z` and its slicing `x ↦ (f x).slicing` are
continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → StabilityCondition v} :
    Continuous f ↔ Continuous (fun x ↦ (f x).Z) ∧ Continuous (fun x ↦ (f x).slicing) := by
  rw [isInducing_Z_slicing.continuous_iff, Function.comp_def, continuous_prodMk]

/-- The central charge `σ ↦ Z` is continuous, for the topology of pointwise convergence on
`Λ →+ ℂ`. -/
@[continuity, fun_prop]
theorem continuous_Z : Continuous fun σ : StabilityCondition v ↦ σ.Z :=
  (continuous_iff.1 continuous_id).1

/-- The slicing `σ ↦ P` is continuous, for Bridgeland's generalised metric on slicings. -/
@[continuity, fun_prop]
theorem continuous_slicing : Continuous fun σ : StabilityCondition v ↦ σ.slicing :=
  (continuous_iff.1 continuous_id).2

/-- **Continuity of phases** (Bridgeland, the paragraph after Proposition 8.1). The extreme phase
`σ ↦ φ⁺_σ(E)` of every object `E` is continuous. -/
@[continuity, fun_prop]
theorem continuous_phiPlus (E : C) :
    Continuous fun σ : StabilityCondition v ↦ σ.slicing.phiPlus E :=
  (Slicing.lipschitzWith_phiPlus E).continuous.comp continuous_slicing

/-- **Continuity of phases** (Bridgeland, the paragraph after Proposition 8.1). The extreme phase
`σ ↦ φ⁻_σ(E)` of every object `E` is continuous. -/
@[continuity, fun_prop]
theorem continuous_phiMinus (E : C) :
    Continuous fun σ : StabilityCondition v ↦ σ.slicing.phiMinus E :=
  (Slicing.lipschitzWith_phiMinus E).continuous.comp continuous_slicing

/-- Along a continuous map `f` into the stability conditions, the extreme phase `x ↦ φ⁺_{f x}(E)`
of every object `E` is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.stabilityCondition_phiPlus {X : Type*} [TopologicalSpace X]
    {f : X → StabilityCondition v} (hf : Continuous f) (E : C) :
    Continuous fun x ↦ (f x).slicing.phiPlus E :=
  (continuous_phiPlus E).comp' hf

/-- Along a continuous map `f` into the stability conditions, the extreme phase `x ↦ φ⁻_{f x}(E)`
of every object `E` is continuous. -/
@[continuity, fun_prop]
theorem _root_.Continuous.stabilityCondition_phiMinus {X : Type*} [TopologicalSpace X]
    {f : X → StabilityCondition v} (hf : Continuous f) (E : C) :
    Continuous fun x ↦ (f x).slicing.phiMinus E :=
  (continuous_phiMinus E).comp' hf

/-- **The semistable locus is closed.** For every object `E`, the stability conditions in which `E`
lies in some slice, for nonzero `E` those in which it is semistable, form a closed set: it is the
locus where `φ⁻_σ(E) = φ⁺_σ(E)`. -/
theorem isClosed_setOf_exists_P (E : C) :
    IsClosed {σ : StabilityCondition v | ∃ φ, σ.slicing.P φ E} := by
  simp_rw [← Slicing.phiMinus_eq_phiPlus_iff]
  exact isClosed_eq (continuous_phiMinus E) (continuous_phiPlus E)

/-- **Local injectivity** (Bridgeland, Lemma 6.4). The central charge is injective on every set of
stability conditions whose slicings are pairwise at distance less than `1`. -/
theorem injOn_Z_of_edist_lt_one {S : Set (StabilityCondition v)}
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, edist σ.slicing τ.slicing < 1) : S.InjOn fun σ ↦ σ.Z :=
  fun σ hσ τ hτ hZ ↦ StabilityCondition.ext (congrArg PreStabilityCondition.slicing
    (σ.toPreStabilityCondition.eq_of_Z_eq_of_edist_lt_one hZ (hS σ hσ τ hτ))) hZ

/-- **The central charge is locally injective** (Bridgeland, Lemma 6.4): every stability condition
`σ` has a neighbourhood, the stability conditions whose slicings are at distance less than `1/2`
from that of `σ`, on which `τ ↦ τ.Z` is injective. -/
theorem isLocallyInjective_Z : IsLocallyInjective fun σ : StabilityCondition v ↦ σ.Z := by
  refine isLocallyInjective_iff_nhds.2 fun σ ↦ ⟨(fun τ ↦ τ.slicing) ⁻¹' Metric.eball σ.slicing 2⁻¹,
    continuous_slicing.continuousAt.preimage_mem_nhds (Metric.eball_mem_nhds _ (by simp)),
    injOn_Z_of_edist_lt_one fun τ₁ h₁ τ₂ h₂ ↦ ?_⟩
  -- both slicings are within `1/2` of that of `σ`
  calc edist τ₁.slicing τ₂.slicing ≤ edist τ₁.slicing σ.slicing + edist σ.slicing τ₂.slicing :=
        edist_triangle _ _ _
    _ < 2⁻¹ + 2⁻¹ := ENNReal.add_lt_add h₁ (by rw [edist_comm]; exact h₂)
    _ = 1 := ENNReal.inv_two_add_inv_two

end TauCeti.StabilityCondition
