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
import TauCeti.CategoryTheory.Triangulated.StabilityCondition.DistanceBound
import TauCeti.CategoryTheory.Triangulated.StabilityCondition.LocalInjectivity
import TauCeti.Topology.Algebra.QuadraticForm.NegDefKernel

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

Let `ℝ ⊗[ℤ] Λ` be finite-dimensional, for instance for `Λ` finitely generated. By Bayer's Lemma 2.9
(`TauCeti.PreStabilityCondition.SupportProperty.edist_slicing_le`), the central charge also controls
convergence: among stability conditions whose slicings are at distance less than `1/2` from that of
`σ`, or share a heart `P((c, c + 1])` with it, convergence to `σ` is convergence of the central
charges. So a section of the central charge map whose values are locally that close, or have a
common heart, is continuous (Bayer, Corollary 2.10). The central charge map is an embedding on every
set of stability conditions any two of which have slicings at distance less than `1/2` or a common
heart, and so it is locally an embedding.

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
* `TauCeti.StabilityCondition.tendsto_nhds_of_tendsto_Z`: convergence of central charges gives
  convergence of stability conditions, for slicings at distance less than `1/2` or with a common
  heart.
* `TauCeti.StabilityCondition.continuous_of_continuous_Z`: **Bayer, Corollary 2.10**, the resulting
  criterion for the continuity of a family of stability conditions.
* `TauCeti.StabilityCondition.isEmbedding_domRestrict_Z`: the central charge is an embedding on
  every set of stability conditions whose slicings are pairwise at distance less than `1/2` or with
  a common heart.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007), §6,
  Lemma 6.4, and the paragraph after Proposition 8.1.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), §2, the topology on `Stab_Λ(D)`, Lemma 2.9 and Corollary 2.10.
-/

public section

namespace TauCeti.StabilityCondition

open CategoryTheory Limits Topology Filter Set
open scoped TauCeti.PointwiseTopology ENNReal TensorProduct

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

section SupportProperty

variable [FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)]

/-- **Convergence of stability conditions from convergence of central charges.** Let `ℝ ⊗[ℤ] Λ` be
finite-dimensional, for instance for `Λ` finitely generated. If the central charges of `f a`
converge to that of `σ` and the slicings of `f a` are eventually at distance less than `1/2` from
that of `σ`, or have a heart `P((c, c + 1])` in common with it, then `f a` converges to `σ`. -/
theorem tendsto_nhds_of_tendsto_Z {α : Type*} {l : Filter α} {f : α → StabilityCondition v}
    {σ : StabilityCondition v} (hZ : Tendsto (fun a ↦ (f a).Z) l (𝓝 σ.Z))
    (h : ∀ᶠ a in l, edist σ.slicing (f a).slicing < 2⁻¹ ∨
      ∃ c : ℝ, σ.slicing.interval (Ioc c (c + 1)) = (f a).slicing.interval (Ioc c (c + 1))) :
    Tendsto f l (𝓝 σ) := by
  refine isInducing_Z_slicing.tendsto_nhds_iff.2 (hZ.prodMk_nhds ?_)
  obtain ⟨Q, hQ⟩ := σ.exists_supportProperty
  refine Metric.nhds_basis_closedEBall.tendsto_right_iff.2 fun ε' hε' ↦ ?_
  -- it is enough to bound the distance by some `ε ∈ (0, 1)`
  obtain ⟨ε, hε, hεε'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min hε' one_pos)
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε₁ : (ε : ℝ) < 1 := by exact_mod_cast hεε'.trans_le (min_le_right _ _)
  have hsin : 0 < Real.sin (Real.pi * ε) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  -- near `Z`, the charges are relatively close to `Z` on the cone `Q ≥ 0`
  filter_upwards [h, hZ.eventually (Q.eventually_norm_sub_le_mul_norm
    (fun x ↦ (continuous_toIntLinearMap_liftBaseChange_apply ℝ x).continuousAt)
    (mem_negDefKernelCharges.1 hQ.Z_mem_negDefKernelCharges) hsin)]
    with a ha hW
  rw [Metric.mem_closedEBall, edist_comm]
  exact (hQ.edist_slicing_le ha fun x hx ↦ by simpa using hW _ hx).trans
    (hεε'.le.trans (min_le_left _ _))

/-- **Bayer, Corollary 2.10.** Let `ℝ ⊗[ℤ] Λ` be finite-dimensional, for instance for `Λ` finitely
generated. A family `f` of stability conditions is continuous when its central charges are and, for
`y` near each `x`, the slicings of `f x` and `f y` are at distance less than `1/2` or have a common
heart `P((c, c + 1])`. In particular this applies to a section `W ↦ σ_W` of the central charge map
over a set of central charges, whose central charge is the inclusion. -/
theorem continuous_of_continuous_Z {X : Type*} [TopologicalSpace X] {f : X → StabilityCondition v}
    (hZ : Continuous fun x ↦ (f x).Z)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, edist (f x).slicing (f y).slicing < 2⁻¹ ∨
      ∃ c : ℝ, (f x).slicing.interval (Ioc c (c + 1)) = (f y).slicing.interval (Ioc c (c + 1))) :
    Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ tendsto_nhds_of_tendsto_Z (hZ.tendsto x) (h x)

/-- Let `ℝ ⊗[ℤ] Λ` be finite-dimensional, and let `S` be a set of stability conditions such that the
slicings of any two of them are at distance less than `1/2` or have a common heart `P((c, c + 1])`.
Then the central charge is a topological embedding on `S`. For instance, `S` can be the set of `τ`
whose slicings are at distance less than `1/4` from a given one, so the central charge map is
locally an embedding, or, for a fixed `c`, the set of all `τ` with a given heart `P((c, c + 1])`. -/
theorem isEmbedding_domRestrict_Z {S : Set (StabilityCondition v)}
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, edist σ.slicing τ.slicing < 2⁻¹ ∨
      ∃ c : ℝ, σ.slicing.interval (Ioc c (c + 1)) = τ.slicing.interval (Ioc c (c + 1))) :
    IsEmbedding (S.domRestrict fun σ ↦ σ.Z) := by
  refine (isInducing_iff_nhds.2 fun σ ↦ le_antisymm
    (continuous_Z.comp continuous_subtypeVal).continuousAt.tendsto.le_comap ?_).isEmbedding
  rw [nhds_subtype, ← tendsto_iff_comap]
  exact tendsto_nhds_of_tendsto_Z tendsto_comap (.of_forall fun τ ↦ hS _ σ.property _ τ.property)

end SupportProperty

end TauCeti.StabilityCondition
