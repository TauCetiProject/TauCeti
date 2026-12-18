/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.RingTheory.Derivation.DifferentialOperator
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
public import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Transport of sections to a bundle with a chosen fibre metric

For a continuous Riemannian metric `g` on a real vector bundle `E`, the copy
`TauCeti.WithFiberMetric g` has the same bundle charts as `E`. It inherits any `C^n` vector
bundle structure on `E`. When `g` itself is `C^n`, the copy is a `C^n` Riemannian bundle.

Even for continuous `g`, the fibrewise identity `TauCeti.WithFiberMetric.toWithFiberMetric`
identifies the `C^n` sections of the two bundles (`TauCeti.WithFiberMetric.contMDiffSectionEquiv`).
Both directions preserve closed supports and are differential operators of order zero. This
lets us transport operators and their compactly supported test sections to the bundle on which
`g` supplies the inner product, for example when taking formal adjoints.
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.WithFiberMetric

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ∞ω}

/-- The copy carrying a `C^n` metric is a `C^n` Riemannian bundle. -/
instance (g : ContMDiffRiemannianMetric IB n F E) :
    let := VectorBundle.isTopologicalAddGroup ℝ F E
    let := VectorBundle.continuousSMul ℝ F E
    IsContMDiffRiemannianBundle IB n F (WithFiberMetric g.toContinuousRiemannianMetric) := by
  intro _ _
  -- The copy unfolds to `E` with its original fibre operations and topology. Its
  -- `RiemannianBundle` instance unfolds to `⟨g.toRiemannianMetric⟩`, so Mathlib's instance
  -- for `E` uses definitionally the same inner products.
  exact Bundle.instIsContMDiffRiemannianBundle g

variable (g : ContinuousRiemannianMetric F E)

/-- The copy carrying a metric inherits the `C^n` vector-bundle structure of `E`. -/
instance [ContMDiffVectorBundle n F E IB] :
    ContMDiffVectorBundle n F (WithFiberMetric g) IB :=
  inferInstanceAs (ContMDiffVectorBundle n F E IB)

/-- Fibrewise transport identifies `C^n` sections of `E` with `C^n` sections of the copy
carrying the metric `g`. -/
def contMDiffSectionEquiv : Cₛ^n⟮IB; F, E⟯ ≃ₗ[ℝ] Cₛ^n⟮IB; F, WithFiberMetric g⟯ :=
  -- The copy has definitionally the same total space, charts and fibre operations as `E`.
  LinearEquiv.refl ℝ Cₛ^n⟮IB; F, E⟯

/-- Transport of a section evaluates fibrewise by `toWithFiberMetric`. -/
@[simp]
theorem contMDiffSectionEquiv_apply (s : Cₛ^n⟮IB; F, E⟯) (b : B) :
    contMDiffSectionEquiv g s b = toWithFiberMetric g b (s b) :=
  (toWithFiberMetric_apply g b (s b)).symm

/-- Inverse transport of a section evaluates fibrewise by the inverse of `toWithFiberMetric`. -/
@[simp]
theorem contMDiffSectionEquiv_symm_apply (s : Cₛ^n⟮IB; F, WithFiberMetric g⟯) (b : B) :
    (contMDiffSectionEquiv g).symm s b = (toWithFiberMetric g b).symm (s b) :=
  (toWithFiberMetric_symm_apply g b (s b)).symm

/-- Transport of a section preserves its closed support. -/
@[simp]
theorem tsupport_contMDiffSectionEquiv (s : Cₛ^n⟮IB; F, E⟯) :
    (contMDiffSectionEquiv g s).tsupport = s.tsupport := by
  simp only [ContMDiffSection.tsupport_def, contMDiffSectionEquiv_apply,
    EmbeddingLike.map_ne_zero_iff]

/-- Inverse transport of a section preserves its closed support. -/
@[simp]
theorem tsupport_contMDiffSectionEquiv_symm (s : Cₛ^n⟮IB; F, WithFiberMetric g⟯) :
    ((contMDiffSectionEquiv g).symm s).tsupport = s.tsupport := by
  rw [← tsupport_contMDiffSectionEquiv g, LinearEquiv.apply_symm_apply]

-- Both directions are the identity on sections, and the two actions of functions coincide
-- definitionally because they use the same pointwise scalar multiplication.
/-- Transport to the copy carrying `g` is a differential operator of order zero. -/
theorem contMDiffSectionEquiv_mem_differentialOperators :
    (contMDiffSectionEquiv (IB := IB) (n := n) g).toLinearMap ∈
      differentialOperators ℝ C^n⟮IB, B; ℝ⟯ Cₛ^n⟮IB; F, E⟯ Cₛ^n⟮IB; F, WithFiberMetric g⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun _ _ ↦ rfl

/-- Inverse transport from the copy carrying `g` is a differential operator of order zero. -/
theorem contMDiffSectionEquiv_symm_mem_differentialOperators :
    (contMDiffSectionEquiv (IB := IB) (n := n) g).symm.toLinearMap ∈
      differentialOperators ℝ C^n⟮IB, B; ℝ⟯ Cₛ^n⟮IB; F, WithFiberMetric g⟯ Cₛ^n⟮IB; F, E⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun _ _ ↦ rfl

end TauCeti.WithFiberMetric
