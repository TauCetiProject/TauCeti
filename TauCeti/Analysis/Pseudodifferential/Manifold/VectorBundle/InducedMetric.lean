/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.InducedMetric.Basic

/-!
# Classical pseudodifferential operators on the copy carrying an induced metric

Let `M` be a manifold modelled on `ℝⁿ`, `E` a smooth complex vector bundle over `M`, and
`Φ x : E x ≃L[ℂ] E' x` an isomorphism onto the fibres of a bundle `E'` of complex inner product
spaces, which induces a Hermitian metric on the copy `TauCeti.WithInducedMetric Φ` of `E`. The
identification of the smooth sections of `E` with those of the copy
(`TauCeti.WithInducedMetric.contMDiffSectionEquiv`) and its inverse are classical
pseudodifferential operators of order `0`. Hence reading an operator on the sections of the copy
keeps it classical of the same order, as needed to realize it in `L²` for the induced metric.

## Main results

All in the namespace `TauCeti.WithInducedMetric`:

* `contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators_zero`,
  `contMDiffSectionEquiv_symm_mem_sectionClassicalPseudodifferentialOperators_zero`: the
  identification with the copy and its inverse have order `0`.
* `conj_contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators`: the
  identification conjugates classical operators of order `m` to classical operators of order `m`.
* `contMDiffSectionEquiv_symm_trans_mem_sectionClassicalPseudodifferentialOperators_zero`,
  `contMDiffSectionEquiv_symm_trans_symm_mem_sectionClassicalPseudodifferentialOperators_zero`:
  an invertible operator of order `0` out of `Γ(E)`, read on the sections of the copy, and its
  inverse have order `0`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.WithInducedMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E E' : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {Φ : ∀ x, E x ≃L[ℂ] E' x}

variable (Φ) in
/-- The identification of the smooth sections of `E` with those of the copy carrying the metric
induced by `Φ` has order `0`. -/
theorem contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators_zero :
    (contMDiffSectionEquiv (V := V) 𝓘(ℝ, CoordinateSpace n) Φ ∞ :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric Φ⟯) ∈
      sectionClassicalPseudodifferentialOperators 0 := by
  simpa using mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (k := 0) (contMDiffSectionEquiv_mem_differentialOperators Φ)

variable (Φ) in
/-- The identification of the smooth sections of the copy carrying the metric induced by `Φ` with
those of `E` has order `0`. -/
theorem contMDiffSectionEquiv_symm_mem_sectionClassicalPseudodifferentialOperators_zero :
    ((contMDiffSectionEquiv (V := V) 𝓘(ℝ, CoordinateSpace n) Φ ∞).symm :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric Φ⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 := by
  simpa using mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (k := 0) (contMDiffSectionEquiv_symm_mem_differentialOperators Φ)

/-- The identification of the smooth sections of `E` with those of the copy carrying the metric
induced by `Φ` conjugates classical operators of order `m` to classical operators of order `m`. -/
theorem conj_contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators
    [FiniteDimensional ℂ V] {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) Φ ∞).conj P ∈
      sectionClassicalPseudodifferentialOperators m :=
  conj_mem_sectionClassicalPseudodifferentialOperators hP _
    (contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators_zero Φ)
    (contMDiffSectionEquiv_symm_mem_sectionClassicalPseudodifferentialOperators_zero Φ)

variable [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- If `G : Γ(E) ≃ Γ(F)` has order `0`, then so has `G` read on the sections of the copy carrying
the metric induced by `Φ`. -/
theorem contMDiffSectionEquiv_symm_trans_mem_sectionClassicalPseudodifferentialOperators_zero
    (hG : (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators 0) :
    (((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) Φ ∞).symm.trans G :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric Φ⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈ sectionClassicalPseudodifferentialOperators 0) := by
  simpa using comp_mem_sectionClassicalPseudodifferentialOperators hG
    (contMDiffSectionEquiv_symm_mem_sectionClassicalPseudodifferentialOperators_zero Φ)

/-- If the inverse of `G : Γ(E) ≃ Γ(F)` has order `0`, then so has the inverse of `G` read on the
sections of the copy carrying the metric induced by `Φ`. -/
theorem contMDiffSectionEquiv_symm_trans_symm_mem_sectionClassicalPseudodifferentialOperators_zero
    (hG' : (G.symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0) :
    ((((contMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) Φ ∞).symm.trans G).symm :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, WithInducedMetric Φ⟯) ∈
      sectionClassicalPseudodifferentialOperators 0) := by
  simpa using comp_mem_sectionClassicalPseudodifferentialOperators
    (contMDiffSectionEquiv_mem_sectionClassicalPseudodifferentialOperators_zero Φ) hG'

end TauCeti.WithInducedMetric
