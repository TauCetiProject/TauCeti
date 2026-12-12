/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Riemannian metrics on open coordinate domains

Symmetric positive-definite coefficient functions on an open subset of a
finite-dimensional normed space define bundled Riemannian metrics of the same regularity.
For regularity at most `∞`, a bundled metric also determines coefficient functions of
that regularity on the coordinate domain.
-/

public noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Keep instance search through the two layers of operator norms short.
private local instance : SeminormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold

variable {U : Opens E} {n : ℕ∞ω}
  {g : E → E →L[ℝ] E →L[ℝ] ℝ}

section

variable [FiniteDimensional ℝ E]

/-- Smooth positive-definite symmetric coefficients on an open subset of a finite-dimensional
normed space define a Riemannian metric there. -/
noncomputable def ofContDiffOnBilin (hg : ContDiffOn ℝ n g (U : Set E))
    (hsymm : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (TangentSpace 𝓘(ℝ, E) : U → Type _) := by
  let b : BilinearSection 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : U → Type _) ℝ n :=
    ⟨fun x ↦ g x, fun x ↦ contMDiffAt_section_opens_model_space_iff.mpr
      (hg.contMDiff_comp_subtypeVal (U := U) x)⟩
  exact ofPositiveDefiniteSection b
    ((mem_positiveDefiniteBilinearSections b).mpr
      ⟨(mem_symmetricBilinearSections b).mpr fun x u v ↦ hsymm x x.property u v,
        fun x v hv ↦ hpos x x.property v hv⟩)

/-- The bilinear pairing of the constructed metric is its given coefficient form. -/
theorem ofContDiffOnBilin_inner_eq (hg : ContDiffOn ℝ n g (U : Set E))
    (hsymm : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v) (x : U) :
    (ofContDiffOnBilin hg hsymm hpos).inner x = g x := by
  ext u v
  rw [ofContDiffOnBilin, ofPositiveDefiniteSection_inner]
  rfl

/-- The Riemannian metric built from coefficients pairs tangent vectors using those coefficients. -/
@[simp]
theorem ofContDiffOnBilin_inner (hg : ContDiffOn ℝ n g (U : Set E))
    (hsymm : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v)
    (x : U) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (ofContDiffOnBilin hg hsymm hpos).inner x u v = g x u v := by
  exact congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B u v)
    (ofContDiffOnBilin_inner_eq hg hsymm hpos x)

end

/-- Coefficients representing a metric in the inherited coordinates have the regularity of
the metric on their domain. -/
theorem contDiffOn_of_inner_eq [ENat.LEInfty n]
    (q : ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (TangentSpace 𝓘(ℝ, E) : U → Type _))
    (h : ∀ y : U, q.inner y = g y) : ContDiffOn ℝ n g (U : Set E) := by
  intro x hx
  let p : U := ⟨x, hx⟩
  have hc := q.toNondegenerateMetric.contDiffOn_chartMetric p
  rw [Opens.extChartAt_opens_target] at hc
  have heq (y : E) (hy : y ∈ U) : g y = q.toNondegenerateMetric.chartMetric p y :=
    (h ⟨y, hy⟩).symm.trans (q.chartMetric_opens_model_space p hy).symm
  exact (hc.congr heq) x hx

end Bundle.ContMDiffRiemannianMetric
