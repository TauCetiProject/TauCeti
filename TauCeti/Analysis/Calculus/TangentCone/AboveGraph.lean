/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tangent cones of sets lying above a graph

At a point on a differentiable graph, the positive tangent cone of a locally one-sided set lies
in the corresponding tangent half-space. A linear subspace of the cone lies in the tangent
graph. If it has full dimension relative to the graph, equality follows.

## References

* O. Chodosh, *Introduction to minimal surfaces*, proof of Theorem 32.5.
-/

public section

open Filter Set
open scoped Topology

/-- **Blow-up limits lie in the positive tangent cone.** If `z n ∈ S` eventually, `λ n → 0⁺` and
`(λ n)⁻¹ • (z n - x) → w`, then `w` belongs to the positive tangent cone of `S` at `x`. -/
theorem mem_posTangentConeAt_of_tendsto_inv_smul {P α : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {S : Set P} {x w : P} {l : Filter α} [l.NeBot] {lam : α → ℝ}
    {z : α → P} (hlam : Tendsto lam l (𝓝[>] 0)) (hz : ∀ᶠ n in l, z n ∈ S)
    (hw : Tendsto (fun n ↦ (lam n)⁻¹ • (z n - x)) l (𝓝 w)) : w ∈ posTangentConeAt S x := by
  have hpos : ∀ᶠ n in l, 0 < lam n := hlam.eventually self_mem_nhdsWithin
  have hlam0 : Tendsto lam l (𝓝 0) := hlam.mono_right nhdsWithin_le_nhds
  refine mem_tangentConeAt_of_seq l (fun n ↦ (lam n)⁻¹.toNNReal) (fun n ↦ z n - x) ?_
    (hz.mono fun n hn ↦ by simpa using hn) ?_
  · have h := hlam0.smul hw
    rw [zero_smul] at h
    refine h.congr' (hpos.mono fun n hn ↦ ?_)
    simp only
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · refine hw.congr' (hpos.mono fun n hn ↦ ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 hn.le)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (E × ℝ)} {v : E → ℝ}
  {L : E →L[ℝ] ℝ} {a : E}

/-- At a point of a differentiable graph, positive tangent vectors to a set locally above the
graph lie in the half-space above the graph of its derivative. -/
theorem HasFDerivAt.le_snd_of_mem_posTangentConeAt (hv : HasFDerivAt v L a)
    (hS : ∀ᶠ z in 𝓝[S] (a, v a), v z.1 ≤ z.2) {w : E × ℝ} (hw : w ∈ posTangentConeAt S (a, v a)) :
    L w.1 ≤ w.2 := by
  have hmax : IsLocalMaxOn (fun z : E × ℝ ↦ v z.1 - z.2) S (a, v a) :=
    hS.mono fun z hz ↦ by simpa only [sub_self, sub_nonpos] using hz
  have hF : HasFDerivAt (fun z : E × ℝ ↦ v z.1 - z.2)
      (L.comp (ContinuousLinearMap.fst ℝ E ℝ) - ContinuousLinearMap.snd ℝ E ℝ) (a, v a) :=
    (hv.comp (a, v a) hasFDerivAt_fst).sub hasFDerivAt_snd
  have h := hmax.hasFDerivWithinAt_nonpos hF.hasFDerivWithinAt hw
  simpa [sub_nonpos] using h

/-- If a set locally lies above a differentiable graph, each linear subspace of its positive
tangent cone at a point of contact is contained in the graph of the derivative. -/
theorem HasFDerivAt.le_graph_of_subset_posTangentConeAt (hv : HasFDerivAt v L a)
    (hS : ∀ᶠ z in 𝓝[S] (a, v a), v z.1 ≤ z.2) {P : Submodule ℝ (E × ℝ)}
    (hP : (P : Set (E × ℝ)) ⊆ posTangentConeAt S (a, v a)) :
    P ≤ (L : E →ₗ[ℝ] ℝ).graph := by
  intro w hw
  have h₁ := hv.le_snd_of_mem_posTangentConeAt hS (hP hw)
  have h₂ := hv.le_snd_of_mem_posTangentConeAt hS (hP (P.neg_mem hw))
  rw [Prod.fst_neg, Prod.snd_neg, map_neg] at h₂
  rw [LinearMap.mem_graph_iff, ContinuousLinearMap.coe_coe]
  linarith

/-- A full-dimensional linear subspace of the positive tangent cone of a locally one-sided
set equals the tangent graph at the point of contact. -/
theorem HasFDerivAt.eq_graph_of_subset_posTangentConeAt [FiniteDimensional ℝ E]
    (hv : HasFDerivAt v L a) (hS : ∀ᶠ z in 𝓝[S] (a, v a), v z.1 ≤ z.2) {P : Submodule ℝ (E × ℝ)}
    (hP : (P : Set (E × ℝ)) ⊆ posTangentConeAt S (a, v a))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) : P = (L : E →ₗ[ℝ] ℝ).graph := by
  refine Submodule.eq_of_le_of_finrank_eq (hv.le_graph_of_subset_posTangentConeAt hS hP) ?_
  rw [hdim, LinearMap.graph_eq_range_prod, LinearMap.finrank_range_of_inj]
  intro x y h
  simpa using congrArg Prod.fst h

/-- A full-dimensional plane obtained as a blow-up of a set locally above a differentiable graph
equals the tangent graph. Each vector of the plane must be the limit of some sequence of
rescaled points belonging eventually to the set. -/
theorem HasFDerivAt.eq_graph_of_forall_tendsto_inv_smul [FiniteDimensional ℝ E]
    (hv : HasFDerivAt v L a) (hS : ∀ᶠ z in 𝓝[S] (a, v a), v z.1 ≤ z.2) {P : Submodule ℝ (E × ℝ)}
    (hP : ∀ w ∈ P, ∃ (lam : ℕ → ℝ) (z : ℕ → E × ℝ), Tendsto lam atTop (𝓝[>] 0) ∧
      (∀ᶠ n in atTop, z n ∈ S) ∧ Tendsto (fun n ↦ (lam n)⁻¹ • (z n - (a, v a))) atTop (𝓝 w))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) : P = (L : E →ₗ[ℝ] ℝ).graph := by
  refine hv.eq_graph_of_subset_posTangentConeAt hS (fun w hw ↦ ?_) hdim
  obtain ⟨lam, z, hlam, hz, hzw⟩ := hP w hw
  exact mem_posTangentConeAt_of_tendsto_inv_smul hlam hz hzw
