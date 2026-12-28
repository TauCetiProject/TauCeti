/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Uniform bounds for families with compact support over a compact parameter set

Let `f z : E → F` be a family of maps, jointly of class `C²` in the parameter `z` and the point `y`.
If `z` runs over a compact set and the maps `f z` vanish off a common compact set, then the maps,
their derivatives and the Lipschitz constants of their derivatives are bounded uniformly in `z`.
These are the uniform bounds that a superposition operator `ξ ↦ (z ↦ f z (ξ z))` needs in order to
be strictly differentiable on a space of maps controlled in the supremum norm. For a family that is
periodic in a real parameter, see
`Function.Periodic.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact`.

## Main results

* `Continuous.exists_forall_norm_le_of_isCompact`: the bound for a jointly continuous family.
* `ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact`: the uniform bounds.
-/

public section

open Function Set Topology
open scoped NNReal

/-- A continuous family that vanishes off a compact set, over a compact parameter set, is uniformly
bounded. -/
theorem Continuous.exists_forall_norm_le_of_isCompact {P E F : Type*} [TopologicalSpace P]
    [TopologicalSpace E] [SeminormedAddCommGroup F] {g : P → E → F} (hg : Continuous (uncurry g))
    {A : Set P} (hA : IsCompact A) {S : Set E} (hS : IsCompact S)
    (h0 : ∀ z ∈ A, ∀ y ∉ S, g z y = 0) : ∃ C : ℝ≥0, ∀ z ∈ A, ∀ y, ‖g z y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hA.prod hS).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C.toNNReal, fun z hz y ↦ ?_⟩
  by_cases hy : y ∈ S
  · exact (hC (z, y) ⟨hz, hy⟩).trans (Real.le_coe_toNNReal C)
  · rw [h0 z hz y hy, norm_zero]
    exact NNReal.coe_nonneg _

/-- **Families with compact support over a compact parameter set are uniformly bounded in `C²`.**
Let `f z y` be jointly of class `C²`, and let `A` and `S` be compact sets such that `f z` vanishes
off `S` for every `z ∈ A`. Then the maps `f z` with `z ∈ A` are bounded, with bounded and Lipschitz
derivatives, by a constant independent of `z`. -/
theorem ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F} (hf : ContDiff ℝ 2 (uncurry f))
    {A : Set P} (hA : IsCompact A) {S : Set E} (hS : IsCompact S)
    (h0 : ∀ z ∈ A, ∀ y ∉ S, f z y = 0) :
    ∃ C : ℝ≥0, ∀ z ∈ A, (∀ y, ‖f z y‖ ≤ C) ∧ (∀ y, ‖fderiv ℝ (f z) y‖ ≤ C) ∧
      LipschitzWith C (fderiv ℝ (f z)) := by
  have hf₁ : ContDiff ℝ 1 (uncurry fun z ↦ fderiv ℝ (f z)) := contDiff_iff_contDiffAt.2 fun _ ↦
    hf.contDiffAt.fderiv_slice (F := uncurry f) (by norm_num)
  have hf₂ : ContDiff ℝ 0 (uncurry fun z ↦ fderiv ℝ (fderiv ℝ (f z))) :=
    contDiff_iff_contDiffAt.2 fun _ ↦
      hf₁.contDiffAt.fderiv_slice (F := uncurry fun z ↦ fderiv ℝ (f z)) (by norm_num)
  -- The derivatives vanish off `S`, as `S` is closed.
  have h1 (z : P) (hz : z ∈ A) (y : E) (hy : y ∉ S) : fderiv ℝ (f z) y = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h ↦
      hy (closure_minimal (support_subset_iff'.2 (h0 z hz)) hS.isClosed h)
  obtain ⟨C₀, hC₀⟩ := hf.continuous.exists_forall_norm_le_of_isCompact hA hS h0
  obtain ⟨C₁, hC₁⟩ := hf₁.continuous.exists_forall_norm_le_of_isCompact hA hS h1
  obtain ⟨C₂, hC₂⟩ := hf₂.continuous.exists_forall_norm_le_of_isCompact hA hS fun z hz y hy ↦
    fderiv_of_notMem_tsupport ℝ fun h ↦
      hy (closure_minimal (support_subset_iff'.2 (h1 z hz)) hS.isClosed h)
  refine ⟨C₀ ⊔ (C₁ ⊔ C₂), fun z hz ↦ ⟨fun y ↦ (hC₀ z hz y).trans (mod_cast le_sup_left),
    fun y ↦ (hC₁ z hz y).trans (mod_cast le_sup_left.trans le_sup_right), ?_⟩⟩
  exact (lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (C := C₂)
    ((hf₁.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero)
      fun y ↦ hC₂ z hz y).weaken (le_sup_right.trans le_sup_right)
