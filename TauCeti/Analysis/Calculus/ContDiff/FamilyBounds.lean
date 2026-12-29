/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Compactness.Normed

/-!
# Uniform `C²` bounds for families of maps of compact support

A family of maps `f_p : E → F` which is `C²` jointly in `(p, y)` and vanishes off a compact set of
`y` independent of `p` is bounded, with bounded and Lipschitz derivatives in `y`, uniformly in `p`,
as soon as all the maps of the family occur for `p` in a compact set
(`ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv`). This covers families that are periodic
in a real parameter `p`, whose maps all occur over one period, and families of maps on a cylinder
that are periodic in one variable and constant near the ends in the other.
-/

public section

open Filter Function Set
open scoped NNReal

variable {𝕜 P E F : Type*} [RCLike 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Uniform `C²` bounds for families of compact support.** Let `f_p` be a family of maps `E → F`
that is `C²` jointly in `(p, y)` and zero off a compact set `S` independent of `p`, and suppose that
every map of the family is `f_p` for some `p` in a compact set `Q`. Then the maps `f_p` are bounded,
with bounded and Lipschitz derivatives, uniformly in `p`. -/
theorem ContDiff.exists_forall_norm_le_and_lipschitzWith_fderiv {f : P → E → F}
    (hf : ContDiff 𝕜 2 (uncurry f)) {Q : Set P} (hQ : IsCompact Q)
    (hfQ : ∀ p, ∃ p' ∈ Q, f p' = f p) {S : Set E} (hS : IsCompact S)
    (h0 : ∀ p, ∀ y ∉ S, f p y = 0) :
    ∃ C : ℝ≥0, ∀ p, (∀ y, ‖f p y‖ ≤ C) ∧ (∀ y, ‖fderiv 𝕜 (f p) y‖ ≤ C) ∧
      LipschitzWith C (fderiv 𝕜 (f p)) := by
  have hf' : ContDiff 𝕜 1 (uncurry fun p ↦ fderiv 𝕜 (f p)) :=
    ContDiff.fderiv (f := fun q : P × E ↦ f q.1) (m := 2) (n := 1)
      (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by norm_num)
  -- The derivatives vanish off `S` too, as `S` is closed.
  have h0' (p : P) (y : E) (hy : y ∉ S) : fderiv 𝕜 (f p) y = 0 :=
    fderiv_of_notMem_tsupport 𝕜 fun h ↦
      hy (closure_minimal (support_subset_iff'.2 (h0 p)) hS.isClosed h)
  have h0'' (p : P) (y : E) (hy : y ∉ S) : fderiv 𝕜 (fderiv 𝕜 (f p)) y = 0 :=
    fderiv_of_notMem_tsupport 𝕜 fun h ↦
      hy (closure_minimal (support_subset_iff'.2 (h0' p)) hS.isClosed h)
  have hSc : ∀ᶠ z : P × E in comap Prod.snd (cocompact E), z.2 ∉ S :=
    preimage_mem_comap hS.compl_mem_cocompact
  obtain ⟨C₀, hC₀⟩ := hQ.exists_forall_norm_le_of_eventually_eq_zero hf.continuous.continuousOn
    (hSc.mono fun z ↦ h0 z.1 z.2)
  obtain ⟨C₁, hC₁⟩ := hQ.exists_forall_norm_le_of_eventually_eq_zero hf'.continuous.continuousOn
    (hSc.mono fun z ↦ h0' z.1 z.2)
  have hf'' : Continuous (uncurry fun p ↦ fderiv 𝕜 (fderiv 𝕜 (f p))) :=
    TauCeti.continuous_fderiv_slice_right (f := fun p ↦ fderiv 𝕜 (f p)) hf'
  obtain ⟨C₂, hC₂⟩ := hQ.exists_forall_norm_le_of_eventually_eq_zero
    (H := E →L[𝕜] E →L[𝕜] F) hf''.continuousOn (hSc.mono fun z ↦ h0'' z.1 z.2)
  have hle {a : ℝ} (ha : a ≤ max C₀ (max C₁ C₂)) : a ≤ (max C₀ (max C₁ C₂)).toNNReal :=
    ha.trans (Real.le_coe_toNNReal _)
  refine ⟨(max C₀ (max C₁ C₂)).toNNReal, fun p ↦ ?_⟩
  -- Every map of the family occurs for a parameter in `Q`.
  obtain ⟨p', hp', h⟩ := hfQ p
  rw [← h]
  exact ⟨fun y ↦ hle ((hC₀ p' hp' y).trans (by simp)),
    fun y ↦ hle ((hC₁ p' hp' y).trans (by simp)),
    lipschitzWith_of_nnNorm_fderiv_le (𝕜 := 𝕜)
      ((hf'.comp (contDiff_prodMk_right p')).differentiable one_ne_zero)
      fun y ↦ NNReal.coe_le_coe.1 (hle ((hC₂ p' hp' y).trans (by simp)))⟩
