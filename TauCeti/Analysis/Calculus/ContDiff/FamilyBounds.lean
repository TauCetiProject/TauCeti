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

open Function Set
open scoped NNReal

variable {𝕜 P E F : Type*} [RCLike 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous family of maps `g_p` that vanishes off a compact set, and all of whose maps occur
for `p` in a compact set, is bounded. -/
private theorem exists_forall_norm_le_of_isCompact {P E F : Type*} [TopologicalSpace P]
    [TopologicalSpace E] [NormedAddCommGroup F] {g : P → E → F} (hg : Continuous (uncurry g))
    {Q : Set P} (hQ : IsCompact Q) (hgQ : ∀ p, ∃ p' ∈ Q, g p' = g p) {S : Set E}
    (hS : IsCompact S) (h0 : ∀ p, ∀ y ∉ S, g p y = 0) : ∃ C : ℝ≥0, ∀ p y, ‖g p y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hQ.prod hS).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C.toNNReal, fun p y ↦ ?_⟩
  by_cases hy : y ∈ S
  · obtain ⟨p', hp', h⟩ := hgQ p
    exact h ▸ (hC (p', y) ⟨hp', hy⟩).trans (Real.le_coe_toNNReal C)
  · simp [h0 p y hy]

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
  have hfQ' (p : P) : ∃ p' ∈ Q, fderiv 𝕜 (f p') = fderiv 𝕜 (f p) :=
    (hfQ p).imp fun p' h ↦ ⟨h.1, by rw [h.2]⟩
  -- The derivatives vanish off `S` too, as `S` is closed.
  have h0' (p : P) (y : E) (hy : y ∉ S) : fderiv 𝕜 (f p) y = 0 :=
    fderiv_of_notMem_tsupport 𝕜 fun h ↦
      hy (closure_minimal (support_subset_iff'.2 (h0 p)) hS.isClosed h)
  obtain ⟨C₀, hC₀⟩ := exists_forall_norm_le_of_isCompact hf.continuous hQ hfQ hS h0
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_le_of_isCompact hf'.continuous hQ hfQ' hS h0'
  have hf'' : Continuous (uncurry fun p ↦ fderiv 𝕜 (fderiv 𝕜 (f p))) :=
    TauCeti.continuous_fderiv_slice_right (f := fun p ↦ fderiv 𝕜 (f p)) hf'
  obtain ⟨C₂, hC₂⟩ := exists_forall_norm_le_of_isCompact (F := E →L[𝕜] E →L[𝕜] F) hf'' hQ
    (fun p ↦ (hfQ' p).imp fun p' h ↦ ⟨h.1, by rw [h.2]⟩) hS
    fun p y hy ↦ fderiv_of_notMem_tsupport 𝕜 fun h ↦
      hy (closure_minimal (support_subset_iff'.2 (h0' p)) hS.isClosed h)
  have hL (p : P) : LipschitzWith C₂ (fderiv 𝕜 (f p)) :=
    lipschitzWith_of_nnNorm_fderiv_le (𝕜 := 𝕜)
      ((hf'.comp (contDiff_prodMk_right p)).differentiable one_ne_zero)
      fun y ↦ NNReal.coe_le_coe.1 (hC₂ p y)
  exact ⟨C₀ ⊔ (C₁ ⊔ C₂), fun p ↦ ⟨fun y ↦ (hC₀ p y).trans (NNReal.coe_le_coe.2 le_sup_left),
    fun y ↦ (hC₁ p y).trans (NNReal.coe_le_coe.2 (le_sup_left.trans le_sup_right)),
    (hL p).weaken (le_sup_right.trans le_sup_right)⟩⟩
