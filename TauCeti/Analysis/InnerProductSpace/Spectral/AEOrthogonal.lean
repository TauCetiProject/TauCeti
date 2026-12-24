/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Fields of vectors orthogonal to the eigenvectors of a compact self-adjoint operator

By the spectral theorem, a vector orthogonal to every eigenvector of a compact self-adjoint
operator `K` on a Hilbert space vanishes. This file proves the almost everywhere version: a
strongly measurable field of vectors `s ↦ U s` for which, for each eigenvector `v` of `K`, the
function `⟪v, U s⟫` vanishes almost everywhere, vanishes almost everywhere. The exceptional null
set is allowed to depend on `v`, and `K` may have uncountably many eigenvectors.
-/

public section

open Filter MeasureTheory Module
open scoped InnerProductSpace Topology

namespace TauCeti

variable {α 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {m : MeasurableSpace α} {μ : Measure α}

/-- An almost everywhere strongly measurable field of vectors which is almost everywhere
orthogonal to each eigenvector of a compact self-adjoint operator, including those of eigenvalue
zero, vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_inner_eigenvector_ae_eq_zero {K : H →L[𝕜] H}
    (hK : IsCompactOperator K) (hKs : (K : H →ₗ[𝕜] H).IsSymmetric) {U : α → H}
    (hU : AEStronglyMeasurable U μ)
    (hev : ∀ (κ : 𝕜) (v : H), K v = κ • v → (fun s ↦ ⟪v, U s⟫_𝕜) =ᵐ[μ] 0) : U =ᵐ[μ] 0 := by
  -- The vectors orthogonal to almost every value of `U` form a closed subspace; it contains
  -- every eigenspace of `K`.
  have hsup (v : H) (hv : v ∈ ⨆ κ, End.eigenspace (K : H →ₗ[𝕜] H) κ) :
      (fun s ↦ ⟪v, U s⟫_𝕜) =ᵐ[μ] 0 := by
    induction hv using Submodule.iSup_induction' with
    | mem κ v hv => exact hev κ v (End.mem_eigenspace_iff.1 hv)
    | zero => exact .of_forall fun s ↦ inner_zero_left _
    | add v w _ _ hv hw =>
      filter_upwards [hv, hw] with s h₁ h₂
      rw [inner_add_left, h₁, h₂, Pi.zero_apply, add_zero]
  have hdense : (⨆ κ, End.eigenspace (K : H →ₗ[𝕜] H) κ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.2 <|
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hKs
  have hall (v : H) : (fun s ↦ ⟪v, U s⟫_𝕜) =ᵐ[μ] 0 := by
    have hv : v ∈ (⨆ κ, End.eigenspace (K : H →ₗ[𝕜] H) κ).topologicalClosure :=
      hdense ▸ Submodule.mem_top
    obtain ⟨w, hw, hwv⟩ := mem_closure_iff_seq_limit.1 hv
    filter_upwards [ae_all_iff.2 fun n ↦ hsup (w n) (hw n)] with s hs
    exact tendsto_nhds_unique (hwv.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr fun n ↦ (hs n).symm)
  -- The values of `U` lie almost everywhere in a separable set, where countably many vectors
  -- separate the points.
  obtain ⟨t, ht, hUt⟩ := hU.isSeparable_ae_range
  refine ae_eq_zero_of_forall_dual_of_isSeparable 𝕜 ht (fun L ↦ ?_) hUt
  filter_upwards [hall ((InnerProductSpace.toDual 𝕜 H).symm L)] with s hs
  simpa using hs

end TauCeti
