/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests

/-!
# Fields of vectors orthogonal to the eigenvectors of a compact self-adjoint operator

By the spectral theorem, a vector orthogonal to every eigenvector of a compact self-adjoint
operator `K` on a Hilbert space vanishes. This file proves the almost everywhere version: a
strongly measurable field of vectors `s ↦ U s` for which, for each eigenvector `v` of `K`, the
function `⟪v, U s⟫` vanishes almost everywhere, vanishes almost everywhere. The exceptional null
set is allowed to depend on `v`, and `K` may have uncountably many eigenvectors. It is the case of
the set of eigenvectors in `TauCeti.ae_eq_zero_of_forall_mem_inner`.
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
  refine ae_eq_zero_of_forall_mem_inner (S := {v | ∃ κ : 𝕜, K v = κ • v}) (eq_bot_iff.2 ?_) hU
    fun v ⟨κ, hv⟩ ↦ hev κ v hv
  rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hKs]
  exact Submodule.orthogonal_le <| iSup_le fun κ v hv ↦
    Submodule.subset_span ⟨κ, End.mem_eigenspace_iff.1 hv⟩

end TauCeti
