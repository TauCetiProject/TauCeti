/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# The rank of a span and independent vectors of the spanning set

Over a division ring, a set `s` contains `n` linearly independent vectors exactly when the rank of
its span, a cardinal, is at least `n` (`Submodule.le_rank_span_iff_exists_linearIndependent`). The
span may have infinite rank. The version with `Module.finrank`, for a finite span, is
`Submodule.le_finrank_span_iff_exists_linearIndependent`.
-/

public section

namespace Submodule

/-- A set spans a subspace of rank at least `n`, possibly infinite, exactly when it contains `n`
linearly independent vectors. -/
theorem le_rank_span_iff_exists_linearIndependent {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {s : Set E} {n : ℕ} :
    (n : Cardinal) ≤ Module.rank 𝕜 (span 𝕜 s) ↔
      ∃ v : Fin n → E, LinearIndependent 𝕜 v ∧ ∀ i, v i ∈ s := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hvs⟩ ↦
    Module.le_rank_iff.2 ⟨fun i ↦ ⟨v i, subset_span (hvs i)⟩, .of_comp (span 𝕜 s).subtype hv⟩⟩
  obtain ⟨b, hbs, hbspan, hb⟩ := exists_linearIndependent 𝕜 s
  rw [← hbspan, rank_span_set hb, ← Cardinal.lift_mk_fin, ← Cardinal.lift_uzero (Cardinal.mk b),
    Cardinal.lift_mk_le'] at h
  obtain ⟨e⟩ := h
  exact ⟨_, hb.comp _ e.injective, fun i ↦ hbs (e i).property⟩

end Submodule
