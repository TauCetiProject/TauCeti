/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Frame.Basic
public import TauCeti.Analysis.Normed.Module.Plucker
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Comparison of Plücker norms for frames

A comparison at one map where the first norm is positive holds at every linear map.
-/

public section

open Set Module Submodule

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ} {D : Set (ι → ℝ)}
  {W : Submodule ℝ (ι → ℝ)} {v : Fin k → ι → ℝ} {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

/-- A factor `C` that bounds the first positive norm by the second at `T` also
bounds the first norm by the second at every linear map `U`. -/
theorem IsFrame.le_mul {C : ℝ} {n : ℕ} {w : Fin n → ι → ℝ}
    (hv : IsFrame D W v) (hw : IsFrame D W w)
    (hp : 0 < ‖plucker (T ∘ v)‖) (hle : ‖plucker (T ∘ v)‖ ≤ C * ‖plucker (T ∘ w)‖)
    (U : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : ‖plucker (U ∘ v)‖ ≤ C * ‖plucker (U ∘ w)‖ := by
  have hkn := hv.finrank_eq.symm.trans hw.finrank_eq
  subst n
  have hs : range w ⊆ span ℝ (range v) := by
    rw [hv.span_eq, ← hw.span_eq]
    exact subset_span
  obtain ⟨c, hc⟩ := exists_plucker_eq_smul hs
  rw [hc, norm_smul, ← mul_assoc] at hle
  rw [hc, norm_smul, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_of_le_mul_right₀ hp hle)

end TauCeti
