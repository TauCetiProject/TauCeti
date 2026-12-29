/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Frame.Basic
public import TauCeti.Analysis.Normed.Module.Plucker

/-!
# Comparison of Plücker norms for frames

Suppose two frames span the same subspace. A comparison of their Plücker norms at one
linear map where the first norm is positive holds at every linear map.
-/

public section

open Set Module Submodule

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ} {D : Set (ι → ℝ)}
  {W : Submodule ℝ (ι → ℝ)} {v : Fin k → ι → ℝ} {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

/-- Suppose `v` and `w` are frames that span the same subspace. If the Plücker norm of
`T ∘ v` is positive and at most `C` times that of `T ∘ w`, the same upper bound
holds with any linear map `U` in place of `T`. -/
theorem IsFrame.norm_plucker_comp_le_mul {C : ℝ} {n : ℕ} {w : Fin n → ι → ℝ}
    (hv : IsFrame D W v) (hw : IsFrame D W w)
    (hp : 0 < ‖plucker (T ∘ v)‖) (hle : ‖plucker (T ∘ v)‖ ≤ C * ‖plucker (T ∘ w)‖)
    (U : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : ‖plucker (U ∘ v)‖ ≤ C * ‖plucker (U ∘ w)‖ := by
  have hkn := hv.finrank_eq.symm.trans hw.finrank_eq
  subst n
  have hs : range w ⊆ span ℝ (range v) := by
    rw [hv.span_eq, ← hw.span_eq]
    exact subset_span
  exact norm_plucker_comp_le_mul_of_le_mul hs hp hle U

end TauCeti
