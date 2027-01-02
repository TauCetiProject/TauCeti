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
For any fixed linear map we can also select a frame that minimizes the ceiling of
the Plücker norm.
-/

public section

open Set Module Submodule

namespace TauCeti

variable {K ι : Type*} [NormedField K] [Fintype ι] [LinearOrder ι]
  {k : ℕ} {D : Set (ι → K)}
  {W : Submodule K (ι → K)} {v : Fin k → ι → K} {T : (ι → K) →ₗ[K] (ι → K)}

/-- Suppose `v` and `w` are frames that span the same subspace. If the Plücker norm of
`T ∘ v` is positive and at most `C` times that of `T ∘ w`, the same upper bound
holds with any linear map `U` in place of `T`. -/
theorem IsFrame.norm_plucker_comp_le_mul {C : ℝ} {n : ℕ} {w : Fin n → ι → K}
    (hv : IsFrame D W v) (hw : IsFrame D W w)
    (hp : 0 < ‖plucker (T ∘ v)‖) (hle : ‖plucker (T ∘ v)‖ ≤ C * ‖plucker (T ∘ w)‖)
    (U : (ι → K) →ₗ[K] (ι → K)) : ‖plucker (U ∘ v)‖ ≤ C * ‖plucker (U ∘ w)‖ := by
  have hkn := hv.finrank_eq.symm.trans hw.finrank_eq
  subst n
  have hs : range w ⊆ span K (range v) := by
    rw [hv.span_eq, ← hw.span_eq]
    exact subset_span
  exact norm_plucker_comp_le_mul_of_le_mul hs hp hle U

/-- At a fixed map `T`, choose a frame whose Plücker norm is at most the ceiling of the
Plücker norm of any other frame of the same subspace with vectors in `D`. -/
theorem _root_.LinearMap.exists_frame_norm_plucker_le_ceil (T : (ι → K) →ₗ[K] (ι → K))
    (hW : ∃ k : ℕ, ∃ v : Fin k → ι → K, IsFrame D W v) :
    ∃ k : ℕ, ∃ v : Fin k → ι → K, IsFrame D W v ∧
      ∀ {n : ℕ} (w : Fin n → ι → K), IsFrame D W w →
        ‖plucker (T ∘ v)‖ ≤ (⌈‖plucker (T ∘ w)‖⌉₊ : ℝ) := by
  classical
  let P (m : ℕ) := ∃ k : ℕ, ∃ v : Fin k → ι → K, IsFrame D W v ∧ ‖plucker (T ∘ v)‖ ≤ m
  have hex : ∃ m, P m := by
    obtain ⟨k, v, hv⟩ := hW
    exact ⟨⌈‖plucker (T ∘ v)‖⌉₊, k, v, hv, Nat.le_ceil _⟩
  obtain ⟨k, v, hv, he⟩ := Nat.find_spec hex
  refine ⟨k, v, hv, ?_⟩
  intro n w hw
  have hb : P ⌈‖plucker (T ∘ w)‖⌉₊ := ⟨n, w, hw, Nat.le_ceil _⟩
  exact he.trans (Nat.cast_le.mpr (Nat.find_min' hex hb))

end TauCeti
