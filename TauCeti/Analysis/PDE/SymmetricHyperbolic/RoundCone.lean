/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Quasilinear
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Systems whose symbol is positive exactly on the dual of a round cone

For many symmetric hyperbolic systems of physics, the symbol at a state `U` is positive
semidefinite at a covector `ζ = (ζ₀, ζ')` exactly when `c |ζ'| ≤ ζ (1, v)`, for a sound speed `c`
and a velocity `v` depending on `U`. In space dimension `n ≥ 1` the round cone of speed `c` about
`v` is then the least dominating cone: the cone of speed `c'` about `w` dominates at `U` exactly
when `c + |v - w| ≤ c'`. Both compressible Euler systems, full and barotropic, are of this kind.

## Main declarations

* `TauCeti.exists_spatial_representative`: the spatial part of a covector on `ℝ × ℝⁿ` as a vector.
* `TauCeti.QuasilinearSystem.dominates_of_posSemidef_symbol`: a sufficient condition for a round
  cone to dominate, in every space dimension.
* `TauCeti.QuasilinearSystem.dominates_iff_of_posSemidef_symbol_iff`: the dominating round cones.
-/

public section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace TauCeti

variable {n : ℕ}

/-- The spatial part of a spacetime covector is represented by a vector `k` with the same norm. -/
theorem exists_spatial_representative (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ∃ k : EuclideanSpace ℝ (Fin n), ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ = ‖k‖ ∧
      (∀ i, ζ (0, EuclideanSpace.single i 1) = k i) ∧ ∀ w, ζ (1, w) = ζ (1, 0) + ⟪k, w⟫ := by
  refine ⟨_, ((InnerProductSpace.toDual ℝ _).symm.norm_map _).symm, fun i ↦ ?_, fun w ↦ ?_⟩
  · rw [← InnerProductSpace.inner_toDual_symm_comp_inr, EuclideanSpace.inner_single_right]
    simp
  · exact InnerProductSpace.apply_eq_apply_zero_add_inner_toDual_symm_comp_inr ζ 1 w

/-- If the symbol at a state `U` is positive semidefinite at every covector `ζ` with
`c |ζ'| ≤ ζ (1, v)`, then in every space dimension the round cone of speed `c'` about `w` dominates
at `U` when `c + |v - w| ≤ c'`. -/
theorem QuasilinearSystem.dominates_of_posSemidef_symbol {N : ℕ} (Q : QuasilinearSystem n N)
    {U : EuclideanSpace ℝ (Fin N)} {c c' : ℝ} {v w : EuclideanSpace ℝ (Fin n)} (hc : 0 < c)
    (h : ∀ ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ,
      c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ ζ (1, v) → (Q.symbol U ζ).PosSemidef)
    (hle : c + ‖v - w‖ ≤ c') : Q.Dominates U c' w :=
  Dominates.mono Q ((Q.dominates_iff _ _ _).2 ⟨hc, h⟩) (by rwa [norm_sub_rev])

/-- If the symbol at a state `U` is positive semidefinite exactly at the covectors `ζ` with
`c |ζ'| ≤ ζ (1, v)`, then in space dimension `n ≥ 1` the round cone of speed `c'` about `w`
dominates at `U` exactly when `c + |v - w| ≤ c'`. -/
theorem QuasilinearSystem.dominates_iff_of_posSemidef_symbol_iff [NeZero n] {N : ℕ}
    (Q : QuasilinearSystem n N) {U : EuclideanSpace ℝ (Fin N)} {c : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hc : 0 < c)
    (h : ∀ ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ, (Q.symbol U ζ).PosSemidef ↔
      c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ ζ (1, v))
    (c' : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    Q.Dominates U c' w ↔ c + ‖v - w‖ ≤ c' := by
  refine ⟨fun hd ↦ ?_, Q.dominates_of_posSemidef_symbol hc fun ζ ↦ (h ζ).2⟩
  -- Test on the covector with spatial part a unit vector `k` opposite to `v - w`.
  obtain ⟨k, hk, hkv⟩ : ∃ k : EuclideanSpace ℝ (Fin n), ‖k‖ = 1 ∧ ⟪k, v - w⟫ = -‖v - w‖ := by
    by_cases hv : v - w = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hv]⟩
    · refine ⟨-(‖v - w‖⁻¹ • (v - w)), by simp [norm_smul, hv], ?_⟩
      rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
  let ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (c' - ⟪k, w⟫) • fst ℝ ℝ _ + (innerSL ℝ k).comp (snd ℝ ℝ _)
  have hζ : ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ = 1 := by
    rw [show ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) = innerSL ℝ k from
      ContinuousLinearMap.ext fun y ↦ by simp [ζ], innerSL_apply_norm, hk]
  have := (h ζ).1 (((Q.dominates_iff _ _ _).1 hd).2 ζ (by rw [hζ]; simp [ζ]))
  rw [hζ, show ζ (1, v) = c' + ⟪k, v - w⟫ by simp [ζ, inner_sub_right]; ring, hkv] at this
  linarith

end TauCeti
