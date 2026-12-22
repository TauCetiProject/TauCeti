/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Laplace.Datum
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Group
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Diagonal

/-!
# Laplace datum of a stationary position group

For a stationary position `(v, i₀)` (`TauCeti.IsStationaryPosition`) of `U(η)` in `U(ε)` for
doubled Harish-Chandra parameters `l` and `k` (with `l` steep via `e : X ⊕ Fin M ≃ n` and common
coordinates `τ : X ↪ m`), if `lowestKType η k` is nonnegative and at most `3 B` at mixed signs,
then the position group `TauCeti.positionGroup J v` with the product homomorphism
`g ↦ (g, inducedHom g)` and phase homomorphism `Function.Injective.positionPhaseHom` satisfies
`TauCeti.DiscreteSeries.IsLaplaceDatum` (the sign and vanishing conditions on `τ X` follow
automatically from the stationary isometry and weight-compression equations).

## Main results

* `TauCeti.DiscreteSeries.isLaplaceDatum_positionGroup`: a stationary position for a steep
  parameter `l` and a nonnegative, mixed-sign-bounded `lowestKType η k` gives an `IsLaplaceDatum`
  on `positionGroup J v`.

## Provenance

* <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.IsStationary.isLaplaceDatum`
  (`src/New/Appendix/DiscreteSeries/PositionGroup.lean`), generalized from an equivalence
  `X ⊕ Fin M' ≃ m` to an arbitrary embedding `τ : X ↪ m` and built on `TauCeti.positionGroup`,
  `Function.Injective.positionPhaseHom`, and `TauCeti.IsUnitaryPosition.inducedHom`.
-/

public section

open Matrix

namespace TauCeti.DiscreteSeries

variable {n m X : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype X] [DecidableEq X]

/-- **Laplace datum of a stationary position group.** Let `(v, i₀)` be a stationary position of
`U(η)` in `U(ε)` for the lowest `K`-type weight matrices of `l` and `k`, with `l` steep for `B`
and `e : X ⊕ Fin M ≃ n`, and `τ : X ↪ m` placing the common coordinates in `m`. If
`lowestKType η k` is nonnegative and at most `3 B` at mixed signs, then `positionGroup J v` with
`g ↦ (g, inducedHom g)` and `Function.Injective.positionPhaseHom` satisfies `IsLaplaceDatum`. -/
theorem isLaplaceDatum_positionGroup {ε : n → ℤˣ} {l : n → ℤ} {η : m → ℤˣ} {k : m → ℤ}
    {B : ℝ} {M d : ℕ} {e : X ⊕ Fin M ≃ n} {τ : X ↪ m}
    {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}
    (hP : IsStationaryPosition
      (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) (diagonal fun i ↦ ((η i : ℤ) : ℂ))
      (diagonal fun i ↦ (lowestKType ε l i : ℂ)) (diagonal fun i ↦ (lowestKType η k i : ℂ))
      (e ∘ Sum.inl) τ d v i₀)
    (h_steep : IsSteep ε l B e)
    (h_weight_nonneg : ∀ i : m, 0 ≤ lowestKType η k i)
    (h_weight_le : ∀ i i' : m, η i ≠ η i' → (lowestKType η k i : ℝ) ≤ 3 * B) :
    IsLaplaceDatum ε l η k
      ((positionGroup (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) v).subtype.prod
        (hP.toIsUnitaryPosition.inducedHom
          (isHermitian_diagonal_ofReal (fun i ↦ ((ε i : ℤ) : ℝ)))
          ((isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units ε))
          (isHermitian_diagonal_ofReal (fun i ↦ ((η i : ℤ) : ℝ)))
          ((isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units η))))
      τ B e
      (Function.Injective.positionPhaseHom (mulVec_injective_iff.mpr
        (hP.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective d)))) := by
  set J : Matrix n n ℂ := diagonal fun i ↦ ((ε i : ℤ) : ℂ)
  set J' : Matrix m m ℂ := diagonal fun i ↦ ((η i : ℤ) : ℂ)
  have hJ : J.IsHermitian := isHermitian_diagonal_ofReal (fun i ↦ ((ε i : ℤ) : ℝ))
  have hJu : IsUnit J.det := (isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units ε)
  have hJ' : J'.IsHermitian := isHermitian_diagonal_ofReal (fun i ↦ ((η i : ℤ) : ℝ))
  have hJ'u : IsUnit J'.det := (isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units η)
  have hμ : formAdjoint J J (diagonal fun i ↦ (lowestKType ε l i : ℂ)) =
      diagonal fun i ↦ (lowestKType ε l i : ℂ) := by
    rw [formAdjoint_eq_iff hJu]; simp [J, diagonal_conjTranspose, mul_comm]
  -- The signs and the weights of `J'` on `τ X` are those of `J` on `e (inl X)`.
  have h_sign_right (x : X) : η (τ x) = 1 := by
    have h : ((η (τ x) : ℤ) : ℂ) = ((ε (e (.inl x)) : ℤ) : ℂ) :=
      hP.toIsUnitaryPosition.diagonal_apply_eq (hP.col_eq_single x)
    rw [← h_steep.sign_inl x]
    exact Units.ext (Int.cast_injective h)
  have h_weight_right (x : X) : lowestKType η k (τ x) = 0 := by
    have h : (lowestKType η k (τ x) : ℂ) = (lowestKType ε l (e (.inl x)) : ℂ) :=
      hP.weight_apply_eq hJ'u x
    rw [← h_steep.weight_inl x]
    exact Int.cast_injective h
  exact
    { toIsSteep := h_steep
      phase_eq := fun g ↦ by
        rw [phaseDiff_eq_trace, subOnePair_fst, subOnePair_snd,
          Function.Injective.toAdd_positionPhaseHom_apply]
        exact hP.trace_mul_sub_one_sub_trace_mul_inducedHom_sub_one_eq hJ hJu hJ' hJ'u hμ g
      trace_eq := fun g ↦ by
        rw [subOnePair_fst, subOnePair_snd]
        exact hP.toIsUnitaryPosition.trace_sub_one_eq_trace_inducedHom_sub_one hJ hJu hJ' hJ'u g
      re_phase_eq_zero := fun g ↦ by simp
      sign_weight_right := fun x ↦ ⟨h_sign_right x, h_weight_right x⟩
      weight_nonneg_and_le := fun i i' ↦ ⟨h_weight_nonneg i, h_weight_le i i'⟩
      exists_diagonal := fun u hu ↦ by
        obtain ⟨g, hg, hg'⟩ :=
          hP.toIsUnitaryPosition.exists_sub_one_eq_and_inducedHom_sub_one_eq hJ hJu hJ' hJ'u
            hP.col_eq_single τ.injective h_sign_right hu
        exact ⟨g, Prod.ext (by rwa [subOnePair_fst]) (by rwa [subOnePair_snd])⟩ }

end TauCeti.DiscreteSeries
