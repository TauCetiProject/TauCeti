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
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.UnitaryExtension
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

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
  -- Step 1: Hermitian/invertibility of `J`, `J'`, self-adjointness of `μ`, and right-hand
  -- sign/weight vanishing on `τ X` from `hP.isometry` and `hP.formAdjoint_mul_mul`.
  set J : Matrix n n ℂ := diagonal fun i ↦ ((ε i : ℤ) : ℂ)
  set J' : Matrix m m ℂ := diagonal fun i ↦ ((η i : ℤ) : ℂ)
  have hJ : J.IsHermitian := isHermitian_diagonal_ofReal (fun i ↦ ((ε i : ℤ) : ℝ))
  have hJu : IsUnit J.det := (isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units ε)
  have hJ' : J'.IsHermitian := isHermitian_diagonal_ofReal (fun i ↦ ((η i : ℤ) : ℝ))
  have hJ'u : IsUnit J'.det := (isUnit_iff_isUnit_det _).1 (isUnit_diagonal_intCast_units η)
  have hμ : formAdjoint J J (diagonal fun i ↦ (lowestKType ε l i : ℂ)) =
      diagonal fun i ↦ (lowestKType ε l i : ℂ) := by
    rw [formAdjoint_eq_iff hJu]; simp [J, diagonal_conjTranspose, mul_comm]
  have hi₀_entry (i : n) (x : X) : i₀ i (τ x) = if i = e (.inl x) then 1 else 0 := by
    simpa [Matrix.col_apply, Pi.single_apply] using congrFun (hP.col_eq_single x) i
  have h_sign_right (x : X) : η (τ x) = 1 := by
    have h := congrFun₂ hP.isometry (τ x) (τ x)
    simp [J, J', Matrix.mul_apply, hi₀_entry, h_steep.sign_inl] at h
    exact Units.ext (Int.cast_injective (α := ℂ) (by simpa using h.symm))
  have h_weight_right (x : X) : lowestKType η k (τ x) = 0 := by
    have hmul := congrArg (J' * ·) hP.formAdjoint_mul_mul
    simp only [← Matrix.mul_assoc, mul_formAdjoint hJ'u] at hmul
    have h := congrFun₂ hmul (τ x) (τ x)
    simp [J, J', Matrix.mul_apply, diagonal_apply, hi₀_entry, h_sign_right, h_steep.sign_inl,
      h_steep.weight_inl] at h
    exact_mod_cast h.symm
  refine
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
      exists_diagonal := fun u hu ↦ ?_ }
  -- Step 2: lift `u ∈ U(X)` into `U(η)` along `τ` via `UnitaryExtension`.
  set P : Matrix m X ℂ := (1 : Matrix m m ℂ).submatrix id ⇑τ
  set Q : Matrix n X ℂ := (1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl)
  have hPHJ' : Pᴴ * J' = Pᴴ := by
    simpa [J', P, conjTranspose_submatrix] using Matrix.submatrix_one_mul_diagonal (α := ℂ) (σ := τ)
      (d := fun i ↦ ((η i : ℤ) : ℂ)) (c := 1) (fun x ↦ by simp [h_sign_right x])
  have hA_iso : star (1 + P * (u - 1) * Pᴴ) * J' * (1 + P * (u - 1) * Pᴴ) = J' := by
    simpa [P, J', star_eq_conjTranspose] using
      TauCeti.conjTranspose_one_add_submatrix_one_mul_sub_one_mul_diagonal_mul
        τ.injective h_sign_right (mem_unitaryGroup_iff'.1 hu)
  set y := unitaryGroupOf.ofMatrix (isUnit_diagonal_intCast_units η) (1 + P * (u - 1) * Pᴴ) hA_iso
  have hy : ((y : GL m ℂ) : Matrix m m ℂ) - 1 = P * (u - 1) * Pᴴ := by
    simp [y, unitaryGroupOf.val_ofMatrix]
  -- Step 3: lift `y` into `positionGroup J v` via `exists_inducedHom_eq` and match `g - 1`.
  obtain ⟨g, hgy, hg⟩ := hP.toIsUnitaryPosition.exists_inducedHom_eq hJ hJu hJ' hJ'u y
  have hi₀P : i₀ * P = Q := by
    ext i x; simp [P, Q, Matrix.mul_apply, Matrix.one_apply, hi₀_entry]
  have hQHJ : Qᴴ * J = Qᴴ := by
    simpa [J, Q, conjTranspose_submatrix] using
      Matrix.submatrix_one_mul_diagonal (α := ℂ) (σ := e ∘ Sum.inl)
        (d := fun i ↦ ((ε i : ℤ) : ℂ)) (c := 1) (fun x ↦ by simp [h_steep.sign_inl x])
  have hP_adj : Pᴴ * formAdjoint J' J i₀ = Qᴴ := by
    have h1 : formAdjoint 1 J' P = Pᴴ := by rw [formAdjoint_eq_iff (by simp), Matrix.one_mul, hPHJ']
    have h2 : formAdjoint 1 J Q = Qᴴ := by rw [formAdjoint_eq_iff (by simp), Matrix.one_mul, hQHJ]
    rw [← h1, ← formAdjoint_mul hJ'u, hi₀P, h2]
  refine ⟨g, Prod.ext ?_ (by rw [subOnePair_snd, MonoidHom.prod_apply, hgy, hy])⟩
  rw [subOnePair_fst, MonoidHom.prod_apply, Subgroup.coe_subtype, hg, hy]
  simp only [Matrix.mul_assoc, hP_adj]; simp only [← Matrix.mul_assoc, hi₀P]

end TauCeti.DiscreteSeries
