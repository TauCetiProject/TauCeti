/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Column reduction steps for diagonal-power matrix factorizations

Given a commutative ring `R`, a field `K` with `Algebra R K`, and a diagonal-power factorization
`U * Y = W * diag(π ^ k)` with `W : Matrix ι ι R` and `Y ∈ SL_ι(R)`, this file establishes the
elementary column-reduction step replacing column `i` of `W` by `v` (where `W *ᵥ a = π • v` and
`a` is supported on columns of weight `k i`), raising `k i` by `1`, and strictly lowering `W.det`
under divisibility when `1.updateCol i a` lies in a prescribed submonoid `H ≤ SL_ι(R)`.

## Main results

* `TauCeti.mul_diagonal_zpow_mul_updateCol`: elementary column step on `W * diag(π ^ k)`.
* `IsUnit.det_ne_zero_of_mul_eq_mul_diagonal_zpow`: the integral factor `W` in
  `U * Y = W * diag(π ^ k)` has nonzero determinant when `U` is invertible and `Y ∈ SL_ι(R)`.
* `TauCeti.exists_dvdNotUnit_det_mul_diagonal_zpow`: one-step descent in `H ≤ SL_ι(R)` strictly
  lowering `W.det` under divisibility.

## Provenance

Adapted from `New.Period.hodgeMatrix_mul_map_updateCol`,
`New.Period.exists_dvdNotUnit_det_of_mem_ker_thetaBdR`, and the nonzero-determinant step of
`New.Period.exists_isHodgeFrame` in `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` from
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `B_dR⁺` and `SL_ι(ℚ̄_p)` to an arbitrary commutative ring `R`, field `K`, and
submonoid `H ≤ SL_ι(R)`.
-/

public section

open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Column step on a diagonal-power factorization: if `a` is supported where `k x = k i` and
`W *ᵥ a = π • v`, right-multiplying `W * diag(π ^ k)` by `1.updateCol i a` replaces column `i` of
`W` by `v` and raises `k i` by `1`. -/
theorem TauCeti.mul_diagonal_zpow_mul_updateCol {K : Type*} [Field K] [Algebra R K]
    {π : R} (hπ : algebraMap R K π ≠ 0) {W : Matrix ι ι R} {k : ι → ℤ} {i : ι}
    {a v : ι → R} (h_supp : ∀ x, k x = k i ∨ a x = 0) (hv : W *ᵥ a = π • v) :
    (W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)) *
        ((1 : Matrix ι ι R).updateCol i a).map (algebraMap R K) =
      (W.updateCol i v).map (algebraMap R K) *
        Matrix.diagonal (fun j ↦ algebraMap R K π ^ Function.update k i (k i + 1) j) := by
  ext m l
  by_cases hl : l = i
  · calc ((W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)) *
            ((1 : Matrix ι ι R).updateCol i a).map (algebraMap R K)) m l
        = ∑ x, algebraMap R K (W m x) * algebraMap R K π ^ k x * algebraMap R K (a x) := by
          simp [hl, Matrix.mul_apply, Matrix.diagonal]
      _ = ∑ x, algebraMap R K π ^ k i * algebraMap R K (W m x * a x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases h_supp x with hx | hx
          · rw [hx, map_mul, mul_comm (algebraMap R K (W m x)), mul_assoc]
          · simp [hx]
      _ = algebraMap R K π ^ k i * algebraMap R K (π * v m) := by
          have hm : ∑ x, W m x * a x = π * v m := congrFun hv m
          rw [← Finset.mul_sum, ← map_sum, hm]
      _ = ((W.updateCol i v).map (algebraMap R K) *
            Matrix.diagonal (fun j ↦ algebraMap R K π ^ Function.update k i (k i + 1) j)) m l := by
          simp [hl, Matrix.mul_apply, Matrix.diagonal, zpow_add_one₀ hπ]; ring
  · simp [hl, Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]

/-- If an invertible matrix `U` over `K` satisfies `U * Y = W * diag(π ^ k)` with `Y ∈ SL_ι(R)`,
then the integral factor `W` has nonzero determinant. -/
theorem IsUnit.det_ne_zero_of_mul_eq_mul_diagonal_zpow {K : Type*} [Field K] [Algebra R K]
    {π : R} {U : Matrix ι ι K} (hU : IsUnit U)
    {Y : Matrix.SpecialLinearGroup ι R} {W : Matrix ι ι R} {k : ι → ℤ}
    (hUY : U * (Y : Matrix ι ι R).map (algebraMap R K) =
      W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j)) :
    W.det ≠ 0 := by
  intro h0
  have hdet := congrArg Matrix.det hUY
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hYdet : algebraMap R K (Y : Matrix ι ι R).det = 1 := by rw [Y.prop, map_one]
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hYdet
  have hWdet : algebraMap R K W.det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hWdet
  rw [hYdet, mul_one, hWdet, zero_mul] at hdet
  exact (hU.map Matrix.detMonoidHom).ne_zero hdet

/-- Single column-reduction step in `H ≤ SL_ι(R)`: given `U * Y = W * diag(π ^ k)` with `Y ∈ H`,
`W.det ≠ 0`, and `a : ι → R` supported where `k x = k i`, mapping into `π • R^ι` under `W`, and
with `1.updateCol i a ∈ H`, produces a factorization with `DvdNotUnit W'.det W.det`. -/
theorem TauCeti.exists_dvdNotUnit_det_mul_diagonal_zpow {K : Type*} [Field K] [Algebra R K]
    {π : R} (hπ : ¬IsUnit π) (hπK : algebraMap R K π ≠ 0)
    {H : Submonoid (Matrix.SpecialLinearGroup ι R)} {U : Matrix ι ι K}
    {Y : Matrix.SpecialLinearGroup ι R} (hY : Y ∈ H) {W : Matrix ι ι R} {k : ι → ℤ}
    (hUY : U * (Y : Matrix ι ι R).map (algebraMap R K) =
      W.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k j))
    (hW : W.det ≠ 0) {i : ι} {a : ι → R}
    (h_supp : ∀ x, k x = k i ∨ a x = 0) (h_dvd : ∀ m, π ∣ (W *ᵥ a) m)
    (hE : ∃ E ∈ H, (E : Matrix ι ι R) = (1 : Matrix ι ι R).updateCol i a) :
    ∃ (W' : Matrix ι ι R) (Y' : Matrix.SpecialLinearGroup ι R) (k' : ι → ℤ), Y' ∈ H ∧
      U * (Y' : Matrix ι ι R).map (algebraMap R K) =
        W'.map (algebraMap R K) * Matrix.diagonal (fun j ↦ algebraMap R K π ^ k' j) ∧
      DvdNotUnit W'.det W.det := by
  choose v hv using h_dvd
  obtain ⟨E, hE_mem, hE_eq⟩ := hE
  have ha : a i = 1 := by
    have h1 := Matrix.cramer_apply (1 : Matrix ι ι R) a i
    rw [Matrix.cramer_one, ← hE_eq, E.prop] at h1
    exact h1
  have h_det : W.det = π * (W.updateCol i v).det := by
    simpa [ha] using W.det_mul_apply_eq_mul_det_updateCol_of_mulVec_eq_smul (i := i) (funext hv)
  refine ⟨W.updateCol i v, Y * E, Function.update k i (k i + 1), H.mul_mem hY hE_mem, ?_,
    ⟨right_ne_zero_of_mul (h_det.symm.trans_ne hW), π, hπ, h_det.trans (mul_comm _ _)⟩⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, ← Matrix.mul_assoc, hUY, hE_eq]
  exact TauCeti.mul_diagonal_zpow_mul_updateCol hπK h_supp (funext hv)
