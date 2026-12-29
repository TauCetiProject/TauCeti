/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility

/-!
# Determinants at a finite place of a number field

Let `v` be a finite place of a number field `K`, with degree-normalized absolute value `|·|_v`
(`TauCeti.GlobalNumberFields.normAbs`), and let `B` be a square matrix of size `N` over `K` with
entries in the unit ball of `|·|_v`. If `B` is entrywise within `ε` of a matrix of rank at most `r`,
then `|det B|_v ≤ ε ^ (N - r)`.

## Main results

* `TauCeti.GlobalNumberFields.normAbs_inl_det_le_pow_of_rank_le`: the determinant near a matrix of
  low rank, at a finite place.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **The determinant near a matrix of low rank, at a finite place.** Let `B` and `Z` be square
matrices of size `N` over a number field, with `|B i j|_v ≤ 1` for all entries of `B` at a finite
place `v`, for instance if they are algebraic integers
(`TauCeti.GlobalNumberFields.normAbs_inl_le_one_of_isIntegral`). If `Z` has rank at most `r` and
the entries of `B - Z` have absolute value at most `ε` at `v`, then `|det B|_v ≤ ε ^ (N - r)`. The
counterpart at an infinite place is
`NumberField.InfinitePlace.apply_det_le_archNorm_pow_mul_archNorm_sub_pow`. -/
theorem normAbs_inl_det_le_pow_of_rank_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : HeightOneSpectrum (𝓞 K)) {B Z : Matrix ι ι K} {r : ℕ} {ε : ℝ}
    (hB : ∀ i j, normAbs (.inl v) (B i j) ≤ 1) (hZ : Z.rank ≤ r)
    (hBZ : ∀ i j, normAbs (.inl v) ((B - Z) i j) ≤ ε) :
    normAbs (.inl v) B.det ≤ ε ^ (Fintype.card ι - r) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hε0 : 0 ≤ ε := (normAbs_nonneg _ _).trans (hBZ i₀ i₀)
  -- Work with the `v`-adic absolute value, the `[K : ℚ]`-th power of `|·|_v`.
  have hna := HeightOneSpectrum.isNonarchimedean_adicAbv K v
  have hpow {x : K} {t : ℝ} (h : normAbs (.inl v) x ≤ t) :
      HeightOneSpectrum.adicAbv K v x ≤ t ^ Module.finrank ℚ K := by
    rw [← normalizedAbsValue_inl, ← normAbs_pow_finrank]
    exact pow_le_pow_left₀ (normAbs_nonneg _ _) h _
  have hB1 (i j : ι) : HeightOneSpectrum.adicAbv K v (B i j) ≤ 1 := by simpa using hpow (hB i j)
  refine (pow_le_pow_iff_left₀ (normAbs_nonneg _ _) (pow_nonneg hε0 _)
    (Module.finrank_pos (R := ℚ) (M := K)).ne').1 ?_
  rw [normAbs_pow_finrank, normalizedAbsValue_inl, pow_right_comm]
  rcases le_total ε 1 with hε1 | hε1
  · have hZ1 (i j : ι) : HeightOneSpectrum.adicAbv K v (Z i j) ≤ 1 := by
      have h := hna (B i j) (-((B - Z) i j))
      rw [AbsoluteValue.map_neg, Matrix.sub_apply, neg_sub, add_sub_cancel] at h
      exact h.trans (max_le (hB1 i j) ((hpow (hBZ i j)).trans (pow_le_one₀ hε0 hε1)))
    simpa using Matrix.abv_det_add_le_pow_of_rank_map_le hna (f := RingHom.id K)
      Function.injective_id (r := r) (by simpa using hZ) hZ1 (pow_le_one₀ hε0 hε1)
      fun i j ↦ hpow (hBZ i j)
  · -- For `ε ≥ 1` the bound follows from `|det B|_v ≤ 1`.
    exact (Matrix.abv_det_le_one_of_isNonarchimedean hna hB1).trans
      (one_le_pow₀ (one_le_pow₀ hε1))

end TauCeti.GlobalNumberFields
