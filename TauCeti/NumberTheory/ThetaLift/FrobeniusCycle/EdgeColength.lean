/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Colength
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DivisorConstant
import Mathlib.Tactic.Ring

/-!
# Colength from the two end factors of an edge Hecke matrix

The pairing between the two split images of an edge restriction is followed and preceded by
square factors on the origin coordinates. When both determinants divide the same power of the
cycle's square root of `p`, together they cost only that many powers of `p`. Combining this
with the middle pairing's coverage bound gives the `3 * divisorConstant + θ * m` budget.

This comparison is the determinant step of `exists_colengthDvd_range_pairingMap_mul_edgeRestriction`
in the `New.FrobeniusCycle` namespace of
[lsernau/grh-lean, `New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean
-/

public section

open Matrix Submodule Pointwise

namespace TauCeti.FrobeniusCycle

/-- Suppose the product of the two end determinants divides `w ^ (2 * d)` (for instance if
both divide `w ^ d`), and the middle image together with the span of `s` contains `p ^ c`
times the full coordinate module. The end factors cost `d` powers of `p` together; the middle
costs `c` per coordinate and `m` per extra generator modulo `p ^ m`. With the indicated bounds
on these costs, the factored matrix has the edge Hecke exponent bound. -/
theorem exists_colengthDvd_edge_mul_of_le_sup_span
    {W R ι : Type*} [CommRing W] [IsLocalRing W] [CommRing R] [PreValuationRing R]
    [Fintype ι] [DecidableEq ι] {N : ℕ} (T : FrobeniusCycle W R N) {k n r : ℕ}
    (A B C : Matrix ι ι R) {s : Finset (ι → R)} {c d : ℕ} (m : ℕ) {θ : ℝ}
    (hdet : C.det * B.det ∣ T.w ^ (2 * d))
    (h : (T.p : R) ^ c • (⊤ : Submodule R (ι → R)) ≤ A.mulVecLin.range ⊔ span R (s : Set (ι → R)))
    (hd : (d : ℝ) ≤ T.divisorConstant k n r * Fintype.card ι)
    (hc : (c : ℝ) ≤ 2 * T.divisorConstant k n r)
    (hs : (s.card : ℝ) ≤ θ * Fintype.card ι) :
    ∃ l : ℕ, (l : ℝ) ≤ (3 * T.divisorConstant k n r + θ * m) * Fintype.card ι ∧
      (⊤ : Submodule R (ι → R)).ColengthDvd
        ((Cᵀ * A * B).mulVecLin.range ⊔ (T.p : R) ^ m • ⊤) ((T.p : R) ^ l) := by
  refine ⟨d + c * Fintype.card ι + m * s.card, ?_, ?_⟩
  · push_cast
    calc
      _ ≤ T.divisorConstant k n r * Fintype.card ι +
          (2 * T.divisorConstant k n r) * Fintype.card ι + m * (θ * Fintype.card ι) := by gcongr
      _ = _ := by ring
  · have hends : C.det * B.det ∣ (T.p : R) ^ d := by
      rwa [pow_mul, T.w_sq] at hdet
    refine (A.colengthDvd_range_mul_mul_sup_smul_of_le_sup_span B Cᵀ h ((T.p : R) ^ m)).trans_dvd ?_
    rw [Matrix.det_transpose]
    calc
      _ = (C.det * B.det) * ((T.p : R) ^ (c * Fintype.card ι) * (T.p : R) ^ (m * s.card)) := by
        rw [pow_mul _ c, pow_mul _ m]
        ac_rfl
      _ ∣ _ := by
        rw [add_assoc, pow_add, pow_add (T.p : R) (c * Fintype.card ι)]
        exact mul_dvd_mul_right hends _

end TauCeti.FrobeniusCycle
