/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Basic
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Dual Bessel frames with prescribed Gram matrix

The cross Gram against the standard frame fixes the dual isotropic rows and the negative
row. The remaining rows realize a prescribed Hermitian matrix `T` whenever its last diagonal
entry is at least `-1`. This gives continuous coordinates for integrating over frames.
For the negative outer product of the last row of an inverse matrix, the construction
recovers the normalized frame used in the Bessel Gram section.

## Provenance

Adapted from [ShortProof], `New.RealPlace.dualFrameOfGram` and
`New.RealPlace.gram_dualFrameOfGram` in `grh/src/New/Spanning/Bessel/MeanValue.lean`,
https://github.com/lsernau/grh-lean at revision `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

@[expose] public section

open Matrix Fin

namespace TauCeti

variable {r : ℕ} {κ : Type*} [DecidableEq κ]

/-- A dual frame with positive component supported at `k` in the last column.
The isotropic rows split the upper left block equally between the two Gram factors. -/
noncomputable def besselDualFrameOfGram (k : κ) (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  of fun i ↦ match i with
  | .inl j => lastCases (T j.castSucc (last r)) (fun l ↦ T j.castSucc l.castSucc / 2)
  | .inr (.inl (.inl j)) =>
    Pi.single (last r) (if j = k then (Real.sqrt (1 + (T (last r) (last r)).re) : ℂ) else 0)
  | .inr (.inl (.inr _)) => Pi.single (last r) (-1)
  | .inr (.inr j) => Pi.single j.castSucc 1

/-- The isotropic rows halve the entries outside the last column. -/
theorem besselDualFrameOfGram_apply (k : κ) (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (i : Fin r) (j : Fin (r + 1)) :
    besselDualFrameOfGram k T (.inl i) j =
      if j = last r then T i.castSucc j else T i.castSucc j / 2 := by
  induction j using Fin.lastCases <;> simp [besselDualFrameOfGram]

@[fun_prop]
theorem continuous_besselDualFrameOfGram (k : κ) :
    Continuous (besselDualFrameOfGram (r := r) k) := by
  refine continuous_matrix fun i j ↦ ?_
  induction j using Fin.lastCases <;> rcases i with i | ((i | i) | i) <;>
    simp only [besselDualFrameOfGram, of_apply, lastCases_last, lastCases_castSucc,
      Pi.single_apply] <;>
    first | fun_prop | split_ifs <;> fun_prop

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))

/-- The cross Gram is the identity even outside the range of realizable Gram matrices. -/
theorem besselDualFrameOfGram_cross [Fintype κ] (k : κ)
    (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    (J * besselDualFrameOfGram k T).submatrix besselFrame id = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, besselDualFrameOfGram, Matrix.one_apply,
      Pi.single_apply, Fin.castSucc_ne_last, Fin.castSucc_inj, eq_comm]

/-- The dual frame realizes every Hermitian matrix with last diagonal entry at least `-1`. -/
theorem besselDualFrameOfGram_gram [Fintype κ] (k : κ)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hT : T.IsHermitian)
    (ht : 0 ≤ 1 + (T (last r) (last r)).re) :
    (besselDualFrameOfGram k T)ᴴ * J * besselDualFrameOfGram k T = T := by
  have hreal : ((T (last r) (last r)).re : ℂ) = T (last r) (last r) :=
    hT.coe_re_apply_self _
  have hc (i j) : starRingEnd ℂ (T i j) = T j i := hT.apply _ _
  rw [Matrix.mul_assoc]
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, besselDualFrameOfGram, Pi.single_apply,
      Matrix.one_apply, castSucc_ne_last, (castSucc_lt_last _).ne', ← Complex.ofReal_mul,
      Real.mul_self_sqrt ht, hreal, hc, map_ofNat]

/-- Negative outer products give precisely the normalized frames used in the Gram section. -/
theorem besselDualFrameOfGram_neg_vecMulVec (k : κ) (a : Fin (r + 1) → ℂ) :
    besselDualFrameOfGram k (-vecMulVec (star a) a) =
      besselNormalizedFrame k a (Real.sqrt (1 - ‖a (last r)‖ ^ 2)) := by
  rw [besselNormalizedFrame_eq]
  ext i j
  rcases i with i | ((i | ⟨⟩) | i) <;> induction j using lastCases <;>
    simp [besselDualFrameOfGram, Matrix.mul_apply, vecMulVec_apply, Matrix.one_apply,
      diagonal_apply, Fin.sum_univ_castSucc, single_apply, Pi.single_apply,
      (Fin.castSucc_ne_last _).symm, eq_comm, Complex.conj_mul', ← Complex.ofReal_pow,
      sub_eq_add_neg]
  ring

end TauCeti
