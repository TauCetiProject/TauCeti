/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.ColengthDvd

/-!
# Colength of a matrix image after pre- and postcomposition

If the image of a matrix contains a scalar multiple of the target up to finitely many
additional generators, each additional generator costs one copy of the modulus in a
colength bound for the image modulo that modulus. Pre- and postcomposition with square
matrices charge their determinants separately.

This comparison is used for the two end factors of the edge Hecke operator. It follows
`New.colengthDvd_mul_mul_of_smul_top_le` in
[lsernau/grh-lean, `New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean
-/

public section

open Submodule Pointwise

namespace Matrix

/-- Suppose the image of `A`, together with the span of `s`, contains the target scaled by `a`.
The image modulo `z` after precomposition by `B` and postcomposition by `C` has colength
bounded by the two determinants, one copy of `a` per target coordinate, and one copy of `z`
per extra generator. The middle matrix may be rectangular. -/
theorem colengthDvd_range_mul_mul_sup_smul_of_le_sup_span
    {R ι κ : Type*} [CommRing R] [PreValuationRing R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι R) (B : Matrix ι ι R) (C : Matrix κ κ R)
    {a : R} {s : Finset (κ → R)}
    (h : a • (⊤ : Submodule R (κ → R)) ≤ A.mulVecLin.range ⊔ span R (s : Set (κ → R))) (z : R) :
    (⊤ : Submodule R (κ → R)).ColengthDvd ((C * A * B).mulVecLin.range ⊔ z • ⊤)
      (C.det * (a ^ Fintype.card κ * (B.det * z ^ s.card))) := by
  let S := span R (s : Set (κ → R))
  have hA := (colengthDvd_top_smul_top a).mono le_rfl h
  -- First restrict the inputs to `A ∘ B`, keeping the extra generators available.
  have hAB : (A.mulVecLin.range ⊔ S).ColengthDvd ((A * B).mulVecLin.range ⊔ S) B.det := by
    apply (ColengthDvd.of_det_dvd (A := B) dvd_rfl le_rfl).map A.mulVecLin
    · rw [Submodule.map_top]
      exact sup_le_sup_left le_sup_right _
    · rw [← LinearMap.range_comp, ← mulVecLin_mul]
      exact le_sup_left
  -- Then pass modulo `z`, and charge the independent loss on the target side.
  have hmod := (hA.trans hAB).trans (colengthDvd_sup_span (A * B).mulVecLin.range s z)
  rw [mul_assoc] at hmod
  apply (ColengthDvd.of_det_dvd (A := C) dvd_rfl le_rfl).trans
  refine hmod.map C.mulVecLin ?_ ?_
  · rw [Submodule.map_top]
    exact le_sup_left
  · rw [Submodule.map_sup, ← LinearMap.range_comp, ← mulVecLin_mul, map_pointwise_smul,
      ← Matrix.mul_assoc]
    exact sup_le_sup_left (smul_mono_right z le_top) _

end Matrix
