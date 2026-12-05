/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Rigidity of a column of a Bessel frame

In the split Hermitian space with middle form `diag(1, -N)`, an isometry that preserves the
pairings of one frame vector with the original frame can only move that vector along the
first isotropic block. Pairing with the original frame detects the dual coordinates and the
`z` coordinate. The preserved self-pairing then forces the positive middle coordinates to
vanish. This reduces estimates for the difference between the columns to their first
isotropic coordinates once their pairings are fixed.

The rigidity step is `New.Filling.frameImage_inr_eq_of_frameProducts_eq` in
`grh/src/New/Spanning/Unfolding/Packing.lean` of [lsernau/grh-lean][packing].

[packing]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/Unfolding/Packing.lean
-/

public section

open TauCeti
open scoped ComplexOrder

namespace Matrix

/-- For the split form with middle block `diag(1, -N)` over a ring admitting a
star-preserving embedding in `ℂ`, a frame column of an isometry has the same pairings with
the frame as the original column if and only if it agrees with the original outside the first
isotropic block. The coefficient `N` must be nonzero so that pairing with `z` detects its
coordinate. -/
theorem frameGram_col_eq_one_iff {R κ : Type*} [CommRing R] [StarRing R] [Fintype κ]
    [DecidableEq κ] {n : ℕ} {N : R} (g : Matrix (BesselIndex n κ) (BesselIndex n κ) R) (hN : N ≠ 0)
    (σ : R →+* ℂ) (hσ : Function.Injective σ) (hstar : ∀ x, σ (star x) = star (σ x))
    (hg : star g * splitGram n (middleGram N) * g = splitGram n (middleGram N))
    (a : Fin (n + 1)) :
    (∀ b, frameGram (middleGram N) g b a = frameGram (middleGram (κ := κ) N) 1 b a) ↔
      ∀ i : (κ ⊕ Unit) ⊕ Fin n, g (.inr i) (besselFrame a) =
        (1 : Matrix (BesselIndex n κ) (BesselIndex n κ) R) (.inr i) (besselFrame a) := by
  have : IsDomain R := hσ.isDomain σ
  constructor
  · intro h
    -- Pairing with an isotropic frame vector reads off its dual coordinate.
    have hdual (j : Fin n) : g (.inr (.inr j)) (besselFrame a) = 0 := by
      induction a using Fin.lastCases <;>
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, BesselIndex.z] using
          h j.castSucc
    have hz : g (BesselIndex.z n κ) (besselFrame a) =
        (1 : Matrix (BesselIndex n κ) (BesselIndex n κ) R) (BesselIndex.z n κ) (besselFrame a) := by
      induction a using Fin.lastCases <;>
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, BesselIndex.z, hN] using
          h (Fin.last n)
    let v := g.col (besselFrame a)
    let w : κ → R := fun i ↦ v (.inr (.inl (.inl i)))
    have hnorm : star v ⬝ᵥ (splitGram n (middleGram N) *ᵥ v) =
        splitGram n (middleGram (κ := κ) N) (besselFrame a) (besselFrame a) := by
      rw [dotProduct_mulVec]
      simpa only [v, col_apply, Matrix.mul_apply, vecMul, dotProduct, star_eq_conjTranspose,
        conjTranspose_apply, Pi.star_apply] using
        congrFun (congrFun hg (besselFrame a)) (besselFrame a)
    -- The hyperbolic terms vanish, and the `z` term cancels in the self-pairing.
    have hnorm' : star w ⬝ᵥ w = 0 := by
      induction a using Fin.lastCases <;>
        simp only [besselFrame_castSucc, besselFrame_last, BesselIndex.z, Matrix.one_apply,
          ↓reduceIte, reduceCtorEq] at hdual hz <;>
        simpa [v, w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
          BesselIndex.z, hdual, hz] using hnorm
    have hmap : star (σ ∘ w) ⬝ᵥ (σ ∘ w) = 0 := by
      simpa only [dotProduct, map_sum, map_mul, Pi.star_apply, Function.comp_apply, map_zero, hstar]
        using congrArg σ hnorm'
    have hw (i : κ) : w i = 0 :=
      hσ ((congrFun (dotProduct_star_self_eq_zero.mp hmap) i).trans (map_zero σ).symm)
    rintro ((i | u) | j)
    · induction a using Fin.lastCases <;>
        simpa [w, v, Matrix.one_apply, BesselIndex.z] using hw i
    · cases u
      exact hz
    · induction a using Fin.lastCases <;>
        simpa [Matrix.one_apply, BesselIndex.z] using hdual j
  · intro h b
    induction b using Fin.lastCases with
    | last =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, h, BesselIndex.z]
    | cast j =>
      induction a using Fin.lastCases <;>
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, BesselIndex.z] using
          h (.inr j)

end Matrix
