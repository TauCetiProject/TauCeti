/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Contraction of the trace norm under positive maps

The trace norm of a Hermitian matrix `X` over `𝕜 = ℝ, ℂ` is `‖X‖₁ = Tr |X|`, written
`RCLike.re (cfc (fun x : ℝ ↦ |x|) X).trace`. This file proves that positive trace-nonincreasing
additive maps, in particular positive trace-preserving linear maps, do not increase it.

The proof splits `X = X₊ - X₋` into its positive and negative parts, so that
`‖X‖₁ = Tr X₊ + Tr X₋`, and `Φ X = Φ X₊ - Φ X₋` is a difference of positive semidefinite matrices.
The trace norm of a difference `A - B` of positive semidefinite matrices is at most `Tr A + Tr B`:
with `S` the sign of `A - B`, `|A - B| = S (A - B)` and `-1 ≤ S ≤ 1`, and `Tr (T V) ≤ Tr V`
whenever `T ≤ 1` and `V` is positive semidefinite.

The map need not be completely positive: the transpose is positive and trace-preserving.

## Main results

* `Matrix.PosSemidef.trace_mul_le_trace`: if `V` is positive semidefinite and `1 - T` is positive
  semidefinite, then `Tr (T V) ≤ Tr V`.
* `Matrix.PosSemidef.re_trace_cfc_abs_sub_le`: `‖A - B‖₁ ≤ Tr A + Tr B` for positive
  semidefinite `A` and `B`.
* `TauCeti.re_trace_cfc_abs_map_le`: `‖Φ X‖₁ ≤ ‖X‖₁` for Hermitian `X` and every additive map
  `Φ` that maps positive semidefinite matrices to positive semidefinite matrices without
  increasing their trace.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Corollary 3.40 and the remark after it (p. 168).
-/

public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

section Field

variable {K n : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K] [Fintype n]
  [DecidableEq n]

/-- If `V` is positive semidefinite and `T ≤ 1` in the Loewner order, that is `1 - T` is positive
semidefinite, then `Tr (T V) ≤ Tr V`. -/
theorem PosSemidef.trace_mul_le_trace {T V : Matrix n n K} (hV : V.PosSemidef)
    (hT : (1 - T).PosSemidef) : (T * V).trace ≤ V.trace := by
  have h := hT.trace_conjTranspose_mul_mul_mul_nonneg hV 1
  rwa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_mul, Matrix.one_mul, trace_sub,
    sub_nonneg] at h

end Field

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The trace norm of a difference of positive semidefinite matrices is at most the sum of their
traces: `Tr |A - B| ≤ Tr A + Tr B`. -/
theorem PosSemidef.re_trace_cfc_abs_sub_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    RCLike.re (cfc (fun x : ℝ ↦ |x|) (A - B)).trace ≤ RCLike.re A.trace + RCLike.re B.trace := by
  -- `|x| = s x * x` for the sign `s` with `s 0 = 1`, and `-1 ≤ s ≤ 1`.
  set s : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1 with hs
  have hfin := (A - B).finite_real_spectrum
  have hs1 : ∀ x, s x ≤ 1 := fun x ↦ by simp only [hs]; split_ifs <;> norm_num
  have hs2 : ∀ x, -s x ≤ 1 := fun x ↦ by simp only [hs]; split_ifs <;> norm_num
  have habs : cfc (fun x : ℝ ↦ |x|) (A - B) = cfc s (A - B) * (A - B) := by
    have hfun : (fun x : ℝ ↦ |x|) = fun x ↦ s x * x := by
      funext x
      simp only [hs]
      split_ifs with hx
      · rw [abs_of_nonneg hx, one_mul]
      · rw [abs_of_neg (not_le.mp hx), neg_one_mul]
    rw [hfun, cfc_mul s (fun x ↦ x) _ (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_id' ℝ (A - B) (hA.isHermitian.sub hB.isHermitian).isSelfAdjoint]
  have hSA := (RCLike.le_iff_re_im.mp
    (hA.trace_mul_le_trace (le_iff.mp (cfc_le_one s (A - B) fun x _ ↦ hs1 x)))).1
  have hSB := (RCLike.le_iff_re_im.mp (hB.trace_mul_le_trace
    (le_iff.mp (cfc_neg s (A - B) ▸ cfc_le_one (fun x ↦ -s x) (A - B) fun x _ ↦ hs2 x)))).1
  rw [neg_mul, trace_neg, map_neg] at hSB
  rw [habs, Matrix.mul_sub, trace_sub, map_sub]
  linarith

end Matrix

namespace TauCeti

open Matrix

variable {𝕜 ι κ F : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [FunLike F (Matrix ι ι 𝕜) (Matrix κ κ 𝕜)] [AddMonoidHomClass F (Matrix ι ι 𝕜) (Matrix κ κ 𝕜)]

/-- **Contraction of the trace norm.** An additive map `Φ` that maps positive semidefinite
matrices to positive semidefinite matrices without increasing their trace, for instance a positive
trace-preserving linear map, does not increase the trace norm `‖X‖₁ = Tr |X|` of a Hermitian
matrix `X`. -/
theorem re_trace_cfc_abs_map_le (Φ : F) (hΦ : ∀ X, X.PosSemidef → (Φ X).PosSemidef)
    (htr : ∀ X, X.PosSemidef → RCLike.re (Φ X).trace ≤ RCLike.re X.trace) {X : Matrix ι ι 𝕜}
    (hX : X.IsHermitian) :
    RCLike.re (cfc (fun x : ℝ ↦ |x|) (Φ X)).trace ≤
      RCLike.re (cfc (fun x : ℝ ↦ |x|) X).trace := by
  -- Split `X = X₊ - X₋` into its positive and negative parts.
  set P := cfc (fun x : ℝ ↦ x⁺) X with hP
  set N := cfc (fun x : ℝ ↦ x⁻) X with hN
  have hfin := X.finite_real_spectrum
  have hPN : P - N = X := by
    rw [hP, hN, ← cfc_sub _ _ X (hfin.continuousOn _) (hfin.continuousOn _)]
    simp only [posPart_sub_negPart]
    exact cfc_id' ℝ X hX.isSelfAdjoint
  have habs : cfc (fun x : ℝ ↦ |x|) X = P + N := by
    rw [hP, hN, ← cfc_add X _ _ (hfin.continuousOn _) (hfin.continuousOn _)]
    simp only [posPart_add_negPart]
  have hPpos : P.PosSemidef := nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ posPart_nonneg x)
  have hNpos : N.PosSemidef := nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ negPart_nonneg x)
  calc RCLike.re (cfc (fun x : ℝ ↦ |x|) (Φ X)).trace
      = RCLike.re (cfc (fun x : ℝ ↦ |x|) (Φ P - Φ N)).trace := by rw [← map_sub, hPN]
    _ ≤ RCLike.re (Φ P).trace + RCLike.re (Φ N).trace :=
        (hΦ P hPpos).re_trace_cfc_abs_sub_le (hΦ N hNpos)
    _ ≤ RCLike.re P.trace + RCLike.re N.trace := add_le_add (htr P hPpos) (htr N hNpos)
    _ = RCLike.re (cfc (fun x : ℝ ↦ |x|) X).trace := by rw [habs, trace_add, map_add]

end TauCeti
