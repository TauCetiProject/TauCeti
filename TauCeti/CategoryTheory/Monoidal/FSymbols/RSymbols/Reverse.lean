/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.CategoryTheory.Monoidal.FSymbols.Hexagon
import TauCeti.Data.Matrix.Mul

/-!
# Reversed R-symbols

If `β` is a braiding, then so is `(β_{Y,X})⁻¹ : X ⊗ Y ≅ Y ⊗ X`, the *reversed* braiding. For
R-symbols `Q` of F-symbols `P` this is the system `Q.reverse` of R-symbols of the same F-symbols
with the matrices `(R^{ba}_c)⁻¹` in place of `R^{ab}_c`.

Each hexagon equation of the reversed matrices is the inverse of the other hexagon equation of the
original ones, with the outer indices permuted cyclically. This holds for each three outer indices,
so it is stated for pre-R-symbols.

## Main definitions

* `TauCeti.PreRSymbols.reverse` and `TauCeti.RSymbols.reverse`: the reversed pre-R-symbols and
  R-symbols.

## Main results

* `TauCeti.PreRSymbols.hexagonForwardAt_reverse_iff` and
  `TauCeti.PreRSymbols.hexagonReverseAt_reverse_iff`: the forward hexagon of the reversed matrices
  at `a, b, c` is the reverse hexagon of the original ones at `b, c, a`, and their reverse hexagon
  at `a, b, c` is the original forward hexagon at `c, a, b`.
* `TauCeti.RSymbols.reverse_reverse`: reversing twice gives the original R-symbols.
* `TauCeti.RSymbols.reverse_eq_self_iff`: R-symbols are equal to their reverse exactly when
  `R^{ab}_c R^{ba}_c = 1`, that is, when they describe a symmetric braiding.
* `TauCeti.RSymbols.reverse_reindex`: reversal commutes with relabeling.
* `TauCeti.PreRSymbols.reverse_map` and `TauCeti.RSymbols.reverse_map`: reversal commutes with base
  change.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 8.1.4
  and (8.3), p. 195, for the reversed braiding.
-/

public section

open Matrix

open scoped Kronecker

namespace TauCeti

universe u u' v v'

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [CommSemiring K]
  {N : FusionRules ι} {P : FSymbols K N}

namespace PreRSymbols

variable (X : PreRSymbols P)

/-- The **reversed pre-R-symbols**, with the matrices `(R^{ba}_c)⁻¹` in place of `R^{ab}_c`. -/
def reverse : PreRSymbols P where
  R a b c := X.Rinv b a c
  Rinv a b c := X.R b a c
  R_mul_Rinv a b c := X.Rinv_mul_R b a c
  Rinv_mul_R a b c := X.R_mul_Rinv b a c

@[simp]
theorem reverse_R (a b c : ι) : X.reverse.R a b c = X.Rinv b a c := (rfl)

@[simp]
theorem reverse_Rinv (a b c : ι) : X.reverse.Rinv a b c = X.R b a c := (rfl)

/-- Reversing twice gives the original pre-R-symbols. -/
@[simp]
theorem reverse_reverse : X.reverse.reverse = X :=
  PreRSymbols.ext <| funext₃ fun a b c ↦ by rw [reverse_R, reverse_Rinv]

/-- Reversal of pre-R-symbols commutes with base change. -/
@[simp]
theorem reverse_map {L : Type v'} [CommSemiring L] (f : K →+* L) :
    (X.map f).reverse = X.reverse.map f :=
  PreRSymbols.ext <| funext₃ fun a b c ↦ by simp only [reverse_R, map_R, map_Rinv]

/-- Pre-R-symbols are equal to their reverse exactly when `R^{ab}_c` and `R^{ba}_c` are inverse to
each other. -/
theorem reverse_eq_self_iff : X.reverse = X ↔ ∀ a b c, X.R a b c * X.R b a c = 1 := by
  refine ⟨fun h a b c ↦ ?_, fun h ↦ PreRSymbols.ext <| funext₃ fun a b c ↦ ?_⟩
  · rw [← congrArg (fun Y ↦ Y.R a b c) h, reverse_R, X.Rinv_mul_R]
  · rw [reverse_R, X.Rinv_eq_of_mul_eq_one (h a b c)]

/-! The matrices of the reversed braiding in the hexagons are inverse to those of the braiding. -/

private theorem braidWhiskerRight_reverse_mul (a b c d : ι) :
    X.reverse.braidWhiskerRight a b c d * X.braidWhiskerRight b a c d = 1 := by
  simp only [braidWhiskerRight_eq, reverse_R, ← blockDiagonal'_mul, ← mul_kronecker_mul,
    X.Rinv_mul_R, Matrix.one_mul, one_kronecker_one, ← Pi.one_def, blockDiagonal'_one]

private theorem braidWhiskerLeft_reverse_mul (a b c d : ι) :
    X.reverse.braidWhiskerLeft a b c d * X.braidWhiskerLeft a c b d = 1 := by
  simp only [braidWhiskerLeft_eq, reverse_R, ← blockDiagonal'_mul, ← mul_kronecker_mul,
    X.Rinv_mul_R, Matrix.one_mul, one_kronecker_one, ← Pi.one_def, blockDiagonal'_one]

private theorem braidTensorRight_reverse_mul (a b c d : ι) :
    X.reverse.braidTensorRight a b c d * X.braidTensorLeft b c a d = 1 := by
  simp only [braidTensorRight_eq, braidTensorLeft_eq, reverse_R, ← blockDiagonal'_mul,
    ← mul_kronecker_mul, X.Rinv_mul_R, Matrix.one_mul, one_kronecker_one, ← Pi.one_def,
    blockDiagonal'_one]

private theorem braidTensorLeft_reverse_mul (a b c d : ι) :
    X.reverse.braidTensorLeft a b c d * X.braidTensorRight c a b d = 1 := by
  simp only [braidTensorRight_eq, braidTensorLeft_eq, reverse_R, ← blockDiagonal'_mul,
    ← mul_kronecker_mul, X.Rinv_mul_R, Matrix.one_mul, one_kronecker_one, ← Pi.one_def,
    blockDiagonal'_one]

/-- The inverse of the reverse hexagon at `b, c, a` is the forward hexagon of the reversed matrices
at `a, b, c`. -/
private theorem HexagonReverseAt.reverse {X : PreRSymbols P} {a b c : ι}
    (h : X.HexagonReverseAt b c a) : X.reverse.HexagonForwardAt a b c := by
  rw [hexagonReverseAt_iff_mul] at h
  refine (X.reverse.hexagonForwardAt_iff_mul a b c).mpr fun d ↦ ?_
  -- Both sides are inverse to the two equal sides of `h d`.
  refine right_inv_eq_left_inv (A := P.Finv b c a d * X.braidTensorLeft b c a d * P.Finv a b c d)
    ?_ ?_
  · refine mul_mul_mul_mul_mul_eq_one (P.Finv_mul_F b c a d) (P.Finv_mul_F a b c d) ?_
    simpa only [reverse_reverse] using X.reverse.braidTensorLeft_reverse_mul b c a d
  · rw [h d]
    exact mul_mul_mul_mul_mul_eq_one (X.braidWhiskerRight_reverse_mul a b c d)
      (X.braidWhiskerLeft_reverse_mul b a c d) (P.F_mul_Finv b a c d)

/-- The inverse of the forward hexagon at `c, a, b` is the reverse hexagon of the reversed matrices
at `a, b, c`. -/
private theorem HexagonForwardAt.reverse {X : PreRSymbols P} {a b c : ι}
    (h : X.HexagonForwardAt c a b) : X.reverse.HexagonReverseAt a b c := by
  rw [hexagonForwardAt_iff_mul] at h
  refine (X.reverse.hexagonReverseAt_iff_mul a b c).mpr fun d ↦ ?_
  -- Both sides are inverse to the two equal sides of `h d`.
  refine right_inv_eq_left_inv (A := P.F c a b d * X.braidTensorRight c a b d * P.F a b c d)
    ?_ ?_
  · refine mul_mul_mul_mul_mul_eq_one (P.F_mul_Finv c a b d) (P.F_mul_Finv a b c d) ?_
    simpa only [reverse_reverse] using X.reverse.braidTensorRight_reverse_mul c a b d
  · rw [h d]
    exact mul_mul_mul_mul_mul_eq_one (X.braidWhiskerLeft_reverse_mul a b c d)
      (X.braidWhiskerRight_reverse_mul a c b d) (P.Finv_mul_F a c b d)

/-- The forward hexagon of the reversed matrices at `a, b, c` is the inverse of the reverse hexagon
of the original matrices at `b, c, a`. -/
@[simp]
theorem hexagonForwardAt_reverse_iff {a b c : ι} :
    X.reverse.HexagonForwardAt a b c ↔ X.HexagonReverseAt b c a :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, HexagonReverseAt.reverse⟩

/-- The reverse hexagon of the reversed matrices at `a, b, c` is the inverse of the forward hexagon
of the original matrices at `c, a, b`. -/
@[simp]
theorem hexagonReverseAt_reverse_iff {a b c : ι} :
    X.reverse.HexagonReverseAt a b c ↔ X.HexagonForwardAt c a b :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, HexagonForwardAt.reverse⟩

end PreRSymbols

namespace RSymbols

variable (Q : RSymbols P)

/-- The **reversed R-symbols**, with the matrices `(R^{ba}_c)⁻¹` in place of `R^{ab}_c`. They are
R-symbols for the same F-symbols. -/
def reverse : RSymbols P where
  toPreRSymbols := Q.toPreRSymbols.reverse
  hexagon_forward a b c :=
    Q.toPreRSymbols.hexagonForwardAt_reverse_iff.mpr (Q.hexagon_reverse b c a)
  hexagon_reverse a b c :=
    Q.toPreRSymbols.hexagonReverseAt_reverse_iff.mpr (Q.hexagon_forward c a b)

@[simp]
theorem reverse_toPreRSymbols : Q.reverse.toPreRSymbols = Q.toPreRSymbols.reverse := (rfl)

/-- Reversing twice gives the original R-symbols. -/
@[simp]
theorem reverse_reverse : Q.reverse.reverse = Q :=
  toPreRSymbols_injective <| by simp only [reverse_toPreRSymbols, PreRSymbols.reverse_reverse]

/-- R-symbols are equal to their reverse exactly when `R^{ab}_c` and `R^{ba}_c` are inverse to each
other. -/
theorem reverse_eq_self_iff : Q.reverse = Q ↔ ∀ a b c, Q.R a b c * Q.R b a c = 1 := by
  rw [← toPreRSymbols_injective.eq_iff, reverse_toPreRSymbols, PreRSymbols.reverse_eq_self_iff]

/-- Reversal commutes with relabeling. -/
@[simp]
theorem reverse_reindex {ι' : Type u'} [Fintype ι'] [DecidableEq ι'] {N' : FusionRules ι'}
    (σ : N.Equiv N') : (Q.reindex σ).reverse = Q.reverse.reindex σ :=
  RSymbols.ext <| funext₃ fun a b c ↦ by
    simp only [reverse_toPreRSymbols, PreRSymbols.reverse_R, reindex_R, reindex_Rinv]

/-- Reversal commutes with base change. -/
@[simp]
theorem reverse_map {L : Type v'} [CommSemiring L] (f : K →+* L) :
    (Q.map f).reverse = Q.reverse.map f :=
  toPreRSymbols_injective <| by
    simp only [reverse_toPreRSymbols, toPreRSymbols_map, PreRSymbols.reverse_map]

end RSymbols

end TauCeti
