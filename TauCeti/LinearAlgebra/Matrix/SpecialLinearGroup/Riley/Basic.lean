/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.GroupTheory.FreeGroup.RevSwap
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Riley's pair of matrices and Riley's criterion

Over a commutative ring `R`, a unit `l` and an element `u` give **Riley's pair**

`A = !![l, 1; 0, l⁻¹]`, `B = !![l, 0; -u, l⁻¹]`

in `SL(2, R)`, normalized so that `tr A = tr B = l + l⁻¹` and `tr (A B⁻¹) = 2 + u`. It defines a
homomorphism `ρ` from the free group on `a, b` to `SL(2, R)`. The **Riley value** of a word `v` is
`F_v = V₀₀ + (l⁻¹ - l) V₀₁`, where `V = ρ(v)`.

**Riley's criterion** says that for a word `v` which is palindromic up to exchanging its letters
(it is fixed by the anti-automorphism `FreeGroup.revSwap`) the matrix relation `V A = B V` is the
single equation `F_v = 0`. In fact `V A - B V = F_v • (A - B)`. The four entries of the relation
of a two-bridge knot group `⟨a, b | v a = b v⟩` thus reduce to one polynomial equation in `l`,
`l⁻¹` and `u`, over every commutative ring.

The reason is a symmetry of the pair. With `D = diag(1, -u)`, `D Aᵀ = B D` and `D Bᵀ = A D`, so
`D ρ(w)ᵀ = ρ(w') D` for every word `w`, where `w'` is `w` reversed with its letters exchanged. If
`w' = w` this says `V₁₀ = -u V₀₁`.

## Main definitions

* `TauCeti.rileyA`, `TauCeti.rileyB`: Riley's pair.
* `TauCeti.rileyRep`: the homomorphism from the free group on two letters.
* `TauCeti.rileyValue`: the Riley value of a word.

## Main results

* `TauCeti.coe_rileyRep_mul_rileyA_sub_rileyB_mul_coe_rileyRep`: `V A - B V = F_v • (A - B)` for
  a word `v` fixed by `FreeGroup.revSwap`.
* `TauCeti.rileyRep_mul_of_zero_eq_iff_rileyValue_eq_zero`: Riley's criterion, for a word fixed by
  `FreeGroup.revSwap`.
* `TauCeti.commute_rileyA_rileyB_iff`: `A` and `B` commute exactly when `u = 0` and `l = l⁻¹`.

## References

* R. Riley, *Nonabelian representations of 2-bridge knot groups*, Quart. J. Math. Oxford Ser. (2)
  35 (1984), Theorem 1.
* M. L. Macasieb, K. L. Petersen, R. M. van Luijk, *On character varieties of two-bridge knot
  groups*, Proc. Lond. Math. Soc. (3) 103 (2011), §2.2.2 (the normalization, with `r = 2 + u`)
  and Proposition 2.2 (the criterion over `ℚ`).
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti

open FreeGroup (of revSwap)

variable {R : Type*} [CommRing R]

/-- Riley's upper triangular matrix `!![l, 1; 0, l⁻¹]`. -/
def rileyA (l : Rˣ) : SL(2, R) :=
  ⟨!![(l : R), 1; 0, ((l⁻¹ : Rˣ) : R)], by simp [det_fin_two]⟩

/-- Riley's lower triangular matrix `!![l, 0; -u, l⁻¹]`, normalized so that
`tr (A B⁻¹) = 2 + u` for `A = TauCeti.rileyA l`. -/
def rileyB (l : Rˣ) (u : R) : SL(2, R) :=
  ⟨!![(l : R), 0; -u, ((l⁻¹ : Rˣ) : R)], by simp [det_fin_two]⟩

/-- The matrix of `TauCeti.rileyA l`. -/
@[simp]
theorem coe_rileyA (l : Rˣ) :
    (rileyA l : Matrix (Fin 2) (Fin 2) R) = !![(l : R), 1; 0, ((l⁻¹ : Rˣ) : R)] :=
  (rfl)

/-- The matrix of `TauCeti.rileyB l u`. -/
@[simp]
theorem coe_rileyB (l : Rˣ) (u : R) :
    (rileyB l u : Matrix (Fin 2) (Fin 2) R) = !![(l : R), 0; -u, ((l⁻¹ : Rˣ) : R)] :=
  (rfl)

/-- `tr A = l + l⁻¹` for Riley's first matrix. -/
theorem trace_rileyA (l : Rˣ) :
    (rileyA l : Matrix (Fin 2) (Fin 2) R).trace = l + ((l⁻¹ : Rˣ) : R) := by
  simp [trace_fin_two]

/-- `tr B = l + l⁻¹` for Riley's second matrix. -/
theorem trace_rileyB (l : Rˣ) (u : R) :
    (rileyB l u : Matrix (Fin 2) (Fin 2) R).trace = l + ((l⁻¹ : Rˣ) : R) := by
  simp [trace_fin_two]

/-- The normalization of Riley's pair: `tr (A B⁻¹) = 2 + u`. -/
theorem trace_rileyA_mul_inv_rileyB (l : Rˣ) (u : R) :
    ((rileyA l * (rileyB l u)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = 2 + u := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_rileyA, coe_rileyB]
  simp [trace_fin_two, adjugate_fin_two]
  ring

/-- `tr (B A⁻¹) = 2 + u` for Riley's pair. -/
theorem trace_rileyB_mul_inv_rileyA (l : Rˣ) (u : R) :
    ((rileyB l u * (rileyA l)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = 2 + u := by
  rw [← trace_rileyA_mul_inv_rileyB l u,
    ← SpecialLinearGroup.trace_inv_fin_two (rileyA l * (rileyB l u)⁻¹), _root_.mul_inv_rev, inv_inv]

/-- Riley's matrices commute exactly when `u = 0` and `l = l⁻¹`. -/
theorem commute_rileyA_rileyB_iff (l : Rˣ) (u : R) :
    Commute (rileyA l) (rileyB l u) ↔ u = 0 ∧ l = l⁻¹ := by
  simp only [commute_iff_eq, SpecialLinearGroup.ext_iff, SpecialLinearGroup.coe_mul, coe_rileyA,
    coe_rileyB, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨h₀₀, h₀₁⟩, -⟩
    exact ⟨by simpa using h₀₀, Units.ext (by simpa using h₀₁.symm)⟩
  · rintro ⟨rfl, hl⟩
    rw [← hl]
    simp

/-- The homomorphism from the free group on `a, b` to `SL(2, R)` sending `a` and `b` to Riley's
matrices. -/
def rileyRep (l : Rˣ) (u : R) : FreeGroup (Fin 2) →* SL(2, R) :=
  FreeGroup.lift ![rileyA l, rileyB l u]

/-- `TauCeti.rileyRep l u` sends the letter `a` to `TauCeti.rileyA l`. -/
@[simp]
theorem rileyRep_of_zero (l : Rˣ) (u : R) : rileyRep l u (of 0) = rileyA l := by
  simp [rileyRep]

/-- `TauCeti.rileyRep l u` sends the letter `b` to `TauCeti.rileyB l u`. -/
@[simp]
theorem rileyRep_of_one (l : Rˣ) (u : R) : rileyRep l u (of 1) = rileyB l u := by
  simp [rileyRep]

/-- The **Riley value** `F_v = V₀₀ + (l⁻¹ - l) V₀₁` of a word `v`, where `V` is the image of `v`
under `TauCeti.rileyRep l u`. -/
def rileyValue (v : FreeGroup (Fin 2)) (l : Rˣ) (u : R) : R :=
  (rileyRep l u v : Matrix (Fin 2) (Fin 2) R) 0 0 +
    (((l⁻¹ : Rˣ) : R) - l) * (rileyRep l u v : Matrix (Fin 2) (Fin 2) R) 0 1

/-- The defining formula of `TauCeti.rileyValue`. -/
theorem rileyValue_def (v : FreeGroup (Fin 2)) (l : Rˣ) (u : R) :
    rileyValue v l u = (rileyRep l u v : Matrix (Fin 2) (Fin 2) R) 0 0 +
      (((l⁻¹ : Rˣ) : R) - l) * (rileyRep l u v : Matrix (Fin 2) (Fin 2) R) 0 1 :=
  (rfl)

/-- The Riley value of the empty word is `1`. -/
@[simp]
theorem rileyValue_one (l : Rˣ) (u : R) : rileyValue 1 l u = 1 := by
  simp [rileyValue]

/-- The symmetry of Riley's pair: with `D = diag(1, -u)`, `D ρ(w)ᵀ = ρ(w') D`, where `w'` is the
word `w` reversed with its two letters exchanged. -/
theorem diagonal_mul_transpose_rileyRep (l : Rˣ) (u : R) (w : FreeGroup (Fin 2)) :
    diagonal ![1, -u] * (rileyRep l u w : Matrix (Fin 2) (Fin 2) R)ᵀ =
      (rileyRep l u (revSwap w).unop : Matrix (Fin 2) (Fin 2) R) * diagonal ![1, -u] := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    fin_cases i <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, diagonal_apply, mul_comm]
  | inv_of i _ =>
    fin_cases i <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, diagonal_apply, SpecialLinearGroup.coe_inv, adjugate_fin_two,
        mul_comm]
  | mul x y hx hy =>
    simp only [_root_.map_mul, SpecialLinearGroup.coe_mul, transpose_mul, MulOpposite.unop_mul]
    rw [← Matrix.mul_assoc, hy, Matrix.mul_assoc, hx, Matrix.mul_assoc]

/-- The image of a word that is palindromic up to exchanging its letters satisfies
`V₁₀ = -u V₀₁`. -/
theorem rileyRep_apply_one_zero {v : FreeGroup (Fin 2)} (hv : revSwap v = MulOpposite.op v)
    (l : Rˣ) (u : R) :
    (rileyRep l u v : Matrix (Fin 2) (Fin 2) R) 1 0 =
      -u * (rileyRep l u v : Matrix (Fin 2) (Fin 2) R) 0 1 := by
  have h := congrFun (congrFun (diagonal_mul_transpose_rileyRep l u v) 1) 0
  rw [hv, MulOpposite.unop_op] at h
  simpa [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] using h.symm

/-- **Riley's identity**: for a word `v` that is palindromic up to exchanging its letters, with
image `V`, `V A - B V = F_v • (A - B)`. -/
theorem coe_rileyRep_mul_rileyA_sub_rileyB_mul_coe_rileyRep {v : FreeGroup (Fin 2)}
    (hv : revSwap v = MulOpposite.op v) (l : Rˣ) (u : R) :
    (rileyRep l u v : Matrix (Fin 2) (Fin 2) R) * rileyA l -
        (rileyB l u : Matrix (Fin 2) (Fin 2) R) * rileyRep l u v =
      rileyValue v l u • ((rileyA l : Matrix (Fin 2) (Fin 2) R) - rileyB l u) := by
  have h := rileyRep_apply_one_zero hv l u
  rw [rileyValue_def, eta_fin_two (rileyRep l u v : Matrix (Fin 2) (Fin 2) R), h, coe_rileyA,
    coe_rileyB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Riley's identity for the inverse of a word `v` that is palindromic up to exchanging its
letters: `A V⁻¹ - V⁻¹ B = F_v • (A - B)`. -/
theorem rileyA_mul_coe_rileyRep_inv_sub_coe_rileyRep_inv_mul_rileyB {v : FreeGroup (Fin 2)}
    (hv : revSwap v = MulOpposite.op v) (l : Rˣ) (u : R) :
    (rileyA l : Matrix (Fin 2) (Fin 2) R) * rileyRep l u v⁻¹ -
        (rileyRep l u v⁻¹ : Matrix (Fin 2) (Fin 2) R) * rileyB l u =
      rileyValue v l u • ((rileyA l : Matrix (Fin 2) (Fin 2) R) - rileyB l u) := by
  have h := rileyRep_apply_one_zero hv l u
  rw [rileyValue_def, _root_.map_inv, SpecialLinearGroup.coe_inv, adjugate_fin_two, h, coe_rileyA,
    coe_rileyB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Riley's criterion**: for a word `v` that is palindromic up to exchanging its letters, Riley's
pair satisfies the relation `v a = b v` exactly when the Riley value of `v` vanishes. -/
theorem rileyRep_mul_of_zero_eq_iff_rileyValue_eq_zero {v : FreeGroup (Fin 2)}
    (hv : revSwap v = MulOpposite.op v) (l : Rˣ) (u : R) :
    rileyRep l u (v * of 0) = rileyRep l u (of 1 * v) ↔ rileyValue v l u = 0 := by
  have h := coe_rileyRep_mul_rileyA_sub_rileyB_mul_coe_rileyRep hv l u
  rw [_root_.map_mul, _root_.map_mul, rileyRep_of_zero, rileyRep_of_one,
    SpecialLinearGroup.ext_iff, Matrix.ext_iff, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, ← sub_eq_zero, h]
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, zero_smul]⟩
  simpa using congrFun (congrFun h0 0) 1

end TauCeti
