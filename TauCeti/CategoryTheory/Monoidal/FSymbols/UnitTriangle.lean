/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Pre
import Mathlib.Algebra.Group.Idempotent
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# The unit triangles of F-symbols

The only unit condition in the definition of F-symbols is the triangle equation, which says that the
F-matrices with the unit in the second slot are identity matrices. The pentagon then implies the
same for the F-matrices with the unit in the third or in the first slot: `F^{abu}_d = 1` and
`F^{ubc}_d = 1`, under the canonical identifications of their rows and columns. In a monoidal
category these are the triangles that express the unitors of a tensor product.

Each F-matrix needs only one pentagon, at `(a, b, u, u, d)` and at `(u, u, b, c, d)`. That pentagon
and the triangle equation say that the matrix is idempotent, and it is invertible. So the results
are stated for pre-F-symbols that satisfy this pentagon.

## Main results

* `TauCeti.PreFSymbols.F_unit_third` and `TauCeti.PreFSymbols.Finv_unit_third`: the matrix
  `F^{abu}_d` and its inverse are identity matrices.
* `TauCeti.PreFSymbols.F_unit_first` and `TauCeti.PreFSymbols.Finv_unit_first`: the matrix
  `F^{ubc}_d` and its inverse are identity matrices.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), Proposition 2.2.4.
-/

public section

namespace TauCeti

namespace PreFSymbols

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} (P : PreFSymbols R N)

/-- Both unit triangles in the third slot, as equations between square matrices. -/
private theorem unit_third {a b d : ι} (h : P.PentagonAt a b N.unit N.unit d) :
    (Matrix.of fun i l ↦ P.F a b N.unit d ⟨d, i, N.unitRight d⟩ ⟨b, N.unitRight b, l⟩) = 1 ∧
      (Matrix.of fun l i ↦
        P.Finv a b N.unit d ⟨b, N.unitRight b, l⟩ ⟨d, i, N.unitRight d⟩) = 1 := by
  have hd (a : ι) : (default : Fin (N.N a N.unit a)) = N.unitRight a := Subsingleton.elim _ _
  let A : Matrix (Fin (N.N a b d)) (Fin (N.N a b d)) R := Matrix.of fun i l ↦
    P.F a b N.unit d ⟨d, i, N.unitRight d⟩ ⟨b, N.unitRight b, l⟩
  let B : Matrix (Fin (N.N a b d)) (Fin (N.N a b d)) R := Matrix.of fun l i ↦
    P.Finv a b N.unit d ⟨b, N.unitRight b, l⟩ ⟨d, i, N.unitRight d⟩
  have hA : IsIdempotentElem A := by
    rw [isIdempotentElem_iff]
    ext i n
    have hp := P.pentagonAt_iff .. |>.mp h d d N.unit b i (N.unitRight d) (N.unitRight d)
      (N.unitLeft N.unit) (N.unitRight b) n
    rw [Fintype.sum_eq_single b fun t ht ↦ Fintype.sum_eq_zero _ fun x ↦
      absurd (N.eq_of_unit_right x) ht.symm] at hp
    simpa [A, hd, P.triangle, Matrix.mul_apply] using hp.symm
  have hBA : B * A = 1 := by
    ext l n
    have hp := congr($(P.Finv_mul_F a b N.unit d) ⟨b, N.unitRight b, l⟩ ⟨b, N.unitRight b, n⟩)
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single d fun e he ↦
      Fintype.sum_eq_zero _ fun x ↦ absurd (N.eq_of_unit_right x.2) he] at hp
    simpa [A, B, hd, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.one_apply] using hp
  -- `A` is idempotent, and invertible since it is square with a left inverse.
  have hA' : A = 1 :=
    (IsIdempotentElem.iff_eq_one_of_isUnit (.of_mul_eq_one_right B hBA)).mp hA
  exact ⟨hA', by rwa [hA', mul_one] at hBA⟩

/-- **The unit triangle in the third slot**: `F^{abu}_d` is the identity matrix, for the canonical
identification of its rows and columns. Only the pentagon at `(a, b, u, u, d)` is used. -/
theorem F_unit_third {a b d : ι} (h : P.PentagonAt a b N.unit N.unit d) (i l : Fin (N.N a b d)) :
    P.F a b N.unit d ⟨d, i, N.unitRight d⟩ ⟨b, N.unitRight b, l⟩ = if i = l then 1 else 0 := by
  simpa [Matrix.one_apply] using congr($((P.unit_third h).1) i l)

/-- The unit triangle in the third slot for the inverse F-matrix `(F^{abu}_d)⁻¹`. -/
theorem Finv_unit_third {a b d : ι} (h : P.PentagonAt a b N.unit N.unit d)
    (l i : Fin (N.N a b d)) :
    P.Finv a b N.unit d ⟨b, N.unitRight b, l⟩ ⟨d, i, N.unitRight d⟩ = if l = i then 1 else 0 := by
  simpa [Matrix.one_apply] using congr($((P.unit_third h).2) l i)

/-- Both unit triangles in the first slot, as equations between square matrices. -/
private theorem unit_first {b c d : ι} (h : P.PentagonAt N.unit N.unit b c d) :
    (Matrix.of fun j k ↦ P.F N.unit b c d ⟨b, N.unitLeft b, j⟩ ⟨d, k, N.unitLeft d⟩) = 1 ∧
      (Matrix.of fun k j ↦
        P.Finv N.unit b c d ⟨d, k, N.unitLeft d⟩ ⟨b, N.unitLeft b, j⟩) = 1 := by
  have hd (a : ι) : (default : Fin (N.N N.unit a a)) = N.unitLeft a := Subsingleton.elim _ _
  let A : Matrix (Fin (N.N b c d)) (Fin (N.N b c d)) R := Matrix.of fun j k ↦
    P.F N.unit b c d ⟨b, N.unitLeft b, j⟩ ⟨d, k, N.unitLeft d⟩
  let B : Matrix (Fin (N.N b c d)) (Fin (N.N b c d)) R := Matrix.of fun k j ↦
    P.Finv N.unit b c d ⟨d, k, N.unitLeft d⟩ ⟨b, N.unitLeft b, j⟩
  have hA : IsIdempotentElem A := by
    rw [isIdempotentElem_iff]
    ext j k
    have hp := P.pentagonAt_iff .. |>.mp h N.unit b d d (N.unitRight N.unit) (N.unitLeft b) j k
      (N.unitLeft d) (N.unitLeft d)
    rw [Fintype.sum_eq_single b fun t ht ↦ Fintype.sum_eq_zero _ fun x ↦
      absurd (N.eq_of_unit_left x) ht.symm] at hp
    simpa [A, hd, P.triangle, Matrix.mul_apply] using hp.symm
  have hBA : B * A = 1 := by
    ext k n
    have hp := congr($(P.Finv_mul_F N.unit b c d) ⟨d, k, N.unitLeft d⟩ ⟨d, n, N.unitLeft d⟩)
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single b fun e he ↦
      Fintype.sum_eq_zero _ fun x ↦ absurd (N.eq_of_unit_left x.1) he.symm] at hp
    simpa [A, B, hd, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.one_apply] using hp
  -- `A` is idempotent, and invertible since it is square with a left inverse.
  have hA' : A = 1 :=
    (IsIdempotentElem.iff_eq_one_of_isUnit (.of_mul_eq_one_right B hBA)).mp hA
  exact ⟨hA', by rwa [hA', mul_one] at hBA⟩

/-- **The unit triangle in the first slot**: `F^{ubc}_d` is the identity matrix, for the canonical
identification of its rows and columns. Only the pentagon at `(u, u, b, c, d)` is used. -/
theorem F_unit_first {b c d : ι} (h : P.PentagonAt N.unit N.unit b c d) (j k : Fin (N.N b c d)) :
    P.F N.unit b c d ⟨b, N.unitLeft b, j⟩ ⟨d, k, N.unitLeft d⟩ = if j = k then 1 else 0 := by
  simpa [Matrix.one_apply] using congr($((P.unit_first h).1) j k)

/-- The unit triangle in the first slot for the inverse F-matrix `(F^{ubc}_d)⁻¹`. -/
theorem Finv_unit_first {b c d : ι} (h : P.PentagonAt N.unit N.unit b c d)
    (k j : Fin (N.N b c d)) :
    P.Finv N.unit b c d ⟨d, k, N.unitLeft d⟩ ⟨b, N.unitLeft b, j⟩ = if k = j then 1 else 0 := by
  simpa [Matrix.one_apply] using congr($((P.unit_first h).2) k j)

end PreFSymbols

end TauCeti
