/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Geometric connectedness of the upper triangular subgroup of `SO_l^J`

Let `J_l` be the antidiagonal matrix and `B ⊆ SO_l^J` the subgroup of upper triangular matrices
`g` of determinant one with `g J_l gᵀ = J_l`
(`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular`). Over a field `k` of characteristic not
two, `B` is geometrically connected.

The proof writes the coordinate algebra of `B` over any field `K` with `2 ≠ 0` as a retract of a
domain, a localized polynomial ring. A point `g` of `B` factors as `g = diag(t) · u` with `t` in
the diagonal torus (`t_i t_{l-1-i} = 1`, and `1` in the middle) and `u` upper unitriangular. The
unipotent factor is the Cayley transform `u = (1 + Y)(1 - Y)⁻¹` of the strictly upper triangular
`Y = (u - 1)(u + 1)⁻¹`, which satisfies `J_l Yᵀ J_l = -Y`; since `Y` and `u - 1` are nilpotent,
both transforms are polynomials, and only the inverse of `2` is needed. The matrix `Y` is free in
its entries `(i, j)` with `i < j` and `i + j < l - 1`; the others are determined by
`J_l Yᵀ J_l = -Y`, which forces the antidiagonal entries to vanish when `2` is invertible.
Polynomial coordinates for the torus entries `t_i` and these entries of `Y`, with the `t_i`
inverted, give the parameter ring; the universal point of `B` evaluates the coordinates and
recovers itself, so the coordinate algebra embeds in the parameter ring, whose spectrum is
irreducible.

The argument follows `TauCeti.Algebra.AlgebraicGroup.Symplectic.IsotropicFlag.Connected`, with
the Cayley transform in place of the symmetric block.

## Main declarations

* `geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra` (in the namespace
  `TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular`): the upper triangular subgroup of
  `SO_l^J` is geometrically connected over a field of characteristic not two.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21, for the decomposition of a trigonalizable group as
  a torus times its unipotent part.
-/

public section

open Matrix Polynomial WithConv CategoryTheory

namespace TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular

variable {S : Type*} [CommRing S] {l : ℕ}

/-- The adjoint `J_l Yᵀ J_l` for the form `J_l`. -/
private def formAdjoint (Y : Matrix (Fin l) (Fin l) S) : Matrix (Fin l) (Fin l) S :=
  formMatrix S l * Yᵀ * formMatrix S l

private theorem formAdjoint_apply (Y : Matrix (Fin l) (Fin l) S) (i j : Fin l) :
    formAdjoint Y i j = Y (Fin.rev j) (Fin.rev i) := by
  rw [formAdjoint, mul_formMatrix_apply, formMatrix_mul_apply, transpose_apply]

private theorem formAdjoint_mul (Y Z : Matrix (Fin l) (Fin l) S) :
    formAdjoint (Y * Z) = formAdjoint Z * formAdjoint Y := by
  simp only [formAdjoint, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (formMatrix S l) (formMatrix S l) (Yᵀ * formMatrix S l),
    formMatrix_mul_self, Matrix.one_mul]

private theorem formAdjoint_add (Y Z : Matrix (Fin l) (Fin l) S) :
    formAdjoint (Y + Z) = formAdjoint Y + formAdjoint Z := by
  simp only [formAdjoint, transpose_add, Matrix.mul_add, Matrix.add_mul]

private theorem formAdjoint_algebraMap (c : S) :
    formAdjoint (algebraMap S (Matrix (Fin l) (Fin l) S) c) = algebraMap S _ c := by
  rw [formAdjoint, algebraMap_eq_diagonal, diagonal_transpose, ← algebraMap_eq_diagonal,
    ← Algebra.commutes, Matrix.mul_assoc, formMatrix_mul_self, Matrix.mul_one]

private theorem formAdjoint_one : formAdjoint (1 : Matrix (Fin l) (Fin l) S) = 1 := by
  simpa using formAdjoint_algebraMap (l := l) (1 : S)

private theorem formAdjoint_neg (Y : Matrix (Fin l) (Fin l) S) :
    formAdjoint (-Y) = -formAdjoint Y := by
  simp only [formAdjoint, transpose_neg, Matrix.mul_neg, Matrix.neg_mul]

private theorem formAdjoint_aeval (Y : Matrix (Fin l) (Fin l) S) (p : S[X]) :
    formAdjoint (aeval Y p) = aeval (formAdjoint Y) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, formAdjoint_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, formAdjoint_mul, formAdjoint_algebraMap,
      ← Algebra.commutes]
    congr 1
    induction n with
    | zero => rw [pow_zero, pow_zero, formAdjoint_one]
    | succ n ih => rw [pow_succ, pow_succ', formAdjoint_mul, ih]

private theorem mul_formMatrix_mul_transpose_eq_iff (g : Matrix (Fin l) (Fin l) S) :
    g * formMatrix S l * gᵀ = formMatrix S l ↔ g * formAdjoint g = 1 := by
  constructor
  · intro h
    rw [formAdjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, formMatrix_mul_self]
  · intro h
    calc g * formMatrix S l * gᵀ = g * formAdjoint g * formMatrix S l := by
          rw [formAdjoint, Matrix.mul_assoc g, Matrix.mul_assoc g, Matrix.mul_assoc,
            formMatrix_mul_self, Matrix.mul_one]
      _ = formMatrix S l := by rw [h, Matrix.one_mul]

open Finset in
/-- The Cayley transform `(1 + Y)(1 - Y)⁻¹` of a matrix `Y` with `Y ^ l = 0`, written without
inverses as `(1 + Y) (1 + Y + ⋯ + Y ^ (l - 1))`. -/
private def cayley (Y : Matrix (Fin l) (Fin l) S) : Matrix (Fin l) (Fin l) S :=
  (1 + Y) * ∑ i ∈ range l, Y ^ i

open Finset in
private theorem cayley_eq_aeval (Y : Matrix (Fin l) (Fin l) S) :
    cayley Y = aeval Y ((1 + X) * ∑ i ∈ range l, (X : S[X]) ^ i) := by
  simp [cayley, map_sum]

open Finset in
private theorem cayley_mul_formAdjoint {Y : Matrix (Fin l) (Fin l) S} (hY : Y ^ l = 0)
    (hadj : formAdjoint Y = -Y) : cayley Y * formAdjoint (cayley Y) = 1 := by
  rw [cayley_eq_aeval, formAdjoint_aeval, hadj]
  have h1 := mul_neg_geom_sum (X : S[X]) l
  have h2 := mul_neg_geom_sum (-X : S[X]) l
  have h3 : aeval (-Y) ((1 + X) * ∑ i ∈ range l, (X : S[X]) ^ i) =
      aeval Y ((1 - X) * ∑ i ∈ range l, (-X : S[X]) ^ i) := by
    simp [map_sum, sub_eq_add_neg]
  rw [h3, ← map_mul]
  set G : S[X] := ∑ i ∈ range l, (X : S[X]) ^ i
  set G' : S[X] := ∑ i ∈ range l, (-X : S[X]) ^ i
  have h4 : ((1 + X) * G) * ((1 - X) * G') = (1 - X ^ l) * (1 - (-X) ^ l) := by
    rw [← h1, ← h2]; ring
  rw [h4]
  rw [map_mul, map_sub, map_sub, map_pow, map_pow, map_neg, aeval_X, neg_pow, hY, mul_zero,
    map_one, sub_zero, mul_one]

open Finset in
/-- `1 - Y` has the right inverse `1 + Y + ⋯ + Y ^ (l - 1)` when `Y ^ l = 0`. -/
private theorem one_sub_mul_geom_sum {Y : Matrix (Fin l) (Fin l) S} (hY : Y ^ l = 0) :
    (1 - Y) * ∑ i ∈ range l, Y ^ i = 1 := by
  rw [mul_neg_geom_sum, hY, sub_zero]

private theorem cayley_mul_one_sub {Y : Matrix (Fin l) (Fin l) S} (hY : Y ^ l = 0) :
    cayley Y * (1 - Y) = 1 + Y := by
  have hc : Commute (∑ i ∈ Finset.range l, Y ^ i) (1 - Y) :=
    (Commute.sum_left _ _ _ fun i _ ↦ ((Commute.one_right _).sub_right
      ((Commute.refl Y).pow_left i)))
  rw [cayley, Matrix.mul_assoc, hc.eq, one_sub_mul_geom_sum hY, Matrix.mul_one]

section Inverse

/-- Polynomials in the same matrix commute. -/
private theorem commute_aeval (Y : Matrix (Fin l) (Fin l) S) (p q : S[X]) :
    Commute (aeval Y p) (aeval Y q) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

private theorem one_add_eq_aeval (u : Matrix (Fin l) (Fin l) S) :
    u + 1 = aeval (u - 1) (C (2 : S) + X) := by
  rw [map_add, aeval_C, aeval_X, map_ofNat, ← one_add_one_eq_two]
  abel

variable [Invertible (2 : S)]

open Finset in
/-- The polynomial `½ ∑_{i < l} (-t / 2) ^ i`, inverse to `2 + t` modulo `t ^ l`. -/
private noncomputable def halfInvPoly (l : ℕ) : S[X] :=
  C (⅟2 : S) * ∑ i ∈ range l, (C (-⅟2 : S) * X) ^ i

private theorem two_add_mul_halfInvPoly :
    (C (2 : S) + X) * halfInvPoly l = 1 - (C (-⅟2 : S) * X) ^ l := by
  rw [halfInvPoly, ← mul_neg_geom_sum, ← mul_assoc]
  congr 1
  rw [add_mul, ← C_mul, mul_invOf_self, C_1, map_neg, neg_mul, sub_neg_eq_add, mul_comm]

/-- The inverse Cayley transform `(u - 1)(u + 1)⁻¹` of a unipotent matrix `u`, written as
`(u - 1)` times the polynomial inverse of `u + 1`. -/
private noncomputable def cayleyInv (u : Matrix (Fin l) (Fin l) S) : Matrix (Fin l) (Fin l) S :=
  aeval (u - 1) (X * halfInvPoly (S := S) l)

variable {u : Matrix (Fin l) (Fin l) S} (hu : (u - 1) ^ l = 0)

include hu

private theorem one_add_mul_aeval_halfInvPoly :
    (u + 1) * aeval (u - 1) (halfInvPoly (S := S) l) = 1 := by
  rw [one_add_eq_aeval, ← map_mul, two_add_mul_halfInvPoly, map_sub, map_one, map_pow, map_mul,
    aeval_C, aeval_X, (Algebra.commute_algebraMap_left _ _).mul_pow, hu, mul_zero, sub_zero]

private theorem aeval_halfInvPoly_mul_one_add :
    aeval (u - 1) (halfInvPoly (S := S) l) * (u + 1) = 1 := by
  rw [one_add_eq_aeval, (commute_aeval _ _ _).eq, ← one_add_eq_aeval,
    one_add_mul_aeval_halfInvPoly hu]

omit hu in
private theorem commute_cayleyInv_one_add : Commute (cayleyInv u) (u + 1) := by
  rw [one_add_eq_aeval u]
  exact commute_aeval _ _ _

private theorem cayleyInv_mul_one_add : cayleyInv u * (u + 1) = u - 1 := by
  rw [cayleyInv, map_mul, aeval_X, Matrix.mul_assoc, aeval_halfInvPoly_mul_one_add hu,
    Matrix.mul_one]

private theorem cayleyInv_pow : cayleyInv u ^ l = 0 := by
  have hc : Commute (u - 1) (aeval (u - 1) (halfInvPoly (S := S) l)) := by
    simpa using commute_aeval (u - 1) X (halfInvPoly l)
  rw [cayleyInv, map_mul, aeval_X, hc.mul_pow, hu, zero_mul]

private theorem formAdjoint_cayleyInv (hadj : u * formAdjoint u = 1) :
    formAdjoint (cayleyInv u) = -cayleyInv u := by
  set Y := cayleyInv u
  have h1 : Y * (u + 1) = u - 1 := cayleyInv_mul_one_add hu
  have h2 := congrArg formAdjoint h1
  rw [formAdjoint_mul, formAdjoint_add, formAdjoint_one, sub_eq_add_neg, formAdjoint_add,
    formAdjoint_neg, formAdjoint_one] at h2
  have h3 : (u + 1) * formAdjoint Y = 1 - u := by
    have h4 : (u + 1) * formAdjoint Y = u * ((formAdjoint u + 1) * formAdjoint Y) := by
      rw [← Matrix.mul_assoc, Matrix.mul_add, hadj, Matrix.mul_one, add_comm]
    rw [h4, h2, Matrix.mul_add, hadj, Matrix.mul_neg, Matrix.mul_one, ← sub_eq_add_neg]
  have h5 : (u + 1) * (formAdjoint Y + Y) = 0 := by
    rw [Matrix.mul_add, h3, ← (commute_cayleyInv_one_add (S := S)).eq, h1]
    abel
  have h6 := congrArg (aeval (u - 1) (halfInvPoly (S := S) l) * ·) h5
  simp only [← Matrix.mul_assoc, aeval_halfInvPoly_mul_one_add hu, Matrix.one_mul,
    Matrix.mul_zero] at h6
  exact eq_neg_of_add_eq_zero_left h6

private theorem cayley_cayleyInv : cayley (cayleyInv u) = u := by
  set Y := cayleyInv u
  have hY : Y ^ l = 0 := cayleyInv_pow hu
  have h1 : u * (1 - Y) = 1 + Y := by
    have h2 : (u + 1) * Y = u - 1 := by
      rw [← (commute_cayleyInv_one_add (S := S)).eq]; exact cayleyInv_mul_one_add hu
    rw [Matrix.mul_sub, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.one_mul] at h2
    rw [← sub_eq_zero] at h2 ⊢
    rw [← neg_eq_zero, ← h2]
    abel
  calc cayley Y = cayley Y * ((1 - Y) * ∑ i ∈ Finset.range l, Y ^ i) := by
        rw [one_sub_mul_geom_sum hY, Matrix.mul_one]
    _ = u := by
        rw [← Matrix.mul_assoc, cayley_mul_one_sub hY, ← h1, Matrix.mul_assoc,
          one_sub_mul_geom_sum hY, Matrix.mul_one]

end Inverse

/-! ### Triangularity -/

section Triangular

variable {Y u : Matrix (Fin l) (Fin l) S}

private theorem pow_eq_zero_of_strict (hY : Y.IsUpperTriangular) (hd : ∀ i, Y i i = 0) :
    Y ^ l = 0 := by
  simpa using pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hY hd

private theorem isUpperUnitriangular_cayley (hY : Y.IsUpperTriangular) (hd : ∀ i, Y i i = 0) :
    (cayley Y).IsUpperUnitriangular := by
  have h1 : (1 + Y).IsUpperUnitriangular := (isUpperUnitriangular_iff _).mpr
    ⟨blockTriangular_one.add hY, fun i ↦ by rw [Matrix.add_apply, one_apply_eq, hd, add_zero]⟩
  simpa [cayley] using h1.mul
    (isUpperUnitriangular_geom_sum_card_of_isUpperTriangular_of_diag_eq_zero hY hd)

private theorem isUpperTriangular_aeval (hY : Y.IsUpperTriangular) (p : S[X]) :
    (aeval Y p).IsUpperTriangular := by
  have h : Algebra.adjoin S {Y} ≤ blockTriangularSubalgebra S S id :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hY)
  exact h (aeval_mem_adjoin_singleton S Y)

private theorem isUpperTriangular_cayleyInv [Invertible (2 : S)] (hu : u.IsUpperUnitriangular) :
    (cayleyInv u).IsUpperTriangular ∧ ∀ i, cayleyInv u i i = 0 := by
  have hN := hu.isUpperTriangular_sub_one
  have hW := isUpperTriangular_aeval hN (halfInvPoly (S := S) l)
  rw [cayleyInv, map_mul, aeval_X]
  exact ⟨hN.mul hW, fun i ↦ by
    rw [mul_apply_diag_of_isUpperTriangular hN hW, hu.sub_one_apply_diag, zero_mul]⟩

end Triangular

/-! ### Parameters -/

section Parameters

variable {A : Type*} [CommRing A]

/-- The matrix with `x (i, j)` at `i < j`, `i + j < l - 1`, and the entries forced by
`formAdjoint Y = -Y` elsewhere above the diagonal. -/
private def nilMatrix (x : Fin l × Fin l → A) : Matrix (Fin l) (Fin l) A :=
  fun i j ↦ if i < j then
    if (i : ℕ) + j < l - 1 then x (i, j)
    else if l - 1 < (i : ℕ) + j then -x (Fin.rev j, Fin.rev i) else 0
  else 0

private theorem isUpperTriangular_nilMatrix (x : Fin l × Fin l → A) :
    (nilMatrix x).IsUpperTriangular := fun i j hij ↦ by
  have h : ¬ i < j := not_lt_of_gt hij
  simp [nilMatrix, h]

private theorem nilMatrix_apply_self (x : Fin l × Fin l → A) (i : Fin l) : nilMatrix x i i = 0 := by
  simp [nilMatrix]

private theorem formAdjoint_nilMatrix (x : Fin l × Fin l → A) :
    formAdjoint (nilMatrix x) = -nilMatrix x := by
  ext i j
  rw [formAdjoint_apply, Matrix.neg_apply, nilMatrix, nilMatrix]
  simp only [Fin.rev_lt_rev, Fin.val_rev, Fin.rev_rev]
  split_ifs <;> rw [Fin.lt_def] at * <;> first | (exfalso; omega) | simp

private theorem eq_nilMatrix [Invertible (2 : A)] {Y : Matrix (Fin l) (Fin l) A}
    (hY : Y.IsUpperTriangular) (hd : ∀ i, Y i i = 0) (hadj : formAdjoint Y = -Y) :
    Y = nilMatrix fun p ↦ Y p.1 p.2 := by
  ext i j
  have h := congrFun (congrFun hadj i) j
  rw [formAdjoint_apply, Matrix.neg_apply] at h
  rw [nilMatrix]
  split_ifs with h1 h2 h3
  · rfl
  · dsimp only; rw [h, neg_neg]
  · have hj : j = Fin.rev i := by
      ext; simp only [Fin.val_rev]; omega
    subst hj
    rw [Fin.rev_rev] at h
    have h2 : (2 : A) * Y i (Fin.rev i) = 0 := by rw [two_mul]; nth_rw 1 [h]; exact neg_add_cancel _
    have h3 : ⅟2 * (2 * Y i (Fin.rev i)) = ⅟2 * 0 := by rw [h2]
    rwa [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h3
  · rcases (not_lt.mp h1).lt_or_eq with h4 | h4
    · exact hY h4
    · rw [h4, hd]

/-- The diagonal entries `t_i`, `1`, `t_{l - 1 - i}⁻¹` of the diagonal torus of `SO_l^J`, for
`i < l - 1 - i`, `i = l - 1 - i` and `i > l - 1 - i`. -/
private def torusEntry (t : Fin l → Aˣ) (i : Fin l) : A :=
  if (i : ℕ) < Fin.rev i then t i else if (Fin.rev i : ℕ) < i then ↑(t (Fin.rev i))⁻¹ else 1

private theorem torusEntry_mul_rev (t : Fin l → Aˣ) (i : Fin l) :
    torusEntry t i * torusEntry t (Fin.rev i) = 1 := by
  simp only [torusEntry, Fin.rev_rev]
  split_ifs <;> first | (exfalso; omega) | simp

private theorem torusEntry_inv_mul (t : Fin l → Aˣ) (i : Fin l) :
    torusEntry (fun j ↦ (t j)⁻¹) i * torusEntry t i = 1 := by
  simp only [torusEntry, inv_inv]
  split_ifs <;> simp

private theorem prod_torusEntry (t : Fin l → Aˣ) : ∏ i, torusEntry t i = 1 := by
  refine Finset.prod_ninvolution Fin.rev (torusEntry_mul_rev t) (fun i hi hrev ↦ hi ?_)
    (fun _ ↦ Finset.mem_univ _) Fin.rev_rev
  have _h : (i : ℕ) = Fin.rev i := by rw [hrev]
  have h1 : ¬ ((i : ℕ) < Fin.rev i) := by omega
  have h2 : ¬ ((Fin.rev i : ℕ) < i) := by omega
  simp only [torusEntry, h1, h2, ↓reduceIte]

private theorem diagonal_torusEntry_mul_formMatrix_mul_transpose (t : Fin l → Aˣ) :
    diagonal (torusEntry t) * formMatrix A l * (diagonal (torusEntry t))ᵀ = formMatrix A l :=
  (diagonal_mul_formMatrix_mul_transpose_diagonal_eq_iff _).mpr (torusEntry_mul_rev t)

private theorem det_diagonal_torusEntry (t : Fin l → Aˣ) : (diagonal (torusEntry t)).det = 1 := by
  rw [det_diagonal, prod_torusEntry]

/-- For an upper triangular `g`, the entry of `g J_l gᵀ` at `(i, l - 1 - i)` is
`g i i * g (l - 1 - i) (l - 1 - i)`. -/
private theorem mul_formMatrix_mul_transpose_apply_rev {g : Matrix (Fin l) (Fin l) A}
    (hg : g.IsUpperTriangular) (i : Fin l) :
    (g * formMatrix A l * gᵀ) i (Fin.rev i) = g i i * g (Fin.rev i) (Fin.rev i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · rw [mul_formMatrix_apply, transpose_apply, Fin.rev_rev]
  · intro j _ hji
    rw [mul_formMatrix_apply, transpose_apply]
    rcases lt_or_gt_of_ne hji with h | h
    · rw [show g (Fin.rev i) j = 0 from hg h, mul_zero]
    · rw [show g i (Fin.rev j) = 0 from hg (Fin.rev_lt_iff.mp h), zero_mul]
  · simp

section Decomposition

variable {g : Matrix (Fin l) (Fin l) A} (hg : g.IsUpperTriangular)
  (hform : g * formMatrix A l * gᵀ = formMatrix A l)

include hg hform

private theorem mul_apply_rev_eq_one (i : Fin l) : g i i * g (Fin.rev i) (Fin.rev i) = 1 := by
  rw [← mul_formMatrix_mul_transpose_apply_rev hg, hform, formMatrix_apply]
  simp

/-- The diagonal entries of an upper triangular point of `SO_l^J`, as units. -/
private def diagUnits (i : Fin l) : Aˣ :=
  Units.mkOfMulEqOne _ _ (mul_apply_rev_eq_one hg hform i)

private theorem apply_self_eq_torusEntry (hdet : g.det = 1) (i : Fin l) :
    g i i = torusEntry (diagUnits hg hform) i := by
  have hoff (j : Fin l) (hj : (j : ℕ) ≠ Fin.rev j) : g j j = torusEntry (diagUnits hg hform) j := by
    rw [torusEntry]
    split_ifs with h1 h2
    · rfl
    · conv_lhs => rw [← Fin.rev_rev j]
      rfl
    · omega
  by_cases hi : (i : ℕ) = Fin.rev i
  · let c : Fin l → A := fun j ↦ if (j : ℕ) = Fin.rev j then g j j else 1
    have hsplit (j : Fin l) : g j j = torusEntry (diagUnits hg hform) j * c j := by
      by_cases hj : (j : ℕ) = Fin.rev j
      · have h1 : ¬ ((j : ℕ) < Fin.rev j) := by omega
        have h2 : ¬ ((Fin.rev j : ℕ) < j) := by omega
        simp only [c, torusEntry, h1, h2, eq_true hj, ↓reduceIte, one_mul]
      · simp only [c, eq_false hj, ↓reduceIte, mul_one, hoff j hj]
    have hprod : ∏ j, c j = 1 := by
      rw [← hdet, det_of_isUpperTriangular hg, Finset.prod_congr rfl fun j _ ↦ hsplit j,
        Finset.prod_mul_distrib, prod_torusEntry, one_mul]
    rw [Finset.prod_eq_single i (fun j _ hji ↦ ?_) (by simp)] at hprod
    · have h1 : ¬ ((i : ℕ) < Fin.rev i) := by omega
      have h2 : ¬ ((Fin.rev i : ℕ) < i) := by omega
      simp only [torusEntry, h1, h2, ↓reduceIte]
      simpa only [c, eq_true hi, ↓reduceIte] using hprod
    · have hj : (j : ℕ) ≠ Fin.rev j := by
        intro hj; apply hji; ext; simp only [Fin.val_rev] at hi hj; omega
      simp only [c, eq_false hj, ↓reduceIte]
  · exact hoff i hi

/-- The unipotent part `diag(t)⁻¹ g` of an upper triangular point `g` of `SO_l^J`. -/
private def unipotentPart : Matrix (Fin l) (Fin l) A :=
  diagonal (torusEntry fun i ↦ (diagUnits hg hform i)⁻¹) * g

private theorem diagonal_torusEntry_mul_unipotentPart :
    diagonal (torusEntry (diagUnits hg hform)) * unipotentPart hg hform = g := by
  rw [unipotentPart, ← Matrix.mul_assoc, diagonal_mul_diagonal]
  convert Matrix.one_mul g
  rw [← diagonal_one]
  congr 1
  ext i
  rw [mul_comm, torusEntry_inv_mul]

private theorem isUpperUnitriangular_unipotentPart (hdet : g.det = 1) :
    (unipotentPart hg hform).IsUpperUnitriangular := by
  refine (isUpperUnitriangular_iff _).mpr ⟨(blockTriangular_diagonal _).mul hg, fun i ↦ ?_⟩
  rw [unipotentPart, diagonal_mul, apply_self_eq_torusEntry hg hform hdet, torusEntry_inv_mul]

private theorem unipotentPart_mul_formAdjoint :
    unipotentPart hg hform * formAdjoint (unipotentPart hg hform) = 1 := by
  rw [← mul_formMatrix_mul_transpose_eq_iff, unipotentPart, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (formMatrix A l), ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc g, hform, ← Matrix.mul_assoc]
  exact diagonal_torusEntry_mul_formMatrix_mul_transpose _

/-- **An upper triangular point of `SO_l^J` is `diag(t) · cayley(Y)`** for the diagonal units `t`
and the nilpotent `Y = cayleyInv (diag(t)⁻¹ g)`, when `2` is invertible. -/
private theorem diagonal_torusEntry_mul_cayley_nilMatrix [Invertible (2 : A)] (hdet : g.det = 1) :
    diagonal (torusEntry (diagUnits hg hform)) *
        cayley (nilMatrix fun p ↦ cayleyInv (unipotentPart hg hform) p.1 p.2) = g := by
  have hu := isUpperUnitriangular_unipotentPart hg hform hdet
  have hN : (unipotentPart hg hform - 1) ^ l = 0 :=
    pow_eq_zero_of_strict hu.isUpperTriangular_sub_one hu.sub_one_apply_diag
  obtain ⟨hY, hd⟩ := isUpperTriangular_cayleyInv hu
  rw [← eq_nilMatrix hY hd (formAdjoint_cayleyInv hN (unipotentPart_mul_formAdjoint hg hform)),
    cayley_cayleyInv hN, diagonal_torusEntry_mul_unipotentPart]

end Decomposition

end Parameters

/-! ### Maps of matrices -/

section Map

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

private theorem map_cayley (Y : Matrix (Fin l) (Fin l) A) :
    (cayley Y).map f = cayley (Y.map f) := by
  simp only [cayley, ← f.mapMatrix_apply, map_mul, map_add, map_one, map_sum, map_pow]

private theorem map_nilMatrix (x : Fin l × Fin l → A) :
    (nilMatrix x).map f = nilMatrix (f ∘ x) := by
  ext i j
  simp only [nilMatrix, Matrix.map_apply, Function.comp_apply]
  split_ifs <;> simp

private theorem map_torusEntry (t : Fin l → Aˣ) (i : Fin l) :
    f (torusEntry t i) = torusEntry (fun j ↦ Units.map f.toMonoidHom (t j)) i := by
  simp only [torusEntry]
  split_ifs <;> simp

end Map

/-! ### The parameter point -/

section ParameterPoint

variable {A : Type*} [CommRing A]

private theorem isUpperUnitriangular_cayley_nilMatrix (x : Fin l × Fin l → A) :
    (cayley (nilMatrix x)).IsUpperUnitriangular :=
  isUpperUnitriangular_cayley (isUpperTriangular_nilMatrix x) (nilMatrix_apply_self x)

/-- The matrix `diag(t) · cayley(Y)` built from torus parameters `t` and nilpotent parameters
`x`. -/
private def paramMatrix (t : Fin l → Aˣ) (x : Fin l × Fin l → A) : Matrix (Fin l) (Fin l) A :=
  diagonal (torusEntry t) * cayley (nilMatrix x)

private theorem det_paramMatrix (t : Fin l → Aˣ) (x : Fin l × Fin l → A) :
    (paramMatrix t x).det = 1 := by
  rw [paramMatrix, det_mul, det_diagonal_torusEntry,
    (isUpperUnitriangular_cayley_nilMatrix x).det_eq_one,
    one_mul]

private theorem paramMatrix_mem (t : Fin l → Aˣ) (x : Fin l × Fin l → A) :
    paramMatrix t x * formMatrix A l * (paramMatrix t x)ᵀ = formMatrix A l ∧
      (paramMatrix t x).IsUpperTriangular := by
  have hY := pow_eq_zero_of_strict (isUpperTriangular_nilMatrix x) (nilMatrix_apply_self x)
  have hC := (mul_formMatrix_mul_transpose_eq_iff _).mpr
    (cayley_mul_formAdjoint hY (formAdjoint_nilMatrix x))
  refine ⟨?_, (blockTriangular_diagonal _).mul
    (isUpperUnitriangular_cayley_nilMatrix x).isUpperTriangular⟩
  rw [paramMatrix, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (formMatrix A l), ← Matrix.mul_assoc (cayley _),
    ← Matrix.mul_assoc (cayley _), hC, ← Matrix.mul_assoc]
  exact diagonal_torusEntry_mul_formMatrix_mul_transpose t

end ParameterPoint

/-! ### The coordinate ring is a retract of a localized polynomial ring -/

section Retract

universe u

variable (K : Type u) [CommRing K] (l : ℕ)

/-- Polynomial parameters: torus coordinates `t i` and nilpotent coordinates `x (i, j)`. -/
private abbrev Parameters := MvPolynomial (Fin l ⊕ Fin l × Fin l) K

/-- The product of the torus coordinates. -/
private noncomputable def prodVars : Parameters K l := ∏ i : Fin l, MvPolynomial.X (Sum.inl i)

/-- The parameter ring, with the torus coordinates inverted. -/
private abbrev ParameterRing := Localization.Away (prodVars K l)

/-- The torus coordinates as units of the parameter ring. -/
private noncomputable def paramUnit (i : Fin l) : (ParameterRing K l)ˣ :=
  (isUnit_of_dvd_unit (_root_.map_dvd (algebraMap (Parameters K l) (ParameterRing K l))
    (Finset.dvd_prod_of_mem (fun j ↦ MvPolynomial.X (Sum.inl j)) (Finset.mem_univ i)))
    (IsLocalization.Away.algebraMap_isUnit (prodVars K l))).unit

/-- The nilpotent coordinates in the parameter ring. -/
private noncomputable def paramNil (p : Fin l × Fin l) : ParameterRing K l :=
  algebraMap (Parameters K l) (ParameterRing K l) (MvPolynomial.X (Sum.inr p))

/-- The universal parameter point `diag(t) · cayley(Y(x))`. -/
private noncomputable def parameterPoint : pointsSubgroup l (ParameterRing K l) :=
  ⟨Matrix.GeneralLinearGroup.mk'' (paramMatrix (paramUnit K l) (paramNil K l))
      (by rw [det_paramMatrix]; exact isUnit_one), by
    rw [mem_pointsSubgroup_iff, AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff]
    exact ⟨⟨det_paramMatrix _ _, (paramMatrix_mem _ _).1⟩, (paramMatrix_mem _ _).2⟩⟩

/-- The map induced by the universal parameter point. -/
private noncomputable def parameterAlgHom : coordinateHopfAlgebra K l →ₐ[K] ParameterRing K l :=
  ((pointsMulEquiv K l (A := ParameterRing K l)).symm (parameterPoint K l)).ofConv

/-- The universal upper triangular point of `SO_l^J`. -/
private noncomputable abbrev genericPoint : pointsSubgroup l (coordinateHopfAlgebra K l) :=
  pointsMulEquiv K l (A := coordinateHopfAlgebra K l)
    (toConv (AlgHom.id K (coordinateHopfAlgebra K l)))

/-- The universal matrix. -/
private noncomputable abbrev genericMatrix : Matrix (Fin l) (Fin l) (coordinateHopfAlgebra K l) :=
  ((genericPoint K l : GL (Fin l) (coordinateHopfAlgebra K l)) :
    Matrix (Fin l) (Fin l) (coordinateHopfAlgebra K l))

private theorem genericMatrix_prop :
    (genericMatrix K l).det = 1 ∧
      genericMatrix K l * formMatrix _ l * (genericMatrix K l)ᵀ = formMatrix _ l ∧
      (genericMatrix K l).IsUpperTriangular := by
  have h := (genericPoint K l).property
  rw [mem_pointsSubgroup_iff, AntidiagonalSpecialOrthogonal.mem_pointsSubgroup_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

variable [Invertible (2 : K)]

/-- `2` is invertible in the coordinate algebra when it is in `K`. -/
@[instance_reducible]
private noncomputable def invertibleTwo : Invertible (2 : coordinateHopfAlgebra K l) :=
  (Invertible.map (algebraMap K (coordinateHopfAlgebra K l)) 2).copy _
    (map_ofNat _ 2).symm

attribute [local instance] invertibleTwo

/-- Evaluate the parameters at the universal point: `t i ↦ g i i` and `x ↦ cayleyInv u`. -/
private noncomputable def evaluateParameters : Parameters K l →ₐ[K] coordinateHopfAlgebra K l :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ genericMatrix K l i i)
    (fun p ↦ cayleyInv (unipotentPart (genericMatrix_prop K l).2.2 (genericMatrix_prop K l).2.1)
      p.1 p.2))

private theorem evaluateParameters_prodVars : evaluateParameters K l (prodVars K l) = 1 := by
  rw [prodVars, map_prod]
  simp only [evaluateParameters, MvPolynomial.aeval_X, Sum.elim_inl]
  rw [← det_of_isUpperTriangular (genericMatrix_prop K l).2.2, (genericMatrix_prop K l).1]

private theorem isUnit_evaluateParameters_prodVars :
    IsUnit (evaluateParameters K l (prodVars K l)) := by
  rw [evaluateParameters_prodVars]; exact isUnit_one

/-- Evaluation of the localized parameters at the universal point. -/
private noncomputable def evaluateParameterRing :
    ParameterRing K l →ₐ[K] coordinateHopfAlgebra K l :=
  IsLocalization.Away.liftAlgHom (prodVars K l) (isUnit_evaluateParameters_prodVars K l)

private theorem evaluateParameterRing_algebraMap (p : Parameters K l) :
    evaluateParameterRing K l (algebraMap (Parameters K l) (ParameterRing K l) p) =
      evaluateParameters K l p :=
  IsLocalization.Away.lift_eq _ (isUnit_evaluateParameters_prodVars K l) _

private theorem map_paramMatrix_evaluateParameterRing :
    (paramMatrix (paramUnit K l) (paramNil K l)).map (evaluateParameterRing K l) =
      genericMatrix K l := by
  obtain ⟨hdet, hform, hg⟩ := genericMatrix_prop K l
  conv_rhs => rw [← diagonal_torusEntry_mul_cayley_nilMatrix hg hform hdet]
  have hf : ⇑(evaluateParameterRing K l) = ⇑(evaluateParameterRing K l : _ →+* _) := rfl
  rw [hf, paramMatrix, ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, map_cayley, map_nilMatrix, diagonal_map (map_zero _)]
  congr 3
  · ext k
    rw [map_torusEntry]
    congr 1
    ext m
    simp only [Units.coe_map, paramUnit, IsUnit.unit_spec]
    exact (evaluateParameterRing_algebraMap K l _).trans (by simp [evaluateParameters, diagUnits])
  · ext p
    simp only [Function.comp_apply, RingHom.coe_coe, paramNil]
    exact (evaluateParameterRing_algebraMap K l _).trans (by simp [evaluateParameters])

private theorem evaluateParameterRing_point :
    pointsSubgroupMap (evaluateParameterRing K l : ParameterRing K l →+* _) (parameterPoint K l) =
      genericPoint K l := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [coe_pointsSubgroupMap, Matrix.GeneralLinearGroup.map_apply]
  exact congrFun (congrFun (map_paramMatrix_evaluateParameterRing K l) i) j

private theorem evaluateParameterRing_comp_parameterAlgHom :
    (evaluateParameterRing K l).comp (parameterAlgHom K l) =
      AlgHom.id K (coordinateHopfAlgebra K l) := by
  apply toConv_injective
  apply (pointsMulEquiv K l (A := coordinateHopfAlgebra K l)).injective
  rw [← AlgHom.mapValue_apply, pointsMulEquiv_mapValue]
  simp only [parameterAlgHom, toConv_ofConv, MulEquiv.apply_symm_apply]
  exact evaluateParameterRing_point K l

private theorem parameterAlgHom_injective : Function.Injective (parameterAlgHom K l) :=
  Function.LeftInverse.injective (g := evaluateParameterRing K l) fun x ↦
    DFunLike.congr_fun (evaluateParameterRing_comp_parameterAlgHom K l) x
end Retract

/-! ### Geometric connectedness -/

universe u

variable (l : ℕ)

private theorem prodVars_ne_zero (K : Type u) [Field K] : prodVars K l ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _

/-- **The upper triangular subgroup of `SO_l^J` is geometrically connected** over every field of
characteristic not two. -/
theorem geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra
    (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    geometricallyConnectedCommHopfAlgProperty k (coordinateHopfAlgebra k l) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro K _ _
  have h2K : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap k K) 2]
    exact (map_ne_zero (algebraMap k K)).mpr h2
  let _ : Invertible (2 : K) := invertibleOfNonzero h2K
  let _ : IsDomain (ParameterRing K l) := Localization.Away.isDomain (prodVars_ne_zero l K)
  have hconnected : ConnectedSpace (PrimeSpectrum (coordinateHopfAlgebra K l)) :=
    RingHom.connectedSpace_primeSpectrum_of_injective (parameterAlgHom K l).toRingHom
      (parameterAlgHom_injective K l)
  let e := (Algebra.TensorProduct.comm k (coordinateHopfAlgebra k l) K).toRingEquiv.trans
    (CommHopfAlgCat.ofIso (coordinateHopfAlgebraBaseChangeIso k l K)).toAlgEquiv.toRingEquiv
  exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mpr hconnected

end TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular
