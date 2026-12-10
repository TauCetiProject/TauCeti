/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.Projectivization.Collinear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.CrossProduct

/-!
# Pascal's theorem and the Braikenridge-Maclaurin theorem

Let `K` be a field and `p 0, ..., p 5` a hexagon of the projective plane `ℙ K (Fin 3 → K)` with
`p i ≠ p (i + 1)` for every `i`, whose three pairs of opposite sides lie on distinct lines. The
six vertices lie on a conic, the zero set of a nonzero quadratic form on `K³`, exactly when the
three meets of opposite sides are collinear. The forward direction is Pascal's theorem, the
converse is the Braikenridge-Maclaurin theorem. The statement holds over every field, also in
characteristic two, and for every nonzero quadratic form, so a pair of lines counts as a conic.

The proof rests on a polynomial identity over every commutative ring: the determinant of the
three meets `(u₀ × u₁) × (u₃ × u₄)`, `(u₁ × u₂) × (u₄ × u₅)`, `(u₂ × u₃) × (u₅ × u₀)` equals the
determinant of the `6 × 6` matrix with row `i` equal to `x², y², z², xy, xz, yz` at `uᵢ`.

## Main definitions

* `Projectivization.conicMatrix`: the `6 × 6` matrix of the six quadratic monomials at six
  vectors of `R³`.

## Main statements

* `Projectivization.det_cross_cross_eq_det_conicMatrix`: the determinant identity.
* `Projectivization.exists_quadraticForm_ne_zero_iff_det_conicMatrix_eq_zero`: six vectors lie on
  the zero set of a nonzero quadratic form exactly when their conic matrix is singular.
* `Projectivization.isCollinear_mk_iff_det_eq_zero`: three points of the plane are collinear
  exactly when the determinant of their representatives vanishes.
* `Projectivization.cross_cross_eq_mk`: the meet of two distinct lines through pairs of
  distinct points is the point of `(a × b) × (c × d)`.
* `Projectivization.exists_quadraticForm_iff_isCollinear`: Pascal's theorem and its converse.

## References

* Schultz, Theorem VII.24 (Pascal) and Theorem VII.26 (the converse), pp. 169-171, for a
  nonsingular conic over a field with `2 ≠ 0`.
-/

public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace Projectivization

section CommRing

variable {R : Type*} [CommRing R]

/-- The conic matrix of six vectors `u 0, ..., u 5` of `R³`: row `i` lists the six quadratic
monomials `x², y², z², xy, xz, yz` at `u i`. A vector `c` is in its kernel exactly when the
quadratic form with these coefficients vanishes at the six vectors. -/
def conicMatrix (u : Fin 6 → Fin 3 → R) : Matrix (Fin 6) (Fin 6) R :=
  of fun i => ![u i 0 ^ 2, u i 1 ^ 2, u i 2 ^ 2, u i 0 * u i 1, u i 0 * u i 2, u i 1 * u i 2]

@[simp]
theorem conicMatrix_apply (u : Fin 6 → Fin 3 → R) (i k : Fin 6) :
    conicMatrix u i k =
      ![u i 0 ^ 2, u i 1 ^ 2, u i 2 ^ 2, u i 0 * u i 1, u i 0 * u i 2, u i 1 * u i 2] k := by
  rw [conicMatrix, of_apply]

/-- The determinant of the rows `α • p - β • q`, `γ • q - δ • r`, `ε • r - ζ • s` of `R³`. -/
private theorem det_of_smul_sub_smul (p q r s : Fin 3 → R) (α β γ δ ε ζ : R) :
    det (of ![α • p - β • q, γ • q - δ • r, ε • r - ζ • s]) =
      α * γ * ε * det (of ![p, q, r]) - α * γ * ζ * det (of ![p, q, s])
        + α * δ * ζ * det (of ![p, r, s]) - β * δ * ζ * det (of ![q, r, s]) := by
  simp only [det_fin_three, of_apply, cons_val', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    cons_val_fin_one, cons_val_zero, cons_val_one, cons_val]
  ring

/-- The determinant of the three meets `(u₀ × u₁) × (u₃ × u₄)`, `(u₁ × u₂) × (u₄ × u₅)` and
`(u₂ × u₃) × (u₅ × u₀)` of opposite sides of a hexagon equals the determinant of the conic matrix
of its six vertices. -/
theorem det_cross_cross_eq_det_conicMatrix (u : Fin 6 → Fin 3 → R) :
    det (of ![(u 0 ⨯₃ u 1) ⨯₃ (u 3 ⨯₃ u 4), (u 1 ⨯₃ u 2) ⨯₃ (u 4 ⨯₃ u 5),
      (u 2 ⨯₃ u 3) ⨯₃ (u 5 ⨯₃ u 0)]) = det (conicMatrix u) := by
  have h₁ (a b c : Fin 3 → R) : (a ⨯₃ b) ⬝ᵥ c = det (of ![a, b, c]) := by
    rw [dotProduct_comm, triple_product_permutation]
    exact triple_product_eq_det a b c
  have h₂ (a b c : Fin 3 → R) : a ⬝ᵥ (b ⨯₃ c) = det (of ![a, b, c]) :=
    triple_product_eq_det a b c
  simp only [cross_cross_eq_smul_sub_smul', h₁, h₂, det_of_smul_sub_smul]
  simp only [conicMatrix, det_fin_three]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val_zero, cons_val_one,
    cons_val, det_succ_row_zero, submatrix_apply, Fin.succ_zero_eq_one, Fin.succAbove,
    submatrix_submatrix, Function.comp_apply, Fin.succ_one_eq_two, Fin.reduceSucc, det_unique,
    Fin.default_eq_zero, Fin.castSucc_zero, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    pow_zero, one_mul, lt_self_iff_false, ↓reduceIte, Fin.castSucc_one, Finset.univ_unique,
    Fin.val_succ, Fin.val_eq_zero, zero_add, pow_one, Fin.castSucc_succ, neg_mul, Fin.succ_pos,
    Finset.sum_neg_distrib, Finset.sum_singleton, not_lt_zero, Fin.reduceCastSucc,
    Fin.reduceLT, Fin.lt_one_iff, Fin.reduceEq, cons_val_succ]
  ring

/-- A quadratic form on `R³` in terms of its values and polar values on the standard basis. -/
theorem _root_.QuadraticMap.apply_fin_three (Q : QuadraticForm R (Fin 3 → R)) (v : Fin 3 → R) :
    Q v = v 0 ^ 2 * Q (Pi.single 0 1) + v 1 ^ 2 * Q (Pi.single 1 1)
      + v 2 ^ 2 * Q (Pi.single 2 1)
      + v 0 * v 1 * QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 1 1)
      + v 0 * v 2 * QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 2 1)
      + v 1 * v 2 * QuadraticMap.polar Q (Pi.single 1 1) (Pi.single 2 1) := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [QuadraticMap.map_add Q, QuadraticMap.map_smul, smul_eq_mul,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_add_left]
  ring

variable [IsDomain R]

/-- Six vectors of `R³` lie on the zero set of a nonzero quadratic form exactly when their conic
matrix is singular. -/
theorem exists_quadraticForm_ne_zero_iff_det_conicMatrix_eq_zero (u : Fin 6 → Fin 3 → R) :
    (∃ Q : QuadraticForm R (Fin 3 → R), Q ≠ 0 ∧ ∀ i, Q (u i) = 0) ↔
      det (conicMatrix u) = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨Q, hQ, hu⟩
    refine ⟨![Q (Pi.single 0 1), Q (Pi.single 1 1), Q (Pi.single 2 1),
      QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 1 1),
      QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 2 1),
      QuadraticMap.polar Q (Pi.single 1 1) (Pi.single 2 1)], fun hc => hQ ?_, ?_⟩
    · have h0 : Q (Pi.single 0 1) = 0 := by simpa using congrFun hc 0
      have h1 : Q (Pi.single 1 1) = 0 := by simpa using congrFun hc 1
      have h2 : Q (Pi.single 2 1) = 0 := by simpa using congrFun hc 2
      have h3 : QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 1 1) = 0 := by
        simpa using congrFun hc 3
      have h4 : QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 2 1) = 0 := by
        simpa using congrFun hc 4
      have h5 : QuadraticMap.polar Q (Pi.single 1 1) (Pi.single 2 1) = 0 := by
        simpa using congrFun hc 5
      ext v
      rw [QuadraticMap.apply_fin_three, h0, h1, h2, h3, h4, h5]
      simp
    · funext i
      have h := hu i
      rw [QuadraticMap.apply_fin_three] at h
      simp only [mulVec, dotProduct, conicMatrix_apply, Fin.isValue, Fin.sum_univ_succ,
        cons_val_zero, cons_val_succ, Finset.univ_unique, Fin.default_eq_zero, cons_val_fin_one,
        Finset.sum_const, Finset.card_singleton, one_smul, Pi.zero_apply]
      linear_combination h
  · rintro ⟨c, hc, hMc⟩
    let Q : QuadraticForm R (Fin 3 → R) :=
      c 0 • QuadraticMap.proj 0 0 + c 1 • QuadraticMap.proj 1 1 + c 2 • QuadraticMap.proj 2 2 +
        c 3 • QuadraticMap.proj 0 1 + c 4 • QuadraticMap.proj 0 2 + c 5 • QuadraticMap.proj 1 2
    have hQ (v : Fin 3 → R) : Q v = c 0 * (v 0 * v 0) + c 1 * (v 1 * v 1) + c 2 * (v 2 * v 2) +
        c 3 * (v 0 * v 1) + c 4 * (v 0 * v 2) + c 5 * (v 1 * v 2) := by
      simp [Q]
    refine ⟨Q, fun h0 => hc ?_, fun i => ?_⟩
    · have e (v : Fin 3 → R) : c 0 * (v 0 * v 0) + c 1 * (v 1 * v 1) + c 2 * (v 2 * v 2) +
          c 3 * (v 0 * v 1) + c 4 * (v 0 * v 2) + c 5 * (v 1 * v 2) = 0 := by
        rw [← hQ, h0]
        simp
      have e0 := e ![1, 0, 0]
      have e1 := e ![0, 1, 0]
      have e2 := e ![0, 0, 1]
      have e3 := e ![1, 1, 0]
      have e4 := e ![1, 0, 1]
      have e5 := e ![0, 1, 1]
      simp only [Fin.isValue, cons_val_zero, mul_one, cons_val_one, mul_zero, add_zero, cons_val,
        zero_add] at e0 e1 e2 e3 e4 e5
      have h3 : c 3 = 0 := by linear_combination e3 - e0 - e1
      have h4 : c 4 = 0 := by linear_combination e4 - e0 - e2
      have h5 : c 5 = 0 := by linear_combination e5 - e1 - e2
      ext k
      fin_cases k <;> simp [e0, e1, e2, h3, h4, h5]
    · rw [hQ]
      have h := congrFun hMc i
      simp only [mulVec, dotProduct, conicMatrix_apply, Fin.isValue, Fin.sum_univ_succ,
        cons_val_zero, cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
        Finset.univ_unique, Fin.default_eq_zero, cons_val_fin_one, Finset.sum_singleton,
        Pi.zero_apply] at h
      linear_combination h

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Three points `[u]`, `[v]`, `[w]` of the projective plane are collinear exactly when the
determinant with rows `u`, `v`, `w` vanishes. -/
theorem isCollinear_mk_iff_det_eq_zero {u v w : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) :
    IsCollinear {mk K u hu, mk K v hv, mk K w hw} ↔ det (of ![u, v, w]) = 0 := by
  rw [← not_iff_not, ← linearIndependent_iff_not_isCollinear_mk hu hv hw, ← ne_eq,
    ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
  rfl

/-- If `a ≠ b`, `c ≠ d` and the four points `a, b, c, d` are not collinear, then the lines
`a × b` and `c × d` are distinct: the vector `(a × b) × (c × d)` of representatives is nonzero. -/
theorem rep_cross_cross_ne_zero {a b c d : ℙ K (Fin 3 → K)} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ¬ IsCollinear {a, b, c, d}) : (a.rep ⨯₃ b.rep) ⨯₃ (c.rep ⨯₃ d.rep) ≠ 0 := by
  intro h0
  rw [cross_cross_eq_smul_sub_smul', sub_eq_add_neg, ← neg_smul] at h0
  have hind {x y : ℙ K (Fin 3 → K)} (hxy : x ≠ y) : LinearIndependent K ![x.rep, y.rep] := by
    rw [← independent_mk_iff_LinearIndependent x.rep_ne_zero y.rep_ne_zero, mk_rep, mk_rep]
    exact (independent_pair_iff_ne _ _).2 hxy
  obtain ⟨hd, hc⟩ := LinearIndependent.pair_iff.1 (hind hcd) _ _ h0
  have hspan (x : ℙ K (Fin 3 → K)) (hx : x.rep ⬝ᵥ a.rep ⨯₃ b.rep = 0) :
      x.submodule ≤ a.submodule ⊔ b.submodule :=
    (rep_mem_span_pair_iff_submodule_le a b x).1
      ((TauCeti.triple_product_eq_zero_iff_mem_span_pair (hind hab)).1 hx)
  refine h (isCollinear_of_forall_submodule_le a b ?_)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact ⟨le_sup_left, le_sup_right, hspan c (neg_eq_zero.1 hc),
    hspan d (by rwa [dotProduct_comm])⟩

variable [DecidableEq K]

/-- If `a ≠ b`, `c ≠ d` and the four points `a, b, c, d` are not collinear, then the meet of the
lines `cross a b` and `cross c d` is the point of `(a × b) × (c × d)` on the representatives. -/
theorem cross_cross_eq_mk {a b c d : ℙ K (Fin 3 → K)} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ¬ IsCollinear {a, b, c, d}) :
    cross (cross a b) (cross c d) =
      mk K ((a.rep ⨯₃ b.rep) ⨯₃ (c.rep ⨯₃ d.rep)) (rep_cross_cross_ne_zero hab hcd h) := by
  conv_lhs => rw [← mk_rep a, ← mk_rep b, ← mk_rep c, ← mk_rep d]
  rw [cross_mk_of_ne _ _ (by rwa [mk_rep, mk_rep]), cross_mk_of_ne _ _ (by rwa [mk_rep, mk_rep]),
    cross_mk_of_cross_ne_zero _ _ (rep_cross_cross_ne_zero hab hcd h)]

/-- **Pascal's theorem** and its converse, the **Braikenridge-Maclaurin theorem**: for a
hexagon `p 0, ..., p 5` of `ℙ K (Fin 3 → K)` whose consecutive vertices are distinct and whose
three pairs of opposite sides lie on distinct lines, the six vertices lie on the zero set of a
nonzero quadratic form exactly when the three meets of opposite sides are collinear. -/
theorem exists_quadraticForm_iff_isCollinear (p : Fin 6 → ℙ K (Fin 3 → K))
    (hp : ∀ i, p i ≠ p (i + 1))
    (h₀ : ¬ IsCollinear {p 0, p 1, p 3, p 4}) (h₁ : ¬ IsCollinear {p 1, p 2, p 4, p 5})
    (h₂ : ¬ IsCollinear {p 2, p 3, p 5, p 0}) :
    (∃ Q : QuadraticForm K (Fin 3 → K), Q ≠ 0 ∧ ∀ i, Q (p i).rep = 0) ↔
      IsCollinear {cross (cross (p 0) (p 1)) (cross (p 3) (p 4)),
        cross (cross (p 1) (p 2)) (cross (p 4) (p 5)),
        cross (cross (p 2) (p 3)) (cross (p 5) (p 0))} := by
  have h01 : p 0 ≠ p 1 := hp 0
  have h12 : p 1 ≠ p 2 := hp 1
  have h23 : p 2 ≠ p 3 := hp 2
  have h34 : p 3 ≠ p 4 := hp 3
  have h45 : p 4 ≠ p 5 := hp 4
  have h50 : p 5 ≠ p 0 := hp 5
  rw [cross_cross_eq_mk h01 h34 h₀, cross_cross_eq_mk h12 h45 h₁,
    cross_cross_eq_mk h23 h50 h₂, isCollinear_mk_iff_det_eq_zero,
    det_cross_cross_eq_det_conicMatrix (fun i => (p i).rep)]
  exact exists_quadraticForm_ne_zero_iff_det_conicMatrix_eq_zero _

end Field

end Projectivization
