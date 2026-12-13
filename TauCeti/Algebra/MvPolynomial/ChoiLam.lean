/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.Support
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# The Choi–Lam forms `S` and `Q` are not sums of squares

The Choi–Lam form `S(x, y, z) = x⁴y² + y⁴z² + z⁴x² − 3x²y²z²` (`TauCeti.choiLamS`) is a form of
degree `6` in three variables, and the Choi–Lam quartic
`Q(x, y, z, w) = x²y² + x²z² + y²z² + w⁴ − 4xyzw` (`TauCeti.choiLamQ`) is a form of degree `4` in
four variables. Over every commutative ring with a compatible linear order, such as `ℝ`, both are
nonnegative (`TauCeti.eval_choiLamS_nonneg`, `TauCeti.eval_choiLamQ_nonneg`), by the inequality of
the arithmetic and geometric means: for `x⁴y²`, `y⁴z²` and `z⁴x²`, whose product is `(x²y²z²)³`,
and for the four nonnegative terms of `Q`, whose product is `(xyzw)⁴`. Over every nontrivial
formally real commutative ring, such as `ℚ` or `ℝ`, neither is a sum of squares of polynomials
(`TauCeti.not_isSumSq_choiLamS`, `TauCeti.not_isSumSq_choiLamQ`). With the Motzkin polynomial and
Robinson's form, `S` is one of the classical explicit nonnegative polynomials that are not sums of
squares; `Q` is the base case in degree `4` of the negative half of Hilbert's 1888 theorem.

Nonnegativity of `S` needs no cube roots: with `a = x²`, `b = y²`, `c = z²`,
`S = c (a − b)² + a (a − c)(b − c)`, and the cyclic rotations of this identity, so `S ≥ 0` as soon
as one of `a`, `b`, `c` is the smallest.

The other halves are proved by term inspection. The exponents of `S` span the triangle with
vertices `(4, 2, 0)`, `(0, 4, 2)` and `(2, 0, 4)`, cut out in the plane of degree `6` by
`4v₀ + v₁ − 2v₂ ≥ 0`, `4v₁ + v₂ − 2v₀ ≥ 0` and `4v₂ + v₀ − 2v₁ ≥ 0`. If `S = ∑ₖ qₖ²`, Reznick's
theorem on Newton polytopes (`MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`) puts twice
every exponent of every `qₖ` in this triangle, so the exponents of the `qₖ` are among `(2, 1, 0)`,
`(0, 2, 1)`, `(1, 0, 2)` and `(1, 1, 1)`. Among them only `(1, 1, 1) + (1, 1, 1)` adds up to
`(2, 2, 2)`, so the coefficient of `x²y²z²` in `∑ₖ qₖ²` is the sum of the squares of the
coefficients of `xyz` in the `qₖ`, while in `S` it is `−3`.

The exponents of `Q` span the simplex with vertices `(2, 2, 0, 0)`, `(2, 0, 2, 0)`, `(0, 2, 2, 0)`
and `(0, 0, 0, 4)`, cut out in the hyperplane of degree `4` by `v₃ ≥ 0` and the triangle
inequalities `v₀ ≤ v₁ + v₂`, `v₁ ≤ v₀ + v₂` and `v₂ ≤ v₀ + v₁`. If `Q = ∑ₖ qₖ²`, Reznick's theorem
puts twice every exponent of every `qₖ` in this simplex, so in particular in the region cut out by
the triangle inequalities and the degree alone; hence the `qₖ` are combinations of `xy`, `xz`,
`yz` and `w²`. No two of these multiply to `xyzw`, so `xyzw` has coefficient `0` in `∑ₖ qₖ²`,
while in `Q` it is `−4`.

## Main definitions

* `TauCeti.choiLamS R`: the Choi–Lam form `S` in `MvPolynomial (Fin 3) R`.
* `TauCeti.choiLamQ R`: the Choi–Lam quartic in `MvPolynomial (Fin 4) R`.

## Main results

* `TauCeti.isHomogeneous_choiLamS`: `S` is a form of degree `6`.
* `TauCeti.eval_choiLamS_nonneg`: `S` is nonnegative.
* `TauCeti.not_isSumSq_choiLamS`: `S` is not a sum of squares.
* `TauCeti.isHomogeneous_choiLamQ`: the Choi–Lam quartic is a form of degree `4`.
* `TauCeti.eval_choiLamQ_nonneg`: the Choi–Lam quartic is nonnegative.
* `TauCeti.not_isSumSq_choiLamQ`: the Choi–Lam quartic is not a sum of squares.

## References

* M. D. Choi and T. Y. Lam, *Extremal positive semidefinite forms*, Math. Ann. 231 (1977), 1–18.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §4c.
-/

public section

open MvPolynomial Finsupp

namespace TauCeti

/-! ### The Choi–Lam form `S` -/

section ChoiLamS

variable (R : Type*) [CommRing R]

/-- The Choi–Lam form `S = x⁴y² + y⁴z² + z⁴x² − 3x²y²z²`, in the variables `x = X 0`, `y = X 1` and
`z = X 2`. -/
noncomputable def choiLamS : MvPolynomial (Fin 3) R :=
  X 0 ^ 4 * X 1 ^ 2 + X 1 ^ 4 * X 2 ^ 2 + X 2 ^ 4 * X 0 ^ 2 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2

/-- The defining expression `x⁴y² + y⁴z² + z⁴x² − 3x²y²z²` of the Choi–Lam form `S`. -/
theorem choiLamS_def :
    choiLamS R =
      X 0 ^ 4 * X 1 ^ 2 + X 1 ^ 4 * X 2 ^ 2 + X 2 ^ 4 * X 0 ^ 2 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 :=
  (rfl)

/-- The value of the Choi–Lam form `S` at a point `x`. -/
@[simp]
theorem eval_choiLamS (x : Fin 3 → R) :
    eval x (choiLamS R) = x 0 ^ 4 * x 1 ^ 2 + x 1 ^ 4 * x 2 ^ 2 + x 2 ^ 4 * x 0 ^ 2 -
      3 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 := by
  simp [choiLamS_def]

/-- The Choi–Lam form `S` is a form of degree `6`. -/
theorem isHomogeneous_choiLamS : (choiLamS R).IsHomogeneous 6 := by
  have h (a b c : ℕ) : (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) R)
      |>.IsHomogeneous (a + b + c) :=
    ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul (isHomogeneous_X_pow _ _)
  convert (((h 4 2 0).add (h 0 4 2)).add (h 2 0 4)).sub ((h 2 2 2).C_mul 3) using 1
  simp only [choiLamS_def, pow_zero, mul_one, one_mul, map_ofNat]
  ring

/-- The Choi–Lam form `S` as a sum of its four monomials. -/
theorem choiLamS_eq_monomial_add :
    choiLamS R = monomial (single 0 4 + single 1 2) 1 + monomial (single 1 4 + single 2 2) 1 +
      monomial (single 0 2 + single 2 4) 1 +
      monomial (single 0 2 + single 1 2 + single 2 2) (-3) := by
  simp only [monomial_add_single, ← C_mul_X_pow_eq_monomial, choiLamS_def, map_neg, map_one,
    map_ofNat]
  ring

/-- The exponents of the Choi–Lam form `S` are among `(4, 2, 0)`, `(0, 4, 2)`, `(2, 0, 4)` and
`(2, 2, 2)`. -/
theorem support_choiLamS_subset :
    (choiLamS R).support ⊆
      {single 0 4 + single 1 2, single 1 4 + single 2 2, single 0 2 + single 2 4,
        single 0 2 + single 1 2 + single 2 2} := by
  classical
  intro α hα
  rw [MvPolynomial.mem_support_iff, choiLamS_eq_monomial_add] at hα
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra! h
  simp [coeff_monomial, h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm] at hα

/-- The coefficient of `x²y²z²` in the Choi–Lam form `S` is `−3`. -/
theorem coeff_choiLamS_two_two_two :
    (choiLamS R).coeff (single 0 2 + single 1 2 + single 2 2) = -3 := by
  classical
  rw [choiLamS_eq_monomial_add]
  simp [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ]

variable {R}

/-- **The Choi–Lam form `S` is nonnegative** (Choi and Lam 1977), over any commutative ring with a
compatible linear order, such as `ℝ`. -/
theorem eval_choiLamS_nonneg [LinearOrder R] [IsOrderedRing R] (x : Fin 3 → R) :
    0 ≤ eval x (choiLamS R) := by
  -- With `a = x²`, `b = y²` and `c = z²`, `S = a²b + b²c + c²a − 3abc`. When `c` is the smallest
  -- of `a`, `b`, `c`, this is `c (a − b)² + a (a − c)(b − c) ≥ 0`; the other cases are its cyclic
  -- rotations.
  have key (a b c : R) (ha : 0 ≤ a) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
      0 ≤ a ^ 2 * b + b ^ 2 * c + c ^ 2 * a - 3 * a * b * c := by
    linear_combination add_nonneg (mul_nonneg hc (sq_nonneg (a - b)))
      (mul_nonneg ha (mul_nonneg (sub_nonneg.2 hca) (sub_nonneg.2 hcb)))
  have ha := sq_nonneg (x 0)
  have hb := sq_nonneg (x 1)
  have hc := sq_nonneg (x 2)
  rw [eval_choiLamS]
  rcases le_total (x 0 ^ 2) (x 1 ^ 2) with hab | hab
  · rcases le_total (x 2 ^ 2) (x 0 ^ 2) with hca | hac
    · linear_combination key (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) ha hc hca (hca.trans hab)
    · linear_combination key (x 1 ^ 2) (x 2 ^ 2) (x 0 ^ 2) hb ha hab hac
  · rcases le_total (x 2 ^ 2) (x 1 ^ 2) with hcb | hbc
    · linear_combination key (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) ha hc (hcb.trans hab) hcb
    · linear_combination key (x 2 ^ 2) (x 0 ^ 2) (x 1 ^ 2) hc hb hbc hab

/-- If the Choi–Lam form `S` is `∑ i ∈ s, q i ^ 2`, every exponent `α` of every `q k` has degree
`3` and satisfies `2α₂ ≤ 4α₀ + α₁`, `2α₀ ≤ 4α₁ + α₂` and `2α₁ ≤ 4α₂ + α₀`: twice these
inequalities cut out a triangle containing the Newton polytope of `S`. -/
private theorem mem_triangle_of_choiLamS_eq [IsFormallyReal R] {ι : Type*} {s : Finset ι}
    {q : ι → MvPolynomial (Fin 3) R} (h : choiLamS R = ∑ i ∈ s, q i ^ 2) {k : ι} (hk : k ∈ s)
    {α : Fin 3 →₀ ℕ} (hα : α ∈ (q k).support) :
    2 * α 2 ≤ 4 * α 0 + α 1 ∧ 2 * α 0 ≤ 4 * α 1 + α 2 ∧ 2 * α 1 ≤ 4 * α 2 + α 0 ∧
      α 0 + α 1 + α 2 = 3 := by
  set C : Set (Fin 3 → ℝ) := {v | 2 * v 2 ≤ 4 * v 0 + v 1 ∧ 2 * v 0 ≤ 4 * v 1 + v 2 ∧
    2 * v 1 ≤ 4 * v 2 + v 0 ∧ v 0 + v 1 + v 2 = 6}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    simp only [C, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · linear_combination a * hx.2.2.2 + b * hy.2.2.2 + 6 * hab
  have hN : newtonPolytope (choiLamS R) ⊆ C := by
    refine (newtonPolytope_subset_iff hC).2 fun β hβ ↦ ?_
    have := support_choiLamS_subset R hβ
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> norm_num [C]
  have hα2 := hN (h ▸ two_smul_exponentVector_mem_newtonPolytope s q hk hα)
  simp only [C, Set.mem_ofPred_eq, Pi.smul_apply, exponentVector_apply, smul_eq_mul] at hα2
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hα2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : 2 * (α 2 : ℝ) ≤ 4 * α 0 + α 1)
  · exact_mod_cast (by linarith : 2 * (α 0 : ℝ) ≤ 4 * α 1 + α 2)
  · exact_mod_cast (by linarith : 2 * (α 1 : ℝ) ≤ 4 * α 2 + α 0)
  · exact_mod_cast (by linarith : (α 0 : ℝ) + α 1 + α 2 = 3)

/-- **The Choi–Lam form `S` is not a sum of squares** (Choi and Lam 1977; Reznick 2000, §4c), over
any nontrivial formally real coefficient ring, such as `ℝ`. -/
theorem not_isSumSq_choiLamS [IsFormallyReal R] [Nontrivial R] : ¬ IsSumSq (choiLamS R) := by
  intro h
  obtain ⟨m, q, hq⟩ := isSumSq_iff_exists_eq_sum_sq.1 h
  -- In the triangle of `mem_triangle_of_choiLamS_eq`, `(2, 2, 2)` is only `(1, 1, 1) + (1, 1, 1)`.
  have hc := coeff_sum_sq_of_forall_add_eq Finset.univ q
    (β := single 0 1 + single 1 1 + single 2 1)
    (by
      intro i hi a ha b hb he
      obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := mem_triangle_of_choiLamS_eq hq hi ha
      obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := mem_triangle_of_choiLamS_eq hq hi hb
      have h₀ := congr($he 0)
      have h₁ := congr($he 1)
      have h₂ := congr($he 2)
      simp only [FunLike.coe_add, Pi.add_apply, single_apply] at h₀ h₁ h₂
      norm_num at h₀ h₁ h₂
      refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp <;> omega)
  have hβ : single 0 1 + single 1 1 + single 2 1 + (single 0 1 + single 1 1 + single 2 1) =
      (single 0 2 + single 1 2 + single 2 2 : Fin 3 →₀ ℕ) := by
    ext i; fin_cases i <;> simp
  rw [← hq, hβ, coeff_choiLamS_two_two_two] at hc
  -- `1 + (2 + ∑ i, (q i).coeff (1, 1, 1) ^ 2) = 0` is a vanishing sum of sums of squares.
  exact one_ne_zero <| IsFormallyReal.eq_zero_of_add_right IsSumSq.one
    ((IsSumSq.natCast 2).add (IsSumSq.sum_sq _ _)) (by push_cast; linear_combination -hc)

end ChoiLamS

/-! ### The Choi–Lam quartic `Q` -/

section ChoiLamQ

variable (R : Type*) [CommRing R]

/-- The Choi–Lam quartic `x²y² + x²z² + y²z² + w⁴ − 4xyzw`, in the variables `x = X 0`, `y = X 1`,
`z = X 2` and `w = X 3`. -/
noncomputable def choiLamQ : MvPolynomial (Fin 4) R :=
  X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 + X 3 ^ 4 - 4 * X 0 * X 1 * X 2 * X 3

/-- The defining expression `x²y² + x²z² + y²z² + w⁴ − 4xyzw` of the Choi–Lam quartic. -/
theorem choiLamQ_def :
    choiLamQ R = X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 + X 3 ^ 4 -
      4 * X 0 * X 1 * X 2 * X 3 := by
  rw [choiLamQ]

@[simp]
theorem eval_choiLamQ (x : Fin 4 → R) :
    eval x (choiLamQ R) = x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 + x 3 ^ 4 -
      4 * x 0 * x 1 * x 2 * x 3 := by
  simp [choiLamQ_def]

/-- The Choi–Lam quartic is a form of degree `4`. -/
theorem isHomogeneous_choiLamQ : (choiLamQ R).IsHomogeneous 4 := by
  have h (a b c d : ℕ) : (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d : MvPolynomial (Fin 4) R)
      |>.IsHomogeneous (a + b + c + d) :=
    (((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
      (isHomogeneous_X_pow _ _)).mul (isHomogeneous_X_pow _ _)
  convert ((((h 2 2 0 0).add (h 2 0 2 0)).add (h 0 2 2 0)).add (h 0 0 0 4)).sub
    ((h 1 1 1 1).C_mul 4) using 1
  simp only [choiLamQ_def, pow_zero, pow_one, mul_one, one_mul, map_ofNat]
  ring

/-- The Choi–Lam quartic as a sum of its five monomials. -/
theorem choiLamQ_eq_monomial_add :
    choiLamQ R = monomial (single 0 2 + single 1 2) 1 + monomial (single 0 2 + single 2 2) 1 +
      monomial (single 1 2 + single 2 2) 1 + monomial (single 3 4) 1 +
      monomial (single 0 1 + single 1 1 + single 2 1 + single 3 1) (-4) := by
  simp only [monomial_add_single, ← C_mul_X_pow_eq_monomial, choiLamQ_def, map_neg, map_one,
    map_ofNat, pow_one]
  ring

/-- The exponents of the Choi–Lam quartic are among `(2, 2, 0, 0)`, `(2, 0, 2, 0)`, `(0, 2, 2, 0)`,
`(0, 0, 0, 4)` and `(1, 1, 1, 1)`. -/
theorem support_choiLamQ_subset :
    (choiLamQ R).support ⊆
      {single 0 2 + single 1 2, single 0 2 + single 2 2, single 1 2 + single 2 2, single 3 4,
        single 0 1 + single 1 1 + single 2 1 + single 3 1} := by
  classical
  rw [choiLamQ_eq_monomial_add]
  refine (Eq.subset ?_).trans ((support_sum_monomial_subset Finset.univ
    ![single 0 2 + single 1 2, single 0 2 + single 2 2, single 1 2 + single 2 2, single 3 4,
      single 0 1 + single 1 1 + single 2 1 + single 3 1] ![(1 : R), 1, 1, 1, -4]).trans
    (Eq.subset ?_))
  · simp [Fin.sum_univ_five]
  · simp [Fin.univ_succ]

/-- The coefficient of `xyzw` in the Choi–Lam quartic is `−4`. -/
theorem coeff_choiLamQ_one_one_one_one :
    (choiLamQ R).coeff (single 0 1 + single 1 1 + single 2 1 + single 3 1) = -4 := by
  classical
  rw [choiLamQ_eq_monomial_add]
  simp [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ]

variable {R}

/-- **The Choi–Lam quartic is nonnegative**, over any commutative ring with a compatible linear
order, such as `ℝ`. -/
theorem eval_choiLamQ_nonneg [LinearOrder R] [IsOrderedRing R] (x : Fin 4 → R) :
    0 ≤ eval x (choiLamQ R) := by
  -- By the inequality of the arithmetic and geometric means for `x²y²`, `x²z²`, `y²z²` and `w⁴`:
  -- with `a = |x|`, `b = |y|`, `c = |z|` and `d = |w|`, the quartic is
  -- `c² (a − b)² + (ab − d²)² + 2ab (c − d)² + 4 (abcd − xyzw)`.
  have h : x 0 * x 1 * x 2 * x 3 ≤ |x 0| * |x 1| * |x 2| * |x 3| := by
    simpa only [abs_mul] using le_abs_self (x 0 * x 1 * x 2 * x 3)
  have key : eval x (choiLamQ R) = |x 2| ^ 2 * (|x 0| - |x 1|) ^ 2 +
      (|x 0| * |x 1| - |x 3| ^ 2) ^ 2 + 2 * (|x 0| * |x 1|) * (|x 2| - |x 3|) ^ 2 +
      4 * (|x 0| * |x 1| * |x 2| * |x 3| - x 0 * x 1 * x 2 * x 3) := by
    rw [eval_choiLamQ, pow_mul (x 3) 2 2, ← sq_abs (x 0), ← sq_abs (x 1),
      ← sq_abs (x 2), ← sq_abs (x 3)]
    ring
  have ht : 0 ≤ |x 0| * |x 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [key]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two ht) (sq_nonneg _)))
    (mul_nonneg zero_le_four (sub_nonneg.2 h))

variable [IsFormallyReal R]

/-- If the Choi–Lam quartic is `∑ i ∈ s, q i ^ 2`, no two exponents of the same `q k` add up to
the exponent of `xyzw`. -/
private theorem add_ne_of_choiLamQ_eq_sum_sq {ι : Type*} {s : Finset ι}
    {q : ι → MvPolynomial (Fin 4) R} (h : choiLamQ R = ∑ i ∈ s, q i ^ 2) {k : ι} (hk : k ∈ s)
    {a b : Fin 4 →₀ ℕ} (ha : a ∈ (q k).support) (hb : b ∈ (q k).support) :
    a + b ≠ single 0 1 + single 1 1 + single 2 1 + single 3 1 := by
  -- The exponents of the quartic, and hence its Newton polytope, lie in the region `C` cut out by
  -- the triangle inequalities and the degree.
  set C : Set (Fin 4 → ℝ) := {v | v 0 - v 1 - v 2 ≤ 0} ∩ {v | v 1 - v 0 - v 2 ≤ 0} ∩
    {v | v 2 - v 0 - v 1 ≤ 0} ∩ {v | v 0 + v 1 + v 2 + v 3 = 4}
  have hC : Convex ℝ C := by
    let ℓ (i : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    exact (((convex_halfSpace_le (ℓ 0 - ℓ 1 - ℓ 2).isLinear 0).inter
      (convex_halfSpace_le (ℓ 1 - ℓ 0 - ℓ 2).isLinear 0)).inter
      (convex_halfSpace_le (ℓ 2 - ℓ 0 - ℓ 1).isLinear 0)).inter
      (convex_hyperplane (ℓ 0 + ℓ 1 + ℓ 2 + ℓ 3).isLinear 4)
  have hN : newtonPolytope (choiLamQ R) ⊆ C := by
    refine (newtonPolytope_subset_iff hC).2 fun β hβ ↦ ?_
    have := support_choiLamQ_subset R hβ
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [C]
  -- Twice every exponent of `q k` lies in `C`, so the exponents of `q k` satisfy the triangle
  -- inequalities and have degree `2`.
  have hmem {α : Fin 4 →₀ ℕ} (hα : α ∈ (q k).support) :
      α 0 ≤ α 1 + α 2 ∧ α 1 ≤ α 0 + α 2 ∧ α 2 ≤ α 0 + α 1 ∧ α 0 + α 1 + α 2 + α 3 = 2 := by
    have hα2 := hN (h ▸ two_smul_exponentVector_mem_newtonPolytope s q hk hα)
    simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.smul_apply, exponentVector_apply,
      smul_eq_mul] at hα2
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hα2
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast (by linarith : (α 0 : ℝ) ≤ α 1 + α 2)
    · exact_mod_cast (by linarith : (α 1 : ℝ) ≤ α 0 + α 2)
    · exact_mod_cast (by linarith : (α 2 : ℝ) ≤ α 0 + α 1)
    · exact_mod_cast (by linarith : (α 0 : ℝ) + α 1 + α 2 + α 3 = 2)
  -- Such exponents are those of `xy`, `xz`, `yz` and `w²`, and no two of them add up to the
  -- exponent of `xyzw`.
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := hmem ha
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := hmem hb
  intro he
  have h₀ := congr($he 0)
  have h₁ := congr($he 1)
  have h₂ := congr($he 2)
  have h₃ := congr($he 3)
  simp only [FunLike.coe_add, Pi.add_apply, single_apply] at h₀ h₁ h₂ h₃
  norm_num at h₀ h₁ h₂ h₃
  omega

/-- **The Choi–Lam quartic is not a sum of squares** (Choi and Lam 1977; Reznick 2000, §4c), over
any nontrivial formally real coefficient ring, such as `ℝ`. -/
theorem not_isSumSq_choiLamQ [Nontrivial R] : ¬ IsSumSq (choiLamQ R) := by
  intro h
  obtain ⟨m, q, hq⟩ := isSumSq_iff_exists_eq_sum_sq.1 h
  -- The exponent of `xyzw` is the sum of no two exponents of the same summand.
  have hc := coeff_sum_sq_eq_zero_of_forall_add_ne Finset.univ q
    fun _ hi _ ha _ hb ↦ add_ne_of_choiLamQ_eq_sum_sq hq hi ha hb
  rw [← hq, coeff_choiLamQ_one_one_one_one, neg_eq_zero] at hc
  -- `4 = 0` in a formally real ring forces `1 = 0`.
  refine one_ne_zero (IsFormallyReal.eq_zero_of_nsmul_eq_zero (four_ne_zero (α := ℕ))
    (a := (1 : R)) ?_)
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast hc

end ChoiLamQ

end TauCeti
