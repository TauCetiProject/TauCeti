/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# The Motzkin polynomial is not a sum of squares

The Motzkin polynomial `M(x, y) = x²y²(x² + y² − 3) + 1 = x⁴y² + x²y⁴ − 3x²y² + 1`
(`TauCeti.motzkin`) is nonnegative on `ℝ²`, by the inequality of the arithmetic and geometric
means for `x⁴y²`, `x²y⁴` and `1`, but it is not a sum of squares of polynomials
(`TauCeti.not_isSumSq_motzkin`). It was the first explicit nonnegative polynomial known not to be a
sum of squares, after Hilbert had shown in 1888 that such polynomials exist. Its nonnegativity
(`TauCeti.eval_motzkin_nonneg`) is deduced here from that of its homogenization.

The proof is by term inspection. If `M = ∑ₖ qₖ²`, Reznick's theorem on Newton polytopes
(`MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`) puts twice every exponent of every `qₖ`
in the triangle with vertices `(0, 0)`, `(4, 2)`, `(2, 4)` spanned by the exponents of `M`. The
only exponents `α` of two variables with `2α` in that triangle are `(0, 0)`, `(1, 1)`, `(2, 1)` and
`(1, 2)`, and among them only `(1, 1) + (1, 1)` adds up to `(2, 2)`. So the coefficient of `x²y²`
in `∑ₖ qₖ²` is the sum of the squares of the coefficients of `xy` in the `qₖ`, while in `M` it is
`−3`. The argument works over every nontrivial formally real coefficient ring, such as `ℚ` or `ℝ`.

The *Motzkin form* `M₃(x, y, z) = x⁴y² + x²y⁴ + z⁶ − 3x²y²z²` (`TauCeti.motzkinForm`) is the
homogenization of `M`: a form of degree `6` in three variables. It is nonnegative over every
commutative ring with a compatible linear order, such as `ℝ`, and it is not a sum of squares over
every nontrivial formally real commutative ring, because its dehomogenization at `z = 1`
(`TauCeti.dehomogenize_motzkinForm`) is `M` and ring homomorphisms map sums of squares to sums of
squares. It is the base case in degree `6` of the negative half of Hilbert's 1888 theorem.

## Main definitions

* `TauCeti.motzkin R`: the Motzkin polynomial in `MvPolynomial (Fin 2) R`.
* `TauCeti.motzkinForm R`: the Motzkin form in `MvPolynomial (Fin 3) R`.

## Main results

* `TauCeti.not_isSumSq_motzkin`: the Motzkin polynomial is not a sum of squares.
* `TauCeti.dehomogenize_motzkinForm`: setting `z = 1` in the Motzkin form gives the Motzkin
  polynomial.
* `TauCeti.eval_motzkinForm_nonneg`: the Motzkin form is nonnegative.
* `TauCeti.eval_motzkin_nonneg`: the Motzkin polynomial is nonnegative.
* `TauCeti.not_isSumSq_motzkinForm`: the Motzkin form is not a sum of squares.

## References

* T. S. Motzkin, *The arithmetic-geometric inequality*, in *Inequalities* (Proc. Sympos.
  Wright-Patterson Air Force Base, 1965), Academic Press, 1967, 205–224.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §4a.
-/

public section

open MvPolynomial Finsupp

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The Motzkin polynomial `x²y²(x² + y² − 3) + 1 = x⁴y² + x²y⁴ − 3x²y² + 1`, in the variables
`x = X 0` and `y = X 1`. -/
noncomputable def motzkin : MvPolynomial (Fin 2) R :=
  X 0 ^ 2 * X 1 ^ 2 * (X 0 ^ 2 + X 1 ^ 2 - 3) + 1

/-- The defining factored form `x²y²(x² + y² − 3) + 1` of the Motzkin polynomial. -/
theorem motzkin_def : motzkin R = X 0 ^ 2 * X 1 ^ 2 * (X 0 ^ 2 + X 1 ^ 2 - 3) + 1 := (rfl)

@[simp]
theorem eval_motzkin (x : Fin 2 → R) :
    eval x (motzkin R) = x 0 ^ 2 * x 1 ^ 2 * (x 0 ^ 2 + x 1 ^ 2 - 3) + 1 := by
  simp [motzkin]

/-- The Motzkin polynomial as a sum of its four monomials. -/
theorem motzkin_eq_monomial_add :
    motzkin R = monomial (single 0 4 + single 1 2) 1 + monomial (single 0 2 + single 1 4) 1 +
      monomial (single 0 2 + single 1 2) (-3) + monomial 0 1 := by
  have h (a b : ℕ) (r : R) :
      monomial (single 0 a + single 1 b : Fin 2 →₀ ℕ) r = C r * X 0 ^ a * X 1 ^ b := by
    simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  simp only [h, monomial_zero', motzkin, map_neg, map_one, map_ofNat]
  ring

/-- The exponents of the Motzkin polynomial are among `(4, 2)`, `(2, 4)`, `(2, 2)` and `(0, 0)`. -/
theorem support_motzkin_subset :
    (motzkin R).support ⊆
      {single 0 4 + single 1 2, single 0 2 + single 1 4, single 0 2 + single 1 2, 0} := by
  classical
  intro α hα
  rw [MvPolynomial.mem_support_iff, motzkin_eq_monomial_add] at hα
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra! h
  simp [coeff_monomial, coeff_one, h.1, h.2.1, h.2.2.1, h.2.2.2] at hα

/-- The coefficient of `x²y²` in the Motzkin polynomial is `−3`. -/
theorem coeff_motzkin_two_two : (motzkin R).coeff (single 0 2 + single 1 2) = -3 := by
  classical
  rw [motzkin_eq_monomial_add]
  simp [coeff_monomial, coeff_one, Finsupp.ext_iff, Fin.forall_fin_two]

variable {R}

/-- If the Motzkin polynomial is `∑ i ∈ s, q i ^ 2`, every exponent `α` of every `q k` lies in the
triangle `α₁ ≤ 2α₀`, `α₀ ≤ 2α₁`, `α₀ + α₁ ≤ 3`: twice that triangle contains the Newton polytope
of the Motzkin polynomial. -/
private theorem mem_triangle_of_motzkin_eq [IsFormallyReal R] {ι : Type*} {s : Finset ι}
    {q : ι → MvPolynomial (Fin 2) R} (h : motzkin R = ∑ i ∈ s, q i ^ 2) {k : ι} (hk : k ∈ s)
    {α : Fin 2 →₀ ℕ} (hα : α ∈ (q k).support) :
    α 1 ≤ 2 * α 0 ∧ α 0 ≤ 2 * α 1 ∧ α 0 + α 1 ≤ 3 := by
  set C : Set (Fin 2 → ℝ) := {v | v 1 ≤ 2 * v 0 ∧ v 0 ≤ 2 * v 1 ∧ v 0 + v 1 ≤ 6}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb _
    simp only [C, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hN : newtonPolytope (motzkin R) ⊆ C := by
    refine (newtonPolytope_subset_iff hC).2 fun β hβ ↦ ?_
    have := support_motzkin_subset R hβ
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> norm_num [C]
  have hα2 := hN (h ▸ two_smul_exponentVector_mem_newtonPolytope s q hk hα)
  simp only [C, Set.mem_ofPred_eq, Pi.smul_apply, exponentVector_apply, smul_eq_mul] at hα2
  obtain ⟨h₁, h₂, h₃⟩ := hα2
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : (α 1 : ℝ) ≤ 2 * α 0)
  · exact_mod_cast (by linarith : (α 0 : ℝ) ≤ 2 * α 1)
  · exact_mod_cast (by linarith : (α 0 : ℝ) + α 1 ≤ 3)

/-- **The Motzkin polynomial is not a sum of squares** (Motzkin 1967; Reznick 2000, §4a), over any
nontrivial formally real coefficient ring, such as `ℝ`. -/
theorem not_isSumSq_motzkin [IsFormallyReal R] [Nontrivial R] : ¬ IsSumSq (motzkin R) := by
  intro h
  obtain ⟨m, q, hq⟩ := isSumSq_iff_exists_eq_sum_sq.1 h
  -- In the triangle of `mem_triangle_of_motzkin_eq`, `(2, 2)` is only `(1, 1) + (1, 1)`.
  have hc := coeff_sum_sq_of_forall_add_eq Finset.univ q (β := single 0 1 + single 1 1)
    (by
      intro i hi a ha b hb he
      obtain ⟨ha₁, ha₂, ha₃⟩ := mem_triangle_of_motzkin_eq hq hi ha
      obtain ⟨hb₁, hb₂, hb₃⟩ := mem_triangle_of_motzkin_eq hq hi hb
      have h₀ := congr($he 0)
      have h₁ := congr($he 1)
      simp only [FunLike.coe_add, Pi.add_apply, single_apply] at h₀ h₁
      norm_num at h₀ h₁
      refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp <;> omega)
  have hβ : single 0 1 + single 1 1 + (single 0 1 + single 1 1) =
      (single 0 2 + single 1 2 : Fin 2 →₀ ℕ) := by
    ext i; fin_cases i <;> simp
  rw [← hq, hβ, coeff_motzkin_two_two] at hc
  -- `-3` is a sum of squares, and so is `3`, so `3 = 0` and `1 = 0`.
  have h3 : (3 : R) = 0 := IsFormallyReal.eq_zero_of_isSumSq_of_isSumSq_neg
    (by exact_mod_cast IsSumSq.natCast (R := R) 3) (hc ▸ IsSumSq.sum_sq _ _)
  refine one_ne_zero (IsFormallyReal.eq_zero_of_nsmul_eq_zero (three_ne_zero (α := ℕ))
    (a := (1 : R)) ?_)
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast h3

variable (R)

/-- The Motzkin form `x⁴y² + x²y⁴ + z⁶ − 3x²y²z²`, the homogenization of the Motzkin polynomial,
in the variables `x = X 0`, `y = X 1` and `z = X 2`. -/
noncomputable def motzkinForm : MvPolynomial (Fin 3) R :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 2 ^ 6 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2

/-- The defining expression `x⁴y² + x²y⁴ + z⁶ − 3x²y²z²` of the Motzkin form. -/
theorem motzkinForm_def :
    motzkinForm R =
      X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 2 ^ 6 - 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := by
  rw [motzkinForm]

@[simp]
theorem eval_motzkinForm (x : Fin 3 → R) :
    eval x (motzkinForm R) =
      x 0 ^ 4 * x 1 ^ 2 + x 0 ^ 2 * x 1 ^ 4 + x 2 ^ 6 - 3 * x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 := by
  simp [motzkinForm_def]

/-- The Motzkin form is a form of degree `6`. -/
theorem isHomogeneous_motzkinForm : (motzkinForm R).IsHomogeneous 6 := by
  have h (a b c : ℕ) : (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) R).IsHomogeneous
      (a + b + c) :=
    ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul (isHomogeneous_X_pow _ _)
  convert (((h 4 2 0).add (h 2 4 0)).add (h 0 0 6)).sub ((h 2 2 2).C_mul 3) using 1
  simp only [motzkinForm_def, pow_zero, one_mul, map_ofNat]
  ring

/-- Setting `z = 1` in the Motzkin form gives the Motzkin polynomial. -/
@[simp]
theorem dehomogenize_motzkinForm : dehomogenize 2 (motzkinForm R) = motzkin R := by
  -- The variables `x` and `y` are `(Fin.last 2).succAbove j` for `j = 0, 1`, and are kept.
  have h (j : Fin 2) :
      Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) R) (Fin.last 2) 1 X j.castSucc = X j := by
    rw [← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]
  have h₀ : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) R) (2 : Fin 3) 1 X 0 = X 0 := by
    simpa using h 0
  have h₁ : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) R) (2 : Fin 3) 1 X 1 = X 1 := by
    simpa using h 1
  simp only [motzkinForm_def, motzkin, map_add, map_sub, map_mul, map_pow, map_ofNat,
    dehomogenize_X, h₀, h₁, Fin.insertNth_apply_same]
  ring

variable {R}

/-- **The Motzkin form is nonnegative**, over any commutative ring with a compatible linear order,
such as `ℝ`. -/
theorem eval_motzkinForm_nonneg [LinearOrder R] [IsOrderedRing R] (x : Fin 3 → R) :
    0 ≤ eval x (motzkinForm R) := by
  -- By the inequality of the arithmetic and geometric means for `x⁴y²`, `x²y⁴` and `z⁶`: with
  -- `t = |x| |y|`, the form is `t² (|x| − |y|)² + (t − z²)² (2t + z²)`.
  have key : eval x (motzkinForm R) = (|x 0| * |x 1|) ^ 2 * (|x 0| - |x 1|) ^ 2 +
      (|x 0| * |x 1| - x 2 ^ 2) ^ 2 * (2 * (|x 0| * |x 1|) + x 2 ^ 2) := by
    rw [eval_motzkinForm, pow_mul (x 0) 2 2, pow_mul (x 1) 2 2, ← sq_abs (x 0), ← sq_abs (x 1)]
    ring
  have ht : 0 ≤ |x 0| * |x 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [key]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg zero_le_two ht) (sq_nonneg _)))

/-- **The Motzkin polynomial is nonnegative**, over any commutative ring with a compatible linear
order, such as `ℝ`. -/
theorem eval_motzkin_nonneg [LinearOrder R] [IsOrderedRing R] (x : Fin 2 → R) :
    0 ≤ eval x (motzkin R) := by
  rw [← dehomogenize_motzkinForm, eval_dehomogenize]
  exact eval_motzkinForm_nonneg _

/-- **The Motzkin form is not a sum of squares**, over any nontrivial formally real coefficient
ring, such as `ℝ`. -/
theorem not_isSumSq_motzkinForm [IsFormallyReal R] [Nontrivial R] :
    ¬ IsSumSq (motzkinForm R) := fun h ↦
  -- Its dehomogenization, the Motzkin polynomial, would be a sum of squares.
  not_isSumSq_motzkin (dehomogenize_motzkinForm R ▸ h.map (dehomogenize 2))

end TauCeti
