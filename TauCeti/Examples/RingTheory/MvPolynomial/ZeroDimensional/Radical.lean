/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Radical.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Minpoly
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.Polynomial.Radical

/-!
# Examples of the radical of a zero-dimensional ideal

Over a perfect field `k`, `Ideal.radical_eq_sup_span` computes the radical of an ideal `I` of
`k[x]` with finite-dimensional quotient as `I ⊔ (r₁(x₁), …, rₙ(xₙ))`, where `rᵢ` is the radical
(`UniqueFactorizationMonoid.radical`) of the minimal polynomial of the class of `xᵢ`: the product
of its distinct monic irreducible factors. This file works out that right side for three ideals
over an arbitrary field, and checks it against the radical computed directly.

* `(x ^ n) ⊆ k[x]`, `n ≠ 0`: the minimal polynomial of `x` is `T ^ n`, its radical is `T`, and the
  formula gives the radical `(x)`. In characteristic `p` the minimal polynomial `m = T ^ p` has
  derivative `0`, so its squarefree part `m / gcd(m, m′)` as computed in characteristic `0` is
  `1`, and using it in place of the radical would give the unit ideal. For `p = 2` and `k = 𝔽₂`
  this is the ideal `(x²) ⊆ 𝔽₂[x]`.
* `(x², y) ⊆ k[x, y]`: the minimal polynomials are `T²` and `T`, and the formula gives the radical
  `(x, y)`.
* `((x - a)², (x - a)(y - b), (y - b)²) ⊆ k[x, y]`: the minimal polynomials are `(T - a)²` and
  `(T - b)²`, the ideal is not radical, and the formula gives its radical `(x - a, y - b)`.

In characteristic `0`, the radical of a polynomial `p` is the squarefree part `p / gcd(p, p′)`.
For Sturmfels's eliminant `p = x⁸ + (6/25) x⁶ + (17/625) x⁴ + (8/15625) x²` both are
`x⁷ + (6/25) x⁵ + (17/625) x³ + (8/15625) x`: the polynomial `p / x` is separable, as a Bézout
identity with its derivative shows.

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Theorem 2.2 and the example following it.
-/

public section

open UniqueFactorizationMonoid

namespace TauCeti.RadicalFormulaExamples

variable {k : Type*} [Field k]

section Ideals

open MvPolynomial

/-! ### The ideal `(x ^ n)` in one variable -/

section OneVariable

/-- In `k[x] ⧸ (x ^ n)` with `n ≠ 0`, the minimal polynomial of the class of `x` is `T ^ n`. -/
theorem minpoly_mk_X_span_X_pow {n : ℕ} (hn : n ≠ 0) :
    minpoly k (Ideal.Quotient.mk (Ideal.span {(X () ^ n : MvPolynomial Unit k)}) (X ())) =
      Polynomial.X ^ n := by
  have h := minpoly.eq_X_sub_C_pow (K := k) (n := n) (a := 0)
    (x := Ideal.Quotient.mk (Ideal.span {(X () ^ n : MvPolynomial Unit k)}) (X ())) ?_ ?_
  · simpa using h
  · simp [← map_pow]
  · suffices ¬ (X () ^ n : MvPolynomial Unit k) ∣ X () ^ (n - 1) by
      simpa [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using this
    intro hdvd
    have := Polynomial.natDegree_le_of_dvd
      (map_dvd (aeval fun _ : Unit ↦ (Polynomial.X : Polynomial k)) hdvd) (by simp)
    simp only [map_pow, aeval_X, Polynomial.natDegree_pow, Polynomial.natDegree_X] at this
    omega

/-- **The radical formula for `(x ^ n)`.** For `n ≠ 0`, the ideal `(x ^ n)` together with
`r(x)`, where `r = T` is the radical of the minimal polynomial `T ^ n` of `x`, generates `(x)`. -/
theorem span_X_pow_sup_span_aeval_radical_minpoly [DecidableEq k] {n : ℕ} (hn : n ≠ 0) :
    Ideal.span {(X () ^ n : MvPolynomial Unit k)} ⊔
        Ideal.span (Set.range fun i ↦ Polynomial.aeval (X i : MvPolynomial Unit k)
          (radical (minpoly k
            (Ideal.Quotient.mk (Ideal.span {(X () ^ n : MvPolynomial Unit k)}) (X i))))) =
      Ideal.span {X ()} := by
  rw [Set.range_unique, PUnit.default_eq_unit, minpoly_mk_X_span_X_pow hn,
    Polynomial.radical_X_pow hn, Polynomial.aeval_X, sup_eq_right,
    Ideal.span_singleton_le_span_singleton]
  exact dvd_pow_self _ hn

/-- The radical of `(x ^ n)`, `n ≠ 0`, is `(x)`. -/
theorem radical_span_X_pow {n : ℕ} (hn : n ≠ 0) :
    (Ideal.span {(X () ^ n : MvPolynomial Unit k)}).radical = Ideal.span {X ()} := by
  have hker : RingHom.ker (eval (0 : Unit → k)) = Ideal.span {X ()} := by
    rw [ker_eval, Set.range_unique]
    simp
  rw [← hker]
  refine radical_eq_ker_eval 0 ?_ fun _ ↦ ⟨n, by simp⟩
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
  simp [hn]

/-- In characteristic `p`, the derivative of `T ^ p` vanishes, so the squarefree part
`T ^ p / gcd(T ^ p, (T ^ p)′)`, with the monic gcd, is `1`, while for `p ≠ 0` the radical of
`T ^ p` is `T`. -/
theorem X_pow_div_normalize_gcd_derivative (p : ℕ) [CharP k p] [DecidableEq k] :
    (Polynomial.X ^ p : Polynomial k) / normalize (EuclideanDomain.gcd (Polynomial.X ^ p)
      (Polynomial.derivative (Polynomial.X ^ p))) = 1 := by
  rw [Polynomial.derivative_X_pow, CharP.cast_eq_zero, map_zero, zero_mul,
    EuclideanDomain.gcd_zero_right, (Polynomial.monic_X_pow p).normalize_eq_self]
  exact EuclideanDomain.div_self (pow_ne_zero p Polynomial.X_ne_zero)

/-- **The squarefree part `m / gcd(m, m′)` does not give the radical in characteristic `p`.**
Let `p ≠ 0` be the characteristic of `k`. The ideal `(x ^ p)` together with `q(x)`, where
`q = m / gcd(m, m′)` (with the monic gcd) for the minimal polynomial `m = T ^ p` of `x`, is the unit
ideal, while the radical of `(x ^ p)` is `(x)` (`radical_span_X_pow`). -/
theorem span_X_pow_sup_span_aeval_div_normalize_gcd_derivative_minpoly (p : ℕ) [CharP k p]
    [DecidableEq k] (hp : p ≠ 0) :
    Ideal.span {(X () ^ p : MvPolynomial Unit k)} ⊔
        Ideal.span (Set.range fun i ↦ Polynomial.aeval (X i : MvPolynomial Unit k)
          (minpoly k (Ideal.Quotient.mk (Ideal.span {(X () ^ p : MvPolynomial Unit k)}) (X i)) /
            normalize (EuclideanDomain.gcd
              (minpoly k (Ideal.Quotient.mk (Ideal.span {(X () ^ p : MvPolynomial Unit k)}) (X i)))
              (Polynomial.derivative (minpoly k
                (Ideal.Quotient.mk (Ideal.span {(X () ^ p : MvPolynomial Unit k)}) (X i))))))) =
      ⊤ := by
  rw [Set.range_unique, PUnit.default_eq_unit, minpoly_mk_X_span_X_pow hp,
    X_pow_div_normalize_gcd_derivative p, map_one, Ideal.span_singleton_one, sup_top_eq]

end OneVariable

/-! ### The ideal `(x², y)` -/

section XSqY

/-- In `k[x, y] ⧸ (x², y)` the class of `x` is nonzero: evaluating at `x = ε`, `y = 0` in the dual
numbers kills `x²` and `y` but not `x`. -/
private theorem mk_X_zero_span_X_zero_sq_X_one_ne_zero :
    Ideal.Quotient.mk (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)) (X 0) ≠ 0 := by
  let φ : MvPolynomial (Fin 2) k →+* DualNumber k :=
    aeval (R := k) ![(DualNumber.eps : DualNumber k), 0]
  have hle : (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)) ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    simp [φ, RingHom.mem_ker, pow_two, DualNumber.eps_mul_eps]
  intro h
  have := congrArg TrivSqZeroExt.snd
    (RingHom.mem_ker.mp (hle (Ideal.Quotient.eq_zero_iff_mem.mp h)))
  simp [φ] at this

/-- In `k[x, y] ⧸ (x², y)` the minimal polynomial of the class of `x` is `T²`. -/
theorem minpoly_mk_X_zero_span_X_zero_sq_X_one :
    minpoly k (Ideal.Quotient.mk (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k))
      (X 0)) = Polynomial.X ^ 2 := by
  have h := minpoly.eq_X_sub_C_pow (K := k) (n := 2) (a := 0)
    (x := Ideal.Quotient.mk (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)) (X 0))
    ?_ ?_
  · simpa using h
  · simpa [← map_pow, Ideal.Quotient.eq_zero_iff_mem] using
      (Ideal.subset_span (Set.mem_insert _ _) :
        X 0 ^ 2 ∈ (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)))
  · simpa using mk_X_zero_span_X_zero_sq_X_one_ne_zero

/-- In `k[x, y] ⧸ (x², y)` the minimal polynomial of the class of `y` is `T`. -/
theorem minpoly_mk_X_one_span_X_zero_sq_X_one :
    minpoly k (Ideal.Quotient.mk (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k))
      (X 1)) = Polynomial.X := by
  have h := minpoly.eq_X_sub_C_pow (K := k) (n := 1) (a := 0)
    (x := Ideal.Quotient.mk (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)) (X 1))
    ?_ ?_
  · simpa using h
  · simpa [← map_pow, Ideal.Quotient.eq_zero_iff_mem] using
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl) :
        X 1 ∈ (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)))
  · have := nontrivial_of_ne _ _ (mk_X_zero_span_X_zero_sq_X_one_ne_zero (k := k))
    simp

/-- **The radical formula for `(x², y)`.** The ideal `(x², y)` together with `r(x)` and `s(y)`,
where `r = T` and `s = T` are the radicals of the minimal polynomials `T²` of `x` and `T` of `y`,
generates `(x, y)`. -/
theorem span_X_zero_sq_X_one_sup_span_aeval_radical_minpoly [DecidableEq k] :
    Ideal.span {X 0 ^ 2, X 1} ⊔
        Ideal.span (Set.range fun i ↦ Polynomial.aeval (X i : MvPolynomial (Fin 2) k)
          (radical (minpoly k (Ideal.Quotient.mk
            (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)) (X i))))) =
      Ideal.span {X 0, X 1} := by
  have hrange : (Set.range fun i ↦ Polynomial.aeval (X i : MvPolynomial (Fin 2) k)
      (radical (minpoly k (Ideal.Quotient.mk
        (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)) (X i))))) = {X 0, X 1} := by
    rw [← Matrix.range_cons_cons_empty (X 0) (X 1) ![]]
    congr 1
    ext i
    fin_cases i
    · simp [minpoly_mk_X_zero_span_X_zero_sq_X_one]
    · simp [minpoly_mk_X_one_span_X_zero_sq_X_one]
  rw [hrange, sup_eq_right, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)) 2 two_pos,
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩

/-- The radical of `(x², y)` is `(x, y)`. -/
theorem radical_span_X_zero_sq_X_one :
    (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)).radical =
      Ideal.span {X 0, X 1} := by
  have hker : RingHom.ker (eval (0 : Fin 2 → k)) = Ideal.span {X 0, X 1} := by
    rw [ker_eval, ← Matrix.range_cons_cons_empty (X 0) (X 1) ![]]
    congr 2
    ext i
    fin_cases i <;> simp
  rw [← hker]
  refine radical_eq_ker_eval 0 ?_ fun i ↦ ?_
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    simp [RingHom.mem_ker]
  · fin_cases i
    · exact ⟨2, by simpa using Ideal.subset_span (Set.mem_insert _ _)⟩
    · exact ⟨1, by simpa using Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩

end XSqY

/-! ### The ideal `((x - a)², (x - a)(y - b), (y - b)²)` -/

section SquareOfPoint

variable (c : Fin 2 → k)

/-- In `k[x, y] ⧸ ((x - a)², (x - a)(y - b), (y - b)²)`, with `(a, b) = c`, the class of
`x_i - c_i` is nonzero: evaluating at `c` plus `ε` in the coordinate `i`, in the dual numbers,
kills the three generators but not `x_i - c_i`. -/
private theorem mk_X_sub_C_span_sq_ne_zero (i : Fin 2) :
    Ideal.Quotient.mk (Ideal.span {(X 0 - C (c 0)) ^ 2, (X 0 - C (c 0)) * (X 1 - C (c 1)),
      (X 1 - C (c 1)) ^ 2} : Ideal (MvPolynomial (Fin 2) k)) (X i - C (c i)) ≠ 0 := by
  let φ : MvPolynomial (Fin 2) k →+* DualNumber k :=
    aeval (R := k) fun j ↦ algebraMap k (DualNumber k) (c j) + if j = i then DualNumber.eps else 0
  have hle : (Ideal.span {(X 0 - C (c 0)) ^ 2, (X 0 - C (c 0)) * (X 1 - C (c 1)),
      (X 1 - C (c 1)) ^ 2} : Ideal (MvPolynomial (Fin 2) k)) ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    fin_cases i <;> simp [φ, RingHom.mem_ker, pow_two, DualNumber.eps_mul_eps]
  intro h
  have := congrArg TrivSqZeroExt.snd
    (RingHom.mem_ker.mp (hle (Ideal.Quotient.eq_zero_iff_mem.mp h)))
  simp [φ] at this

/-- In `k[x, y] ⧸ ((x - a)², (x - a)(y - b), (y - b)²)`, with `(a, b) = c`, the minimal polynomial
of the class of `x_i` is `(T - c_i)²`. -/
theorem minpoly_mk_X_span_sq (i : Fin 2) :
    minpoly k (Ideal.Quotient.mk (Ideal.span {(X 0 - C (c 0)) ^ 2,
      (X 0 - C (c 0)) * (X 1 - C (c 1)), (X 1 - C (c 1)) ^ 2} : Ideal (MvPolynomial (Fin 2) k))
      (X i)) = (Polynomial.X - Polynomial.C (c i)) ^ 2 := by
  refine minpoly.eq_X_sub_C_pow ?_ ?_
  · rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, ← map_sub, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.subset_span ?_
    fin_cases i <;> simp
  · simpa [← Ideal.Quotient.mk_algebraMap] using mk_X_sub_C_span_sq_ne_zero c i

/-- `((x - a)², (x - a)(y - b), (y - b)²)` is not radical: it contains `(x - a)²` but not
`x - a`. -/
theorem not_isRadical_span_sq :
    ¬ (Ideal.span {(X 0 - C (c 0)) ^ 2, (X 0 - C (c 0)) * (X 1 - C (c 1)), (X 1 - C (c 1)) ^ 2} :
      Ideal (MvPolynomial (Fin 2) k)).IsRadical := fun h ↦
  mk_X_sub_C_span_sq_ne_zero c 0 <| Ideal.Quotient.eq_zero_iff_mem.mpr <|
    h ⟨2, Ideal.subset_span (Set.mem_insert _ _)⟩

/-- **The radical formula for `((x - a)², (x - a)(y - b), (y - b)²)`.** With `(a, b) = c`, the
ideal together with `x - a` and `y - b`, the radicals of the minimal polynomials `(T - a)²` and
`(T - b)²` evaluated at `x` and `y`, generates `(x - a, y - b)`. -/
theorem span_sq_sup_span_aeval_radical_minpoly [DecidableEq k] :
    Ideal.span {(X 0 - C (c 0)) ^ 2, (X 0 - C (c 0)) * (X 1 - C (c 1)), (X 1 - C (c 1)) ^ 2} ⊔
        Ideal.span (Set.range fun i ↦ Polynomial.aeval (X i : MvPolynomial (Fin 2) k)
          (radical (minpoly k (Ideal.Quotient.mk (Ideal.span {(X 0 - C (c 0)) ^ 2,
            (X 0 - C (c 0)) * (X 1 - C (c 1)), (X 1 - C (c 1)) ^ 2} :
              Ideal (MvPolynomial (Fin 2) k)) (X i))))) =
      Ideal.span (Set.range fun i ↦ X i - C (c i)) := by
  have hfun : (fun i ↦ Polynomial.aeval (X i : MvPolynomial (Fin 2) k)
      (radical (minpoly k (Ideal.Quotient.mk (Ideal.span {(X 0 - C (c 0)) ^ 2,
        (X 0 - C (c 0)) * (X 1 - C (c 1)), (X 1 - C (c 1)) ^ 2} :
          Ideal (MvPolynomial (Fin 2) k)) (X i))))) = fun i ↦ X i - C (c i) := by
    ext1 i
    rw [minpoly_mk_X_span_sq, Polynomial.radical_X_sub_C_pow _ two_ne_zero]
    simp
  rw [hfun, sup_eq_right, Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  have h0 : X 0 - C (c 0) ∈ Ideal.span (Set.range fun i ↦ X i - C (c i)) :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : X 1 - C (c 1) ∈ Ideal.span (Set.range fun i ↦ X i - C (c i)) :=
    Ideal.subset_span ⟨1, rfl⟩
  exact ⟨Ideal.pow_mem_of_mem _ h0 2 two_pos, Ideal.mul_mem_left _ _ h1,
    Ideal.pow_mem_of_mem _ h1 2 two_pos⟩

/-- The radical of `((x - a)², (x - a)(y - b), (y - b)²)` is `(x - a, y - b)`, with
`(a, b) = c`. -/
theorem radical_span_sq :
    (Ideal.span {(X 0 - C (c 0)) ^ 2, (X 0 - C (c 0)) * (X 1 - C (c 1)), (X 1 - C (c 1)) ^ 2} :
      Ideal (MvPolynomial (Fin 2) k)).radical = Ideal.span (Set.range fun i ↦ X i - C (c i)) := by
  rw [← ker_eval]
  refine radical_eq_ker_eval c ?_ fun i ↦ ⟨2, Ideal.subset_span ?_⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    simp [RingHom.mem_ker]
  · fin_cases i <;> simp

end SquareOfPoint

end Ideals

/-! ### Sturmfels's eliminant -/

section Eliminant

open Polynomial

/-- Sturmfels's eliminant `x⁸ + (6/25) x⁶ + (17/625) x⁴ + (8/15625) x²` is `x` times
`x⁷ + (6/25) x⁵ + (17/625) x³ + (8/15625) x`. -/
private theorem eliminant_eq_X_mul :
    (X ^ 8 + C (6 / 25) * X ^ 6 + C (17 / 625) * X ^ 4 + C (8 / 15625) * X ^ 2 : k[X]) =
      X * (X ^ 7 + C (6 / 25) * X ^ 5 + C (17 / 625) * X ^ 3 + C (8 / 15625) * X) := by
  ring

/-- The derivative of Sturmfels's eliminant, with its common factor `X` visible. -/
private theorem derivative_eliminant :
    derivative (X ^ 8 + C (6 / 25) * X ^ 6 + C (17 / 625) * X ^ 4 +
      C (8 / 15625) * X ^ 2 : k[X]) =
      X * (8 * X ^ 6 + C (6 / 25) * 6 * X ^ 4 + C (17 / 625) * 4 * X ^ 2 +
        C (8 / 15625) * 2) := by
  simp only [derivative_X_pow_succ, Nat.cast_ofNat, map_add, map_one, map_ofNat, derivative_mul,
    derivative_C, zero_mul, zero_add, Nat.cast_one, pow_one]
  ring

/-- The derivative of Sturmfels's eliminant divided by `X`. -/
private theorem derivative_eliminant_div_X :
    derivative (X ^ 7 + C (6 / 25) * X ^ 5 + C (17 / 625) * X ^ 3 +
      C (8 / 15625) * X : k[X]) =
      7 * X ^ 6 + C (6 / 25) * 5 * X ^ 4 + C (17 / 625) * 3 * X ^ 2 + C (8 / 15625) := by
  simp only [derivative_X_pow_succ, Nat.cast_ofNat, map_add, map_one, map_ofNat, derivative_mul,
    derivative_C, zero_mul, zero_add, derivative_X, mul_one]
  ring

variable [CharZero k]

/-- `x⁷ + (6/25) x⁵ + (17/625) x³ + (8/15625) x` is separable in characteristic `0`, by an explicit
Bézout identity with its derivative. -/
private theorem separable_eliminant_div_X :
    (X ^ 7 + C (6 / 25) * X ^ 5 + C (17 / 625) * X ^ 3 + C (8 / 15625) * X : k[X]).Separable :=
  ⟨C (-61640625 / 128) * X + C (-986328125 / 128) * X ^ 3 + C (-3076171875 / 64) * X ^ 5,
    C (15625 / 8) + C (21796875 / 128) * X ^ 2 + C (201171875 / 128) * X ^ 4 +
      C (439453125 / 64) * X ^ 6,
    Polynomial.funext fun x ↦ by
      rw [derivative_eliminant_div_X]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat]
      ring⟩

/-- **Sturmfels's eliminant: its radical.** The radical of
`x⁸ + (6/25) x⁶ + (17/625) x⁴ + (8/15625) x²` is `x⁷ + (6/25) x⁵ + (17/625) x³ + (8/15625) x`. -/
theorem radical_eliminant [DecidableEq k] :
    radical (X ^ 8 + C (6 / 25) * X ^ 6 + C (17 / 625) * X ^ 4 + C (8 / 15625) * X ^ 2 : k[X]) =
      X ^ 7 + C (6 / 25) * X ^ 5 + C (17 / 625) * X ^ 3 + C (8 / 15625) * X := by
  have hdvd : (X : k[X]) ∣ X ^ 7 + C (6 / 25) * X ^ 5 + C (17 / 625) * X ^ 3 + C (8 / 15625) * X :=
    ⟨X ^ 6 + C (6 / 25) * X ^ 4 + C (17 / 625) * X ^ 2 + C (8 / 15625), by ring⟩
  rw [eliminant_eq_X_mul, radical_mul_of_dvd hdvd, Polynomial.radical_eq_self_iff]
  exact ⟨by monicity!, separable_eliminant_div_X.squarefree⟩

/-- **Sturmfels's eliminant: its squarefree part.** For
`p = x⁸ + (6/25) x⁶ + (17/625) x⁴ + (8/15625) x²`, the monic gcd of `p` and `p′` is `x`, so
`p / gcd(p, p′) = x⁷ + (6/25) x⁵ + (17/625) x³ + (8/15625) x`, the radical of `p`
(`radical_eliminant`). -/
theorem eliminant_div_normalize_gcd_derivative [DecidableEq k] :
    (X ^ 8 + C (6 / 25) * X ^ 6 + C (17 / 625) * X ^ 4 + C (8 / 15625) * X ^ 2 : k[X]) /
        normalize (EuclideanDomain.gcd
          (X ^ 8 + C (6 / 25) * X ^ 6 + C (17 / 625) * X ^ 4 + C (8 / 15625) * X ^ 2)
          (derivative (X ^ 8 + C (6 / 25) * X ^ 6 + C (17 / 625) * X ^ 4 +
            C (8 / 15625) * X ^ 2))) =
      X ^ 7 + C (6 / 25) * X ^ 5 + C (17 / 625) * X ^ 3 + C (8 / 15625) * X := by
  set p : k[X] := X ^ 8 + C (6 / 25) * X ^ 6 + C (17 / 625) * X ^ 4 + C (8 / 15625) * X ^ 2
    with hp
  have hderiv : derivative p =
      X * (8 * X ^ 6 + C (6 / 25) * 6 * X ^ 4 + C (17 / 625) * 4 * X ^ 2 +
        C (8 / 15625) * 2) := by
    rw [hp, derivative_eliminant]
  -- `x` divides `p` and `p′`, and an explicit Bézout identity writes `x` as a combination of them.
  have hgcd : normalize (EuclideanDomain.gcd p (derivative p)) = X := by
    refine (normalize_eq_normalize ?_ ?_).trans monic_X.normalize_eq_self
    · have hX : X = (C (-7109375 / 16) * X + C (-208984375 / 32) * X ^ 3 +
          C (-634765625 / 16) * X ^ 5) * p + (C (15625 / 16) + C (7578125 / 64) * X ^ 2 +
          C (142578125 / 128) * X ^ 4 + C (634765625 / 128) * X ^ 6) * derivative p :=
        Polynomial.funext fun x ↦ by
          rw [hderiv, hp]
          simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_ofNat]
          ring
      exact hX ▸ dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
    · exact EuclideanDomain.dvd_gcd ⟨_, by rw [hp, eliminant_eq_X_mul]⟩ ⟨_, hderiv⟩
  rw [hgcd, hp, eliminant_eq_X_mul]
  exact mul_div_cancel_left₀ _ X_ne_zero

end Eliminant

end TauCeti.RadicalFormulaExamples
