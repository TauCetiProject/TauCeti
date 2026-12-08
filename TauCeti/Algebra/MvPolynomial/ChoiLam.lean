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
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.Support
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.SumsOfSquares

/-!
# The Choi–Lam quartic is not a sum of squares

The Choi–Lam quartic `Q(x, y, z, w) = x²y² + x²z² + y²z² + w⁴ − 4xyzw` (`TauCeti.choiLamQ`) is a
form of degree `4` in four variables. Over every commutative ring with a compatible linear order,
such as `ℝ`, it is nonnegative, by the inequality of the arithmetic and geometric means for its
four nonnegative terms, whose product is `(xyzw)⁴` (`TauCeti.eval_choiLamQ_nonneg`). Over every
nontrivial formally real commutative ring, such as `ℚ` or `ℝ`, it is not a sum of squares of
polynomials (`TauCeti.not_isSumSq_choiLamQ`). It is the base case in degree `4` of the negative
half of Hilbert's 1888 theorem.

The proof is by term inspection. The exponents of `Q` span the simplex with vertices `(2, 2, 0, 0)`,
`(2, 0, 2, 0)`, `(0, 2, 2, 0)` and `(0, 0, 0, 4)`, cut out in the hyperplane of degree `4` by
`v₃ ≥ 0` and the triangle inequalities `v₀ ≤ v₁ + v₂`, `v₁ ≤ v₀ + v₂` and `v₂ ≤ v₀ + v₁`. If
`Q = ∑ₖ qₖ²`, Reznick's theorem on Newton polytopes
(`MvPolynomial.two_smul_exponentVector_mem_newtonPolytope`) puts twice every exponent of every `qₖ`
in this simplex, so in particular in the region cut out by the triangle inequalities and the degree
alone; hence the `qₖ` are combinations of `xy`, `xz`, `yz` and `w²`. No two of these multiply to
`xyzw`, so `xyzw` has coefficient `0` in `∑ₖ qₖ²`, while in `Q` it is `−4`.

## Main definitions

* `TauCeti.choiLamQ R`: the Choi–Lam quartic in `MvPolynomial (Fin 4) R`.

## Main results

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
  simp only [coe_add, Pi.add_apply, single_apply] at h₀ h₁ h₂ h₃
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

end TauCeti
