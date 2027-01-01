/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Taylor

import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Data.Nat.ModEq

/-!
# Coefficient maps, variable swaps, and evaluation of bivariate polynomials

Evaluating a bivariate polynomial at a point `(x, y)` is `eval₂` of the evaluation at `x`
of its coefficients, read at `y`. The bivariate-to-multivariate equivalence also commutes
with coefficient maps, evaluation, and total-degree bounds. The coefficients of `f(X + Y)` are
binomial multiples of those of `f`, and the coefficient of `Y ^ n` in `f(X * Y)` is `f_n X ^ n`.

This file also provides coefficient and natural-degree formulas for `Bivariate.swap`, and a
rectangular coefficient-table constructor `Polynomial.Bivariate.ofFn`, which agrees with nested
`Polynomial.ofFn` when `R` has decidable equality.

## Main results

* `Polynomial.Bivariate.ofFn`: construct a bivariate polynomial `R[X][Y]` from a rectangular
  coefficient table `Fin m × Fin n → R`, with coefficients `Polynomial.Bivariate.coeff_coeff_ofFn`,
  injectivity `Polynomial.Bivariate.ofFn_injective`, range characterization
  `Polynomial.Bivariate.mem_range_ofFn_iff`, and natural-degree bounds
  `Polynomial.Bivariate.natDegree_ofFn_le` and `Polynomial.Bivariate.natDegree_coeff_ofFn_le`.
* `Polynomial.evalEval_X_pow_sub_C_eq_zero`: `Y ^ n - C f` vanishes at `(a, b)` if `b ^ n = f(a)`.
* `Polynomial.aevalAeval_eq_eval₂`: `φ(x, y) = eval₂ (aeval x) y φ`.
* `Polynomial.aevalAeval_algHom_apply_eq_zero_iff`: vanishing at a pair of points is unchanged
  under injective algebra homomorphisms.
* `Polynomial.evalEval_eq_zero_iff_exists_eq_of_map_eq_prod`: if `Q(x, Y)` splits into linear
  factors after an injective ring homomorphism `f`, its roots are the `y` with `f y` among the roots
  of the factors.
* `Polynomial.eq_zero_of_eval₂_compRingHom_eq_zero`: if `deg A` and `deg B` are coprime, a bivariate
  polynomial of degree less than `deg B` in `Y` that vanishes at `(B, A)` is zero.
* `Polynomial.Bivariate.eval_equivMvPolynomial`: evaluating `equivMvPolynomial R F` at `v`
  evaluates `F` at `(v 0, v 1)` via `Polynomial.evalEval`.
* `Polynomial.Bivariate.totalDegree_equivMvPolynomial_le`: total-degree bound for
  `equivMvPolynomial R F` from outer and coefficient natural-degree bounds.
* `Polynomial.coeff_aeval_C_X_add_Y`, `Polynomial.coeff_coeff_aeval_C_X_add_Y`: the coefficient
  of `Y ^ n` in `f(X + Y)` is the Hasse derivative `hasseDeriv n f`, and that of `X ^ a * Y ^ b` is
  `(a + b).choose b * f_{a+b}`.
* `Polynomial.coeff_aeval_C_X_mul_Y`: the coefficient of `Y ^ n` in `f(X * Y)` is `f_n X ^ n`.
* `Polynomial.coeff_coeff_C_X_pow_mul_Y_pow_mul_C_C`,
  `Polynomial.coeff_coeff_C_X_pow_mul_C_X_add_Y_pow_mul_C_C`: the coefficients of
  `X ^ i * Y ^ j * r` and of `X ^ i * (X + Y) ^ j * r`.
* `Polynomial.eval_iterate_derivative_map_monomial_monomial`: the `j`-th outer derivative of
  `a * z' ^ s * z ^ r` evaluated at `(z, z')`.
* `Polynomial.coeff_coeff_swap`: coefficients of `Bivariate.swap P` swap indices.
* `Polynomial.natDegree_swap_le_iff`: natural degree of `Bivariate.swap P` bounds the coefficient
  natural degrees.
* `Polynomial.natDegree_swap_eq_of_eq_C_mul_multiset_prod`: swapped (inner-variable) natural
  degree of a bivariate product `C c * s.prod`.
* `Polynomial.natDegree_coeff_prod_le_of_le`: a bound for the natural degrees of the coefficients
  of a product of bivariate polynomials.
* `Polynomial.degree_coeff_prod_add_le_of_le`: total-degree bounds, in the form
  `deg (P.coeff j) + j ≤ a` for all `j`, add up in products of bivariate polynomials.
-/

public section

open scoped Polynomial.Bivariate

namespace Polynomial

/-- Construct a bivariate polynomial `R[X][Y]` from a rectangular coefficient table
`Fin m × Fin n → R`, placing `c (r, s)` at `X ^ s * Y ^ r`. With decidable equality on `R` this is
nested `Polynomial.ofFn` (`Polynomial.Bivariate.ofFn_apply`). -/
noncomputable def Bivariate.ofFn {R : Type*} [Semiring R] (m n : ℕ) :
    (Fin m × Fin n → R) →ₗ[R] R[X][Y] where
  toFun c := ∑ r : Fin m, ∑ s : Fin n, monomial r.val (monomial s.val (c (r, s)))
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_monomial]

/-- Double monomial sum expansion of `Polynomial.Bivariate.ofFn`. -/
theorem Bivariate.ofFn_eq_sum_monomial {R : Type*} [Semiring R] (m n : ℕ)
    (c : Fin m × Fin n → R) :
    Bivariate.ofFn m n c =
      ∑ r : Fin m, ∑ s : Fin n, monomial r.val (monomial s.val (c (r, s))) := by
  rfl

/-- With decidable equality on `R`, `Polynomial.Bivariate.ofFn` is nested `Polynomial.ofFn`. -/
theorem Bivariate.ofFn_apply {R : Type*} [Semiring R] [DecidableEq R] (m n : ℕ)
    (c : Fin m × Fin n → R) :
    Bivariate.ofFn m n c = Polynomial.ofFn m fun r ↦ Polynomial.ofFn n fun s ↦ c (r, s) := by
  rw [Bivariate.ofFn_eq_sum_monomial, Polynomial.ofFn_eq_sum_monomial]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.ofFn_eq_sum_monomial, map_sum]

/-- Coefficients of `Polynomial.Bivariate.ofFn`: the coefficient of `X ^ j * Y ^ i` is the table
entry at `(i, j)` inside the rectangle `m × n` and `0` outside it. -/
theorem Bivariate.coeff_coeff_ofFn {R : Type*} [Semiring R] (m n : ℕ) (c : Fin m × Fin n → R)
    (i j : ℕ) :
    ((Bivariate.ofFn m n c).coeff i).coeff j =
      if h : i < m ∧ j < n then c (⟨i, h.1⟩, ⟨j, h.2⟩) else 0 := by
  classical
  rw [Bivariate.ofFn_apply]
  split_ifs with h
  · rw [ofFn_coeff_eq_val_of_lt _ h.1, ofFn_coeff_eq_val_of_lt _ h.2]
  · by_cases hi : i < m
    · rw [ofFn_coeff_eq_val_of_lt _ hi, ofFn_coeff_eq_zero_of_ge _ (by omega)]
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_zero]

/-- Coefficient recovery for `Polynomial.Bivariate.ofFn` within the bounding rectangle `m × n`. -/
@[simp]
theorem Bivariate.coeff_coeff_ofFn_of_lt {R : Type*} [Semiring R] (m n : ℕ)
    (c : Fin m × Fin n → R) {i j : ℕ} (hi : i < m) (hj : j < n) :
    ((Bivariate.ofFn m n c).coeff i).coeff j = c (⟨i, hi⟩, ⟨j, hj⟩) := by
  rw [Bivariate.coeff_coeff_ofFn, dite_eq_left ⟨hi, hj⟩]

/-- Coefficient vanishing for `Polynomial.Bivariate.ofFn` when the outer index is at least `m`. -/
@[simp]
theorem Bivariate.coeff_ofFn_eq_zero_of_ge {R : Type*} [Semiring R] (m n : ℕ)
    (c : Fin m × Fin n → R) {i : ℕ} (hi : m ≤ i) :
    (Bivariate.ofFn m n c).coeff i = 0 := by
  ext j
  rw [Bivariate.coeff_coeff_ofFn, dite_eq_right fun h ↦ (Nat.not_lt.mpr hi) h.1, coeff_zero]

/-- Coefficient vanishing for `Polynomial.Bivariate.ofFn` when the inner index is at least `n`. -/
@[simp]
theorem Bivariate.coeff_coeff_ofFn_eq_zero_of_ge {R : Type*} [Semiring R]
    (m n : ℕ) (c : Fin m × Fin n → R) (i : ℕ) {j : ℕ} (hj : n ≤ j) :
    ((Bivariate.ofFn m n c).coeff i).coeff j = 0 := by
  rw [Bivariate.coeff_coeff_ofFn, dite_eq_right fun h ↦ (Nat.not_lt.mpr hj) h.2]

/-- `Polynomial.Bivariate.ofFn` with an empty outer range is zero. -/
@[simp]
theorem Bivariate.ofFn_zero_left {R : Type*} [Semiring R] (n : ℕ) (c : Fin 0 × Fin n → R) :
    Bivariate.ofFn 0 n c = 0 := by
  simp [Bivariate.ofFn_eq_sum_monomial]

/-- `Polynomial.Bivariate.ofFn` with an empty inner range is zero. -/
@[simp]
theorem Bivariate.ofFn_zero_right {R : Type*} [Semiring R] (m : ℕ) (c : Fin m × Fin 0 → R) :
    Bivariate.ofFn m 0 c = 0 := by
  simp [Bivariate.ofFn_eq_sum_monomial]

/-- `Polynomial.Bivariate.ofFn` is injective: the table is recovered from the coefficients. -/
theorem Bivariate.ofFn_injective {R : Type*} [Semiring R] (m n : ℕ) :
    Function.Injective (Bivariate.ofFn (R := R) m n) := fun c c' h ↦
  _root_.funext fun i : Fin m × Fin n ↦ by
    simpa using congrArg (fun P : R[X][Y] ↦ (P.coeff i.1).coeff i.2) h

/-- A bivariate polynomial lies in the range of `Polynomial.Bivariate.ofFn m n` exactly when its
coefficients vanish outside the rectangle `m × n`. -/
theorem Bivariate.mem_range_ofFn_iff {R : Type*} [Semiring R] {m n : ℕ} {P : R[X][Y]} :
    P ∈ LinearMap.range (Bivariate.ofFn m n) ↔
      ∀ i j, (m ≤ i ∨ n ≤ j) → (P.coeff i).coeff j = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ i j (hi | hj)
    · rw [Bivariate.coeff_ofFn_eq_zero_of_ge m n c hi, coeff_zero]
    · exact Bivariate.coeff_coeff_ofFn_eq_zero_of_ge m n c i hj
  · refine fun hP ↦ ⟨fun rs ↦ (P.coeff rs.1).coeff rs.2, ?_⟩
    ext i j
    rw [Bivariate.coeff_coeff_ofFn]
    split_ifs with h
    · rfl
    · exact (hP i j (by omega)).symm

/-- Outer natural-degree bound `(Bivariate.ofFn m n c).natDegree ≤ m - 1`. -/
theorem Bivariate.natDegree_ofFn_le {R : Type*} [Semiring R] (m n : ℕ)
    (c : Fin m × Fin n → R) :
    (Bivariate.ofFn m n c).natDegree ≤ m - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦
    Bivariate.coeff_ofFn_eq_zero_of_ge m n c (by omega)

/-- Inner coefficient natural-degree bound `((Bivariate.ofFn m n c).coeff i).natDegree ≤ n - 1`. -/
theorem Bivariate.natDegree_coeff_ofFn_le {R : Type*} [Semiring R] (m n : ℕ)
    (c : Fin m × Fin n → R) (i : ℕ) :
    ((Bivariate.ofFn m n c).coeff i).natDegree ≤ n - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦
    Bivariate.coeff_coeff_ofFn_eq_zero_of_ge m n c i (by omega)

/-- The polynomial `y ^ n - f(x)` vanishes at `(a, b)` if `b ^ n = f(a)`. -/
theorem evalEval_X_pow_sub_C_eq_zero {R : Type*} [Ring R] {n : ℕ} {f : R[X]} {a b : R}
    (h : b ^ n = f.eval a) : (X ^ n - C f).evalEval a b = 0 := by
  simp only [evalEval, eval_sub, eval_X_pow, ← map_pow, eval_C, h, sub_self]

/-- Evaluating a bivariate polynomial at `(x, y)` evaluates its coefficients at `x` and the
resulting polynomial at `y`. -/
theorem aevalAeval_eq_eval₂ {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x y : A) (p : R[X][Y]) : aevalAeval x y p = eval₂ (aeval x).toRingHom y p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

/-- In an algebra tower, evaluating the coefficient polynomials in the intermediate algebra
and the resulting univariate polynomial in the top algebra gives bivariate evaluation. -/
theorem aeval_map_aeval {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (x : A) (y : B) (p : R[X][Y]) :
    aeval y (p.map (aeval x : R[X] →ₐ[R] A).toRingHom) =
      aevalAeval (algebraMap A B x) y p := by
  rw [aeval_def, eval₂_map, aevalAeval_eq_eval₂]
  congr 1
  exact RingHom.ext fun q ↦ (aeval_algHom_apply (IsScalarTower.toAlgHom R A B) x q).symm

/-- Algebra homomorphisms commute with evaluation in both variables. -/
theorem aevalAeval_algHom_apply {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) (x y : A) (p : R[X][Y]) :
    aevalAeval (g x) (g y) p = g (aevalAeval x y p) := by
  suffices h : aevalAeval (g x) (g y) = g.comp (aevalAeval x y) from DFunLike.congr_fun h p
  apply (aevalAevalEquiv R B).symm.injective
  simp [aevalAevalEquiv_symm_apply]

/-- Whether a bivariate polynomial vanishes at a pair of points does not change under an injective
algebra homomorphism. -/
theorem aevalAeval_algHom_apply_eq_zero_iff {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (g : A →ₐ[R] B) (hg : Function.Injective g)
    (x y : A) (p : R[X][Y]) : aevalAeval (g x) (g y) p = 0 ↔ aevalAeval x y p = 0 := by
  rw [aevalAeval_algHom_apply, map_eq_zero_iff g hg]

/-- If a specialization `Q(x, Y)` becomes a product of linear factors `Y - r i` after applying an
injective ring homomorphism `f` to a domain, then `Q(x, y) = 0` exactly when `f y` is one of the
`r i`. -/
theorem evalEval_eq_zero_iff_exists_eq_of_map_eq_prod {R S ι : Type*} [CommSemiring R] [CommRing S]
    [IsDomain S] {f : R →+* S} (hf : Function.Injective f) {Q : R[X][Y]} {x : R} {s : Finset ι}
    {r : ι → S}
    (h : (Q.map (mapRingHom f)).map (evalRingHom (f x)) = ∏ i ∈ s, (X - C (r i))) (y : R) :
    Q.evalEval x y = 0 ↔ ∃ i ∈ s, r i = f y := by
  rw [← map_eq_zero_iff f hf, ← map_mapRingHom_evalEval, ← map_evalRingHom_eval, h, ← IsRoot.def,
    isRoot_prod]
  simp only [root_X_sub_C]

/-- The bivariate-to-multivariate equivalence commutes with coefficient maps. -/
@[simp]
theorem Bivariate.equivMvPolynomial_symm_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (φ : MvPolynomial (Fin 2) R) :
    (Bivariate.equivMvPolynomial S).symm (φ.map f) =
      ((Bivariate.equivMvPolynomial R).symm φ).map (mapRingHom f) := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- Evaluation is unchanged by converting a two-variable polynomial to bivariate form. -/
@[simp]
theorem Bivariate.aevalAeval_comp_equivMvPolynomial_symm {R A : Type*}
    [CommSemiring R] [CommSemiring A] [Algebra R A] (x y : A) :
    (aevalAeval x y).comp
        ((Bivariate.equivMvPolynomial R).symm : MvPolynomial (Fin 2) R →ₐ[R] R[X][Y]) =
      MvPolynomial.aeval ![x, y] :=
  MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp

/-- Evaluating `Bivariate.equivMvPolynomial R F` at `v : Fin 2 → R` equals `F.evalEval (v 0) (v 1)`
(evaluating the inner variable at `v 0` and the outer variable at `v 1`). -/
@[simp]
theorem Bivariate.eval_equivMvPolynomial {R : Type*} [CommSemiring R] (F : R[X][Y])
    (v : Fin 2 → R) :
    MvPolynomial.eval v (Bivariate.equivMvPolynomial R F) = F.evalEval (v 0) (v 1) := by
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  have h := congrArg (· (Bivariate.equivMvPolynomial R F))
    (Bivariate.aevalAeval_comp_equivMvPolynomial_symm (R := R) (A := R) (v 0) (v 1))
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    coe_aevalAeval_eq_evalEval, hv] at h
  simpa [MvPolynomial.coe_aeval_eq_eval] using h.symm

/-- If `F : R[X][Y]` has outer natural degree at most `a` and every coefficient `F.coeff i` has
natural degree at most `b`, then `Bivariate.equivMvPolynomial R F` has total degree at most
`a + b`. -/
theorem Bivariate.totalDegree_equivMvPolynomial_le {R : Type*} [CommSemiring R] (F : R[X][Y])
    {a b : ℕ} (ha : F.natDegree ≤ a) (hb : ∀ i, (F.coeff i).natDegree ≤ b) :
    (Bivariate.equivMvPolynomial R F).totalDegree ≤ a + b := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (Bivariate.equivMvPolynomial R F) 0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  rw [F.as_sum_support_C_mul_X_pow, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr ↦ ?_)
  have hr_le : r ≤ a := (le_natDegree_of_mem_supp r hr).trans ha
  rw [map_mul, map_pow, Bivariate.equivMvPolynomial_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (Bivariate.equivMvPolynomial R (C (F.coeff r))).totalDegree ≤ b := by
    rw [(F.coeff r).as_sum_support_C_mul_X_pow, map_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    have hs_le : s ≤ b := (le_natDegree_of_mem_supp s hs).trans (hb r)
    rw [map_mul, map_mul, map_pow, map_pow, Bivariate.equivMvPolynomial_C_X]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hcoeff :
        (Bivariate.equivMvPolynomial R (C (C ((F.coeff r).coeff s)))).totalDegree = 0 := by
      rw [Bivariate.equivMvPolynomial_C_C, MvPolynomial.totalDegree_C]
    rw [hcoeff, zero_add]
    exact (MvPolynomial.totalDegree_pow _ s).trans (by
      simpa [MvPolynomial.totalDegree_X] using hs_le)
  have hX : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ r).totalDegree ≤ r :=
    (MvPolynomial.totalDegree_pow _ r).trans (by simp [MvPolynomial.totalDegree_X])
  exact (Nat.add_le_add hC hX).trans (by omega)

/-- The coefficient of `Y ^ n` in `f(X + Y)` is the Hasse derivative `hasseDeriv n f`. -/
theorem coeff_aeval_C_X_add_Y {R : Type*} [CommSemiring R] (f : R[X]) (n : ℕ) :
    (aeval (C X + Y : R[X][Y]) f).coeff n = hasseDeriv n f := by
  -- `f(X + Y)` is the Taylor expansion of `f(Y)` at `X`, whose coefficients are the Hasse
  -- derivatives of `f`.
  rw [aeval_eq_map_algebraMap_comp, algebraMap_eq, add_comm, ← taylor_apply, taylor_coeff,
    hasseDeriv_map, eval_map, eval₂_C_X]

/-- The coefficient of `X ^ a * Y ^ b` in `f(X + Y)` is `(a + b).choose b * f_{a+b}`. -/
@[simp]
theorem coeff_coeff_aeval_C_X_add_Y {R : Type*} [CommSemiring R] (f : R[X]) (a b : ℕ) :
    ((aeval (C X + Y : R[X][Y]) f).coeff b).coeff a =
      ((a + b).choose b : R) * f.coeff (a + b) := by
  rw [coeff_aeval_C_X_add_Y, hasseDeriv_coeff]

/-- The coefficient of `Y ^ n` in `f(X * Y)` is `f_n X ^ n`. -/
@[simp]
theorem coeff_aeval_C_X_mul_Y {R : Type*} [CommSemiring R] (f : R[X]) (n : ℕ) :
    (aeval (C X * Y : R[X][Y]) f).coeff n = monomial n (f.coeff n) := by
  -- `f(X * Y)` is `f(Y)` with `Y` scaled by `X`.
  rw [aeval_eq_map_algebraMap_comp, algebraMap_eq, comp_C_mul_X_coeff, coeff_map,
    C_mul_X_pow_eq_monomial]

/-- The coefficient of `X ^ m * Y ^ n` in `X ^ i * Y ^ j * r`. -/
theorem coeff_coeff_C_X_pow_mul_Y_pow_mul_C_C {R : Type*} [Semiring R] (i j m n : ℕ) (r : R) :
    ((C X ^ i * Y ^ j * C (C r) : R[X][Y]).coeff n).coeff m = if i = m ∧ j = n then r else 0 := by
  rw [coeff_mul_C, ← C_pow, coeff_C_mul_X_pow]
  split_ifs <;> simp_all [coeff_X_pow, eq_comm]

/-- The coefficient of `X ^ m * Y ^ n` in `X ^ i * (X + Y) ^ j * r`. -/
theorem coeff_coeff_C_X_pow_mul_C_X_add_Y_pow_mul_C_C {R : Type*} [Semiring R] (i j m n : ℕ)
    (r : R) : ((C X ^ i * (C X + Y) ^ j * C (C r) : R[X][Y]).coeff n).coeff m =
      if i + j = m + n then j.choose n * r else 0 := by
  rw [coeff_mul_C, ← C_pow, coeff_C_mul, add_comm (C X), coeff_X_add_C_pow]
  simp only [← mul_assoc, ← pow_add, coeff_mul_C, coeff_mul_natCast, coeff_X_pow]
  rcases lt_or_ge j n with hj | hj
  · simp [Nat.choose_eq_zero_of_lt hj]
  · simp only [ite_mul, one_mul, zero_mul]
    exact if_congr (by lia) rfl rfl

/-- Evaluation of the `j`-th outer derivative of the bivariate monomial `a * z' ^ s * z ^ r` over
any commutative semiring. -/
theorem eval_iterate_derivative_map_monomial_monomial {A : Type*} [CommSemiring A]
    (a : A) (r s j : ℕ) (z z' : A) :
    (Polynomial.derivative^[j]
      ((Polynomial.monomial r (Polynomial.monomial s a)).map
        (Polynomial.evalRingHom z'))).eval z =
      a * z' ^ s * (r.descFactorial j : A) * z ^ (r - j) := by
  simp only [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, coe_evalRingHom, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
    eval_mul, eval_C, eval_pow, eval_X, C_eq_natCast, eval_natCast]
  ring

/-- Swapping the two variables of a bivariate polynomial transposes its coefficient indices. -/
@[simp]
theorem coeff_coeff_swap {R : Type*} [CommSemiring R] (P : R[X][Y]) (r s : ℕ) :
    ((Bivariate.swap P).coeff s).coeff r = (P.coeff r).coeff s := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial k p =>
    rw [Bivariate.swap_monomial, mul_comm, coeff_C_mul, coeff_map, mul_comm, coeff_C_mul,
      coeff_X_pow]
    by_cases hkr : r = k
    · subst hkr
      simp
    · simp [hkr]

/-- The natural degree of `Bivariate.swap P` is at most `d` if and only if every coefficient of
`P` has natural degree at most `d`. -/
theorem natDegree_swap_le_iff {R : Type*} [CommSemiring R] (P : R[X][Y]) (d : ℕ) :
    (Bivariate.swap P).natDegree ≤ d ↔ ∀ i, (P.coeff i).natDegree ≤ d := by
  constructor
  · intro h i
    refine natDegree_le_iff_coeff_eq_zero.mpr fun s hs ↦ ?_
    rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hs), coeff_zero]
  · intro h
    refine natDegree_le_iff_coeff_eq_zero.mpr fun s hs ↦ ?_
    ext r
    rw [coeff_coeff_swap, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h r) hs)

/-- Over a commutative semiring without zero divisors, if a bivariate polynomial factors as
`P = C c * s.prod` with `c ≠ 0` and all factors in `s` nonzero, then `(Bivariate.swap P).natDegree`
is `c.natDegree` plus the sum of `(Bivariate.swap F).natDegree` over `F ∈ s`. -/
theorem natDegree_swap_eq_of_eq_C_mul_multiset_prod {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {P : R[X][Y]} {c : R[X]} {s : Multiset R[X][Y]} (hPeq : P = C c * s.prod) (hc0 : c ≠ 0)
    (hs0 : ∀ F ∈ s, F ≠ 0) :
    (Bivariate.swap P).natDegree =
      c.natDegree + (s.map fun F ↦ (Bivariate.swap F).natDegree).sum := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact absurd (Subsingleton.elim c 0) hc0
  have hswap_ne : ∀ q ∈ s.map (Bivariate.swap (R := R)), q ≠ 0 := by
    intro q hq
    obtain ⟨F, hF, rfl⟩ := Multiset.mem_map.mp hq
    simpa using hs0 F hF
  have hmap_c : c.map (C : R →+* R[X]) ≠ 0 := by
    simpa using (Polynomial.map_injective (C : R →+* R[X]) C_injective).ne hc0
  have hswap_prod : (s.map (Bivariate.swap (R := R))).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h0 ↦ hswap_ne 0 h0 rfl
  rw [hPeq, map_mul, Bivariate.swap_C, map_multiset_prod,
    natDegree_mul hmap_c hswap_prod,
    natDegree_map_eq_of_injective C_injective,
    natDegree_multiset_prod _ fun h0 ↦ hswap_ne 0 h0 rfl,
    Multiset.map_map, Function.comp_def]

/-- If every coefficient of each `P i` in `R[X][Y]` has natural degree at most `a i`, every
coefficient of `∏ i ∈ s, P i` has natural degree at most `∑ i ∈ s, a i`. -/
theorem natDegree_coeff_prod_le_of_le {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (P : ι → R[X][Y]) {a : ι → ℕ} (hP : ∀ i ∈ s, ∀ j, ((P i).coeff j).natDegree ≤ a i) (n : ℕ) :
    ((∏ i ∈ s, P i).coeff n).natDegree ≤ ∑ i ∈ s, a i := by
  refine (natDegree_swap_le_iff _ _).1 ?_ n
  rw [map_prod]
  exact (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun i hi ↦ (natDegree_swap_le_iff _ _).2 (hP i hi))

/-- Total-degree bounds add up in products of bivariate polynomials: if `deg (P.coeff j) + j ≤ a`
and `deg (Q.coeff j) + j ≤ b` for all `j`, then `deg ((P * Q).coeff n) + n ≤ a + b`. -/
theorem degree_coeff_mul_add_le_of_le {R : Type*} [Semiring R] {P Q : R[X][Y]} {a b : ℕ}
    (hP : ∀ j, (P.coeff j).degree + j ≤ a) (hQ : ∀ j, (Q.coeff j).degree + j ≤ b) (n : ℕ) :
    ((P * Q).coeff n).degree + n ≤ (a + b : ℕ) := by
  have key : ∀ p ∈ Finset.antidiagonal n,
      (P.coeff p.1 * Q.coeff p.2).degree + n ≤ (a + b : ℕ) := by
    intro p hp
    rw [← Finset.mem_antidiagonal.1 hp]
    push_cast
    calc (P.coeff p.1 * Q.coeff p.2).degree + ((p.1 : WithBot ℕ) + p.2)
        ≤ (P.coeff p.1).degree + (Q.coeff p.2).degree + ((p.1 : WithBot ℕ) + p.2) := by
          gcongr
          exact degree_mul_le _ _
      _ = ((P.coeff p.1).degree + p.1) + ((Q.coeff p.2).degree + p.2) := by abel
      _ ≤ a + b := add_le_add (hP _) (hQ _)
  obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_sup (Finset.antidiagonal n) ⟨(0, n), by simp⟩
    (fun p ↦ (P.coeff p.1 * Q.coeff p.2).degree)
  calc ((P * Q).coeff n).degree + n
      ≤ (P.coeff p.1 * Q.coeff p.2).degree + n := by
        rw [coeff_mul]
        gcongr
        exact (degree_sum_le _ _).trans h.le
    _ ≤ (a + b : ℕ) := key p hp

/-- Total-degree bounds add up in products of bivariate polynomials: if
`deg ((P i).coeff j) + j ≤ a i` for all `i ∈ s` and all `j`, then
`deg ((∏ i ∈ s, P i).coeff n) + n ≤ ∑ i ∈ s, a i`. -/
theorem degree_coeff_prod_add_le_of_le {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (P : ι → R[X][Y]) {a : ι → ℕ} (hP : ∀ i ∈ s, ∀ j, ((P i).coeff j).degree + j ≤ a i) (n : ℕ) :
    ((∏ i ∈ s, P i).coeff n).degree + n ≤ (∑ i ∈ s, a i : ℕ) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [coeff_one, hn]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact degree_coeff_mul_add_le_of_le (hP i (s.mem_insert_self i))
      (ih fun j hj ↦ hP j (Finset.mem_insert_of_mem hj)) n

/-- If `deg A` and `deg B` are coprime, then `A` satisfies no nontrivial polynomial relation of
degree less than `deg B` with coefficients in `L[B]`: the terms have distinct degrees. -/
theorem eq_zero_of_eval₂_compRingHom_eq_zero {L : Type*} [CommSemiring L] [NoZeroDivisors L]
    {A B : L[X]}
    (hcop : A.natDegree.Coprime B.natDegree) {D : L[X][X]} (hD : D.natDegree < B.natDegree)
    (h : D.eval₂ (compRingHom B) A = 0) : D = 0 := by
  nontriviality L
  have hdeg {i : ℕ} (hi : (D.coeff i).comp B * A ^ i ≠ 0) :
      ((D.coeff i).comp B * A ^ i).degree =
        ((D.coeff i).natDegree * B.natDegree + i * A.natDegree : ℕ) := by
    rw [degree_eq_natDegree hi, natDegree_mul (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi),
      natDegree_comp, natDegree_pow]
  rw [eval₂_eq_sum_range] at h
  simp only [coe_compRingHom_apply] at h
  have hsup := degree_sum_eq_of_disjoint (fun i ↦ (D.coeff i).comp B * A ^ i)
    (Finset.range (D.natDegree + 1)) fun i hi j hj hij heq ↦ hij ?_
  · rw [h, degree_zero, eq_comm, Finset.sup_eq_bot_iff] at hsup
    by_contra hD0
    have hi : D.coeff D.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hD0
    have hiD := hsup _ (Finset.self_mem_range_succ _)
    rw [degree_eq_bot, mul_eq_zero] at hiD
    have hBC (b : L) : B ≠ C b := by
      rintro rfl
      simp at hD
    rcases hiD with h0 | h0
    · rcases comp_eq_zero_iff.1 h0 with h0 | h0
      · exact hi h0
      · exact hBC _ h0.2
    · obtain ⟨rfl, hi0⟩ := pow_eq_zero_iff'.1 h0
      rw [natDegree_zero, Nat.coprime_zero_left] at hcop
      lia
  · obtain ⟨hiD, hi0⟩ := hi
    obtain ⟨hjD, hj0⟩ := hj
    have hiD := Finset.mem_range_succ_iff.1 hiD
    have hjD := Finset.mem_range_succ_iff.1 hjD
    have heq : (D.coeff i).natDegree * B.natDegree + i * A.natDegree =
        (D.coeff j).natDegree * B.natDegree + j * A.natDegree := by
      exact_mod_cast (hdeg hi0).symm.trans (heq.trans (hdeg hj0))
    rw [Nat.mul_comm _ B.natDegree, Nat.mul_comm (D.coeff j).natDegree] at heq
    exact ((Nat.mul_add_mul_eq_mul_add_mul_iff_of_coprime hcop.symm
      (hiD.trans_lt hD) (hjD.trans_lt hD)).mp heq).2

end Polynomial
