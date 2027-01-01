/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.SetTheory.Cardinal.Order

/-!
# Degree bounds for multivariate polynomials

A variable `Xᵢ` has total degree at most `1` over every commutative semiring. Mathlib's
`MvPolynomial.totalDegree_X` computes it exactly but needs a nontrivial semiring.

A ring homomorphism `f : R →+* S` applied to the coefficients of a multivariate polynomial `P`
can only remove monomials, so it does not raise any partial degree or the total degree. These are
forms of Mathlib's `MvPolynomial.degrees_map_le`. When `f` is injective it keeps every monomial,
so it preserves the total degree. Likewise an injective renaming of the variables preserves the
total degree, the equality case of Mathlib's `MvPolynomial.totalDegree_rename_le`.

Every element in the `R`-linear span of a family `x : σ → S` in an `R`-algebra `S` is the value at
`x` of a polynomial over `R` of total degree at most `1`, obtained by replacing each generator `xᵢ`
with `Xᵢ`.

Substituting polynomials of total degree at most `D` for the variables occurring in a polynomial
`p`, possibly mapping its coefficients along a ring homomorphism, multiplies the total degree by at
most `D`. This bounds the degrees of polynomial expressions after a change of generators of a
finitely generated algebra.

For a polynomial whose coefficients are themselves polynomials, bounds on the total degrees of the
coefficients add under multiplication. Entrywise bounds on matrices of polynomials likewise add
under matrix multiplication, and give bounds for determinants, adjugates and cross products.

Over a semiring without zero divisors the total degree is additive on products of nonzero
polynomials, so it is invariant under association and defines a degree on classes of associated
polynomials.

A univariate polynomial over a multivariate polynomial ring has finitely many nonzero coefficients,
so their total degrees are bounded.

## Main definitions

* `Associates.totalDegree`: the total degree of a class of associated polynomials.

## Main results

* `TauCeti.totalDegree_X_le`: `(X i).totalDegree ≤ 1`, over any commutative semiring.
* `MvPolynomial.degreeOf_map_le`: `degreeOf i (P.map f) ≤ degreeOf i P`.
* `MvPolynomial.totalDegree_map_le`: `(P.map f).totalDegree ≤ P.totalDegree`.
* `MvPolynomial.totalDegree_map_of_injective`: an injective `f` preserves the total degree.
* `MvPolynomial.totalDegree_rename_of_injective`: an injective renaming of the variables preserves
  the total degree.
* `MvPolynomial.degreeOf_sum_C_mul_X_le` and `MvPolynomial.degreeOf_sum_C_mul_X_eq_zero`: a linear
  form `∑ k ∈ s, c k X (f k)` has degree at most `1` in every variable, and degree `0` in every
  variable outside the `f k`.
* `MvPolynomial.degreeOf_C_mul_X_pow_eq_zero`: `c X j ^ n` has degree `0` in every variable other
  than `X j`.
* `Polynomial.exists_forall_totalDegree_coeff_le`: the coefficients of a univariate polynomial
  over a multivariate polynomial ring have bounded total degree.
* `MvPolynomial.exists_totalDegree_le_one_aeval_eq_of_mem_span`: every
  `t ∈ Submodule.span R (Set.range x)` is `aeval x P` for some `P` with `P.totalDegree ≤ 1`.
* `MvPolynomial.sum_support_le_totalDegree_mul`: if `m ∈ p.support` and `g j ≤ m j * D` for every
  `j ∈ m.support`, then `∑ j ∈ m.support, g j ≤ p.totalDegree * D`.
* `MvPolynomial.totalDegree_eval₂_C_comp_le`: if every `f i` with `i ∈ p.vars` has total degree
  at most `D`, then `p.eval₂ (C.comp φ) f` has total degree at most `p.totalDegree * D`.
* `MvPolynomial.totalDegree_aeval_le`: the same bound for `aeval f p`.
* `MvPolynomial.totalDegree_algHom_apply_le`: the same bound for the value `φ p` of an algebra
  homomorphism `φ`, in terms of the total degrees of the `φ (X i)` with `i ∈ p.vars`.
* `MvPolynomial.totalDegree_polynomial_aeval_le` and `MvPolynomial.totalDegree_polynomial_aeval`:
  the total degree of `h(f)`, for a univariate polynomial `h`, is at most `deg h * deg f`, with
  equality over a semiring without zero divisors.
* `MvPolynomial.totalDegree_C_mul_add_C`: over a semiring without zero divisors, `a f + b` with
  `a ≠ 0` has the same total degree as `f`.
* `MvPolynomial.totalDegree_coeff_mul_le` and `MvPolynomial.totalDegree_coeff_pow_le`: if the
  coefficients of `p` and `q` have total degree at most `a` and `b`, then those of `p * q` have
  total degree at most `a + b`, and those of `p ^ m` at most `m * a`.
* `MvPolynomial.totalDegree_listProd_apply_le`: the entries of a product of `l` matrices of
  polynomials of total degree at most `d` have total degree at most `l * d`.
* `MvPolynomial.totalDegree_mulVec_apply_le`: if the entries of a matrix `A` and of a vector `y` of
  polynomials have total degree at most `d` and `e`, then those of `A *ᵥ y` have total degree at
  most `d + e`.
* `MvPolynomial.totalDegree_det_le_sum`: if the entries of row `i` of a matrix of polynomials have
  total degree at most `d i`, then its determinant has total degree at most `∑ i, d i`.
* `MvPolynomial.degreeOf_eval₂_le`: the partial-degree form, for coefficients mapped to polynomials
  of degree at most `c` in `Xᵢ`: the bound is `c + p.totalDegree * D`.
* `MvPolynomial.totalDegree_det_le`: a determinant of polynomials of total degree at most `d` has
  total degree at most `d` times the size of the matrix.
* `MvPolynomial.totalDegree_adjugate_apply_le`: the entries of the adjugate of such a matrix have
  total degree at most `d` times one less than the size of the matrix.
* `MvPolynomial.totalDegree_cross_apply_le`: if the components of `u` and `v` have total degree at
  most `a` and `b`, then those of `u ⨯₃ v` have total degree at most `a + b`.
* `MvPolynomial.degreeOf_multiset_prod_le`: the degree of a product of polynomials in a variable is
  at most the sum of their degrees in it.
* `MvPolynomial.totalDegree_X_sub_X`: the difference of two distinct variables has total degree `1`.
* `MvPolynomial.totalDegree_pow_of_isReduced`: over a reduced semiring, the total degree of `f ^ n`
  is `n` times that of `f`.
* `Associated.totalDegree_eq`: associated polynomials have the same total degree.
* `MvPolynomial.totalDegree_multiset_prod_of_ne_zero`: the total degree of a product of nonzero
  polynomials is the sum of their total degrees.
* `MvPolynomial.totalDegree_prod_X_sub_C_le` and `MvPolynomial.coeff_sum_single_prod_X_sub_C`: the
  product `∏ i ∈ s, (X_{f i} - aᵢ)` has total degree at most `#s`, and its coefficient of
  `∏ i ∈ s, X_{f i}` is `1`.
-/

public section

namespace TauCeti

open MvPolynomial

/-- A variable has total degree at most `1`. Unlike Mathlib's `MvPolynomial.totalDegree_X`, this
needs no nontriviality assumption on `R`. -/
@[simp]
theorem totalDegree_X_le {σ R : Type*} [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans_eq (by simp)

end TauCeti

namespace MvPolynomial

/-- The sum of the squares of two distinct variables plus a constant has total degree two. -/
theorem totalDegree_X_sq_add_X_sq_add_C {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {i j : σ} (hij : i ≠ j) (c : R) :
    (X i ^ 2 + X j ^ 2 + C c).totalDegree = 2 := by
  classical
  apply le_antisymm
  · grw [totalDegree_add, totalDegree_add, totalDegree_X_pow, totalDegree_X_pow]
    simp
  · have h : Finsupp.single i 2 ∈ (X i ^ 2 + X j ^ 2 + C c).support := by
      simp [mem_support_iff, coeff_X_pow, coeff_C, Finsupp.single_eq_single_iff, hij]
    simpa [Finsupp.sum_single_index] using le_totalDegree h

/-- Mapping the coefficients of `P` does not raise its degree in `Xᵢ`. -/
theorem degreeOf_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial σ R) (i : σ) : (P.map f).degreeOf i ≤ P.degreeOf i :=
  degreeOf_le_iff.2 fun _ hs ↦ monomial_le_degreeOf i (support_map_subset f P hs)

/-- Mapping the coefficients of `p` does not raise its total degree. -/
theorem totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (p.map f).totalDegree ≤ p.totalDegree := by
  rw [totalDegree, Finset.sup_le_iff]
  exact fun _ hs ↦ le_totalDegree (support_map_subset f p hs)

/-- Mapping the coefficients of `p` along an injective ring homomorphism preserves its total
degree. -/
theorem totalDegree_map_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (p : MvPolynomial σ R) {f : R →+* S} (hf : Function.Injective f) :
    (p.map f).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective p hf]

/-- Renaming the variables of `p` along an injective map preserves its total degree. -/
theorem totalDegree_rename_of_injective {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (rename f p).totalDegree = p.totalDegree := by
  rw [← weightedTotalDegree_one, weightedTotalDegree_rename_of_injective hf, Pi.one_comp,
    weightedTotalDegree_one]

/-- The coefficients of a univariate polynomial over a multivariate polynomial ring have bounded
total degree. -/
theorem _root_.Polynomial.exists_forall_totalDegree_coeff_le {σ R : Type*} [CommSemiring R]
    (Q : Polynomial (MvPolynomial σ R)) : ∃ m, ∀ i, (Q.coeff i).totalDegree ≤ m := by
  obtain ⟨m, hm⟩ := ((Finsupp.finite_range Q.coeff).image totalDegree).bddAbove
  exact ⟨m, fun i ↦ hm (Set.mem_image_of_mem _ (Set.mem_range_self i))⟩

/-- Every element in the `R`-linear span of a family `x : σ → S` is the value at `x` of a
multivariate polynomial over `R` of total degree at most `1`. -/
theorem exists_totalDegree_le_one_aeval_eq_of_mem_span {σ R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] {x : σ → S} {t : S}
    (ht : t ∈ Submodule.span R (Set.range x)) :
    ∃ P : MvPolynomial σ R, P.totalDegree ≤ 1 ∧ aeval x P = t := by
  induction ht using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨X i, TauCeti.totalDegree_X_le i, aeval_X x i⟩
  | zero => exact ⟨0, by simp, map_zero _⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨P, hPd, rfl⟩ := hp
    obtain ⟨Q, hQd, rfl⟩ := hq
    exact ⟨P + Q, (totalDegree_add P Q).trans (max_le hPd hQd), map_add _ P Q⟩
  | smul c _ _ hp =>
    obtain ⟨P, hPd, rfl⟩ := hp
    exact ⟨c • P, (totalDegree_smul_le c P).trans hPd, map_smul _ c P⟩

/-- If `m` is an exponent in the support of `p` and `g j ≤ m j * D` for every variable `j` in the
support of `m`, then `∑ j ∈ m.support, g j ≤ p.totalDegree * D`. -/
theorem sum_support_le_totalDegree_mul {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {m : σ →₀ ℕ} (hm : m ∈ p.support) {g : σ → ℕ} {D : ℕ}
    (hg : ∀ j ∈ m.support, g j ≤ m j * D) : ∑ j ∈ m.support, g j ≤ p.totalDegree * D :=
  calc ∑ j ∈ m.support, g j ≤ ∑ j ∈ m.support, m j * D := Finset.sum_le_sum hg
    _ = (m.sum fun _ e ↦ e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

/-- Substituting polynomials of total degree at most `D` for the variables of `p`, while mapping
the coefficients along a ring homomorphism `φ`, multiplies the total degree by at most `D`. Only
the variables that occur in `p` need to be bounded. -/
theorem totalDegree_eval₂_C_comp_le {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    (p : MvPolynomial σ R) (φ : R →+* S) {f : σ → MvPolynomial τ S} {D : ℕ}
    (hf : ∀ i ∈ p.vars, (f i).totalDegree ≤ D) :
    (p.eval₂ (C.comp φ) f).totalDegree ≤ p.totalDegree * D := by
  rw [eval₂_eq]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [RingHom.comp_apply, ← smul_eq_C_mul]
  refine (totalDegree_smul_le _ _).trans <| (totalDegree_finsetProd _ _).trans ?_
  exact sum_support_le_totalDegree_mul hs fun i hi ↦
    (totalDegree_pow _ _).trans <|
      Nat.mul_le_mul_left _ (hf i (support_subset_vars_of_mem_support hs hi))

/-- Substituting polynomials of total degree at most `D` for the variables of `p` multiplies the
total degree by at most `D`. Only the variables that occur in `p` need to be bounded. -/
theorem totalDegree_aeval_le {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {f : σ → MvPolynomial τ S} {D : ℕ} (p : MvPolynomial σ R)
    (hf : ∀ i ∈ p.vars, (f i).totalDegree ≤ D) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  rw [aeval_def, IsScalarTower.algebraMap_eq R S (MvPolynomial τ S), algebraMap_eq]
  exact totalDegree_eval₂_C_comp_le p (algebraMap R S) hf

/-- An algebra homomorphism whose values on the variables of `p` have total degree at most `D`
multiplies the total degree of `p` by at most `D`. This is `MvPolynomial.totalDegree_aeval_le` for a
homomorphism that is not given as an evaluation. -/
theorem totalDegree_algHom_apply_le {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ S) {D : ℕ} (p : MvPolynomial σ R)
    (hφ : ∀ i ∈ p.vars, (φ (X i)).totalDegree ≤ D) :
    (φ p).totalDegree ≤ p.totalDegree * D := by
  rw [aeval_unique φ]
  exact totalDegree_aeval_le p hφ

/-- Evaluating a univariate polynomial `h` at a multivariate polynomial `f` gives total degree at
most the product of the degrees. -/
theorem totalDegree_polynomial_aeval_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (f : MvPolynomial σ S) (h : Polynomial R) :
    (Polynomial.aeval f h).totalDegree ≤ h.natDegree * f.totalDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine totalDegree_finsetSum_le fun n hn ↦ (totalDegree_smul_le _ _).trans <|
    (totalDegree_pow _ _).trans <| Nat.mul_le_mul_right _ (by simpa [Nat.lt_succ_iff] using hn)

/-- If all coefficients of `p` have total degree at most `a` and all coefficients of `q` have total
degree at most `b`, then all coefficients of `p * q` have total degree at most `a + b`. -/
theorem totalDegree_coeff_mul_le {σ τ R : Type*} [CommSemiring R]
    {p q : MvPolynomial τ (MvPolynomial σ R)} {a b : ℕ} (hp : ∀ m, (p.coeff m).totalDegree ≤ a)
    (hq : ∀ m, (q.coeff m).totalDegree ≤ b) (m : τ →₀ ℕ) :
    ((p * q).coeff m).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun x _ ↦
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp x.1) (hq x.2))

/-- If all coefficients of `p` have total degree at most `a`, then all coefficients of `p ^ n` have
total degree at most `n * a`. -/
theorem totalDegree_coeff_pow_le {σ τ R : Type*} [CommSemiring R]
    {p : MvPolynomial τ (MvPolynomial σ R)} {a : ℕ} (hp : ∀ m, (p.coeff m).totalDegree ≤ a)
    (n : ℕ) (m : τ →₀ ℕ) : ((p ^ n).coeff m).totalDegree ≤ n * a := by
  classical
  induction n generalizing m with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact totalDegree_coeff_mul_le ih hp m

/-- If every entry of every matrix in the list `L` has total degree at most `d`, then every entry
of `L.prod` has total degree at most `d` times the length of `L`. -/
theorem totalDegree_listProd_apply_le {R σ ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {L : List (Matrix ι ι (MvPolynomial σ R))} {d : ℕ}
    (h : ∀ M ∈ L, ∀ i j, (M i j).totalDegree ≤ d) (i j : ι) :
    (L.prod i j).totalDegree ≤ L.length * d := by
  induction L generalizing i j with
  | nil => rw [List.prod_nil, Matrix.one_apply]; split_ifs <;> simp
  | cons M L ih =>
    rw [List.forall_mem_cons] at h
    rw [List.prod_cons, Matrix.mul_apply, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact totalDegree_finsetSum_le fun x _ ↦
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.1 i x) (ih h.2 x j))

open Matrix in
/-- If the entries of a matrix `A` of polynomials have total degree at most `d` and those of a
vector `y` have total degree at most `e`, then the entries of `A *ᵥ y` have total degree at most
`d + e`. -/
theorem totalDegree_mulVec_apply_le {R σ m n : Type*} [CommSemiring R] [Fintype n]
    {A : Matrix m n (MvPolynomial σ R)} {y : n → MvPolynomial σ R} {d e : ℕ}
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (hy : ∀ j, (y j).totalDegree ≤ e) (i : m) :
    ((A *ᵥ y) i).totalDegree ≤ d + e :=
  totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans (add_le_add (hA i j) (hy j))

/-- If the entries of row `i` of a square matrix of polynomials have total degree at most `d i`,
then its determinant has total degree at most `∑ i, d i`. -/
theorem totalDegree_det_le_sum {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (MvPolynomial σ R)} {d : ι → ℕ} (h : ∀ i j, (M i j).totalDegree ≤ d i) :
    M.det.totalDegree ≤ ∑ i, d i := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun τ _ ↦ ?_
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ j, (M (τ j) j).totalDegree ≤ ∑ j, d (τ j) := Finset.sum_le_sum fun j _ ↦ h _ _
    _ = ∑ i, d i := Equiv.sum_comp τ d

/-- Let `φ` map the coefficients of `p` to polynomials of degree at most `c` in `Xᵢ`, and let `f`
replace the variables of `p` by polynomials of degree at most `D` in `Xᵢ`. Then `p.eval₂ φ f` has
degree at most `c + p.totalDegree * D` in `Xᵢ`. Only the coefficients on the support of `p` and the
variables that occur in `p` need to be bounded. -/
theorem degreeOf_eval₂_le {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] (i : τ)
    (p : MvPolynomial σ R) (φ : R →+* MvPolynomial τ S) {f : σ → MvPolynomial τ S} {c D : ℕ}
    (hφ : ∀ m ∈ p.support, degreeOf i (φ (p.coeff m)) ≤ c)
    (hf : ∀ j ∈ p.vars, degreeOf i (f j) ≤ D) :
    degreeOf i (p.eval₂ φ f) ≤ c + p.totalDegree * D := by
  rw [eval₂_eq]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  refine (degreeOf_mul_le i _ _).trans (add_le_add (hφ m hm) ?_)
  exact (degreeOf_prod_le i _ _).trans <| sum_support_le_totalDegree_mul hm fun j hj ↦
    (degreeOf_pow_le i _ _).trans <|
      Nat.mul_le_mul_left _ (hf j (support_subset_vars_of_mem_support hm hj))

/-- The determinant of a square matrix of polynomials of total degree at most `d` has total
degree at most `d` times the size of the matrix. -/
theorem totalDegree_det_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (MvPolynomial σ R)} {d : ℕ} (h : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card ι * d :=
  (totalDegree_det_le_sum h).trans_eq (by simp)

/-- The entries of the adjugate of a square matrix of polynomials of total degree at most `d` have
total degree at most `d` times one less than the size of the matrix. -/
theorem totalDegree_adjugate_apply_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (MvPolynomial σ R)} {d : ℕ} (h : ∀ i j, (M i j).totalDegree ≤ d) (i j : ι) :
    (M.adjugate i j).totalDegree ≤ (Fintype.card ι - 1) * d := by
  -- the entry is the determinant of `M` with row `j` replaced by a row of constants
  have hrow (x y : ι) :
      (M.updateRow j (Pi.single i 1) x y).totalDegree ≤ if x = j then 0 else d := by
    split_ifs with hx
    · rw [hx, Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp
    · rw [Matrix.updateRow_ne hx]
      exact h x y
  rw [Matrix.adjugate_apply]
  refine (totalDegree_det_le_sum hrow).trans_eq ?_
  simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]

open Matrix in
/-- The components of the cross product of vectors of polynomials of total degree at most `a` and
`b` have total degree at most `a + b`. -/
theorem totalDegree_cross_apply_le {σ R : Type*} [CommRing R] {u v : Fin 3 → MvPolynomial σ R}
    {a b : ℕ} (hu : ∀ i, (u i).totalDegree ≤ a) (hv : ∀ i, (v i).totalDegree ≤ b) (i : Fin 3) :
    ((u ⨯₃ v) i).totalDegree ≤ a + b := by
  have key (j k : Fin 3) : (u j * v k - u k * v j).totalDegree ≤ a + b :=
    (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (add_le_add (hu j) (hv k)))
      ((totalDegree_mul _ _).trans (add_le_add (hu k) (hv j))))
  rw [cross_apply]
  fin_cases i
  · exact key 1 2
  · exact key 2 0
  · exact key 0 1

/-- A linear form `∑ k ∈ s, c k X (f k)` has degree at most one in every variable. -/
theorem degreeOf_sum_C_mul_X_le {σ R κ : Type*} [CommSemiring R] (s : Finset κ) (c : κ → R)
    (f : κ → σ) (i : σ) : degreeOf i (∑ k ∈ s, C (c k) * X (f k)) ≤ 1 := by
  classical
  refine (degreeOf_sum_le i s _).trans (Finset.sup_le fun k _ ↦ ?_)
  exact (degreeOf_C_mul_le _ i _).trans
    ((degreeOf_le_totalDegree _ i).trans (TauCeti.totalDegree_X_le _))

/-- A linear form `∑ k ∈ s, c k X (f k)` has degree zero in a variable outside the `f k`. -/
theorem degreeOf_sum_C_mul_X_eq_zero {σ R κ : Type*} [CommSemiring R] (s : Finset κ)
    (c : κ → R) {f : κ → σ} {i : σ} (h : ∀ k, f k ≠ i) :
    degreeOf i (∑ k ∈ s, C (c k) * X (f k)) = 0 := by
  classical
  refine Nat.le_zero.1 ((degreeOf_sum_le i s _).trans (Finset.sup_le fun k _ ↦ ?_))
  exact (degreeOf_C_mul_le _ i _).trans (degreeOf_X_of_ne (h k).symm).le

/-- A term `c X j ^ n` has degree zero in every variable other than `X j`. -/
theorem degreeOf_C_mul_X_pow_eq_zero {σ R : Type*} [CommSemiring R] {i j : σ} (h : i ≠ j)
    (c : R) (n : ℕ) : degreeOf i (C c * X j ^ n) = 0 :=
  Nat.le_zero.1 ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_pow_of_ne n h).le)

/-- The degree of a product of polynomials in a variable is at most the sum of their degrees in
it, the `degreeOf` form of Mathlib's `MvPolynomial.totalDegree_multiset_prod`. -/
theorem degreeOf_multiset_prod_le {σ R : Type*} [CommSemiring R] (i : σ)
    (s : Multiset (MvPolynomial σ R)) : s.prod.degreeOf i ≤ (s.map (degreeOf i)).sum :=
  s.apply_prod_le_sum_map _ (degreeOf_one i).le (degreeOf_mul_le i)

/-- The difference of two distinct variables has total degree `1`. -/
theorem totalDegree_X_sub_X {σ R : Type*} [CommRing R] [Nontrivial R] {i j : σ} (h : i ≠ j) :
    (X i - X j : MvPolynomial σ R).totalDegree = 1 :=
  ((isHomogeneous_X R i).sub (isHomogeneous_X R j)).totalDegree
    (sub_ne_zero.mpr ((X_injective (R := R)).ne h))

/-- Over a reduced semiring, the total degree of the `n`-th power of a polynomial is `n` times its
total degree. Over any commutative semiring, `MvPolynomial.totalDegree_pow` is the inequality. -/
theorem totalDegree_pow_of_isReduced {σ R : Type*} [CommSemiring R] [IsReduced R]
    (f : MvPolynomial σ R) (n : ℕ) : (f ^ n).totalDegree = n * f.totalDegree := by
  cases exists_wellFoundedGT σ
  simp [← degree_degLexDegree, MonomialOrder.degree_pow]

section NoZeroDivisors

variable {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- A divisor of a nonzero polynomial has no larger degree in any variable. -/
theorem degreeOf_le_of_dvd_of_isDomain (i : σ) {f g : MvPolynomial σ R} (h : f ∣ g) (hg : g ≠ 0) :
    f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨q, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  exact Nat.le_add_right _ _

/-- Associated multivariate polynomials over a semiring without zero divisors have the same total
degree, since they divide each other. -/
theorem _root_.Associated.totalDegree_eq {p q : MvPolynomial σ R} (h : Associated p q) :
    p.totalDegree = q.totalDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [associated_zero_iff.mp h.symm]
  · exact (totalDegree_le_of_dvd_of_isDomain h.dvd (h.ne_zero_iff.mp hp)).antisymm
      (totalDegree_le_of_dvd_of_isDomain h.symm.dvd hp)

/-- Over a semiring without zero divisors, the total degree of a product of nonzero polynomials
is the sum of their total degrees. -/
theorem totalDegree_multiset_prod_of_ne_zero {s : Multiset (MvPolynomial σ R)} (hs : 0 ∉ s) :
    s.prod.totalDegree = (s.map totalDegree).sum := by
  rcases subsingleton_or_nontrivial (MvPolynomial σ R) with _ | _
  · obtain rfl : s = 0 := Multiset.eq_zero_of_forall_notMem fun q hq ↦
      hs (by rwa [Subsingleton.elim q 0] at hq)
    simp
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    rw [Multiset.mem_cons, not_or] at hs
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      totalDegree_mul_of_isDomain (Ne.symm hs.1) (Multiset.prod_ne_zero hs.2), ih hs.2]

/-- Over a semiring without zero divisors, evaluating a univariate polynomial `h` at a multivariate
polynomial `f` multiplies the degrees. -/
theorem totalDegree_polynomial_aeval (f : MvPolynomial σ R) (h : Polynomial R) :
    (Polynomial.aeval f h).totalDegree = h.natDegree * f.totalDegree := by
  rcases Nat.eq_zero_or_pos h.natDegree with hh | hh
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hh]; simp
  rcases Nat.eq_zero_or_pos f.totalDegree with hf | hf
  · simpa [hf] using totalDegree_polynomial_aeval_le f h
  have hf₀ : f ≠ 0 := by rintro rfl; simp at hf
  have hh₀ : h ≠ 0 := by rintro rfl; simp at hh
  have : Nontrivial R := ⟨_, _, Polynomial.leadingCoeff_ne_zero.2 hh₀⟩
  have hlead : (Polynomial.aeval f (Polynomial.C h.leadingCoeff * Polynomial.X ^ h.natDegree)
      ).totalDegree = h.natDegree * f.totalDegree := by
    simp [totalDegree_mul_of_isDomain, totalDegree_pow_of_isReduced, hf₀, hh₀]
  have hlt : (Polynomial.aeval f h.eraseLead).totalDegree < (Polynomial.aeval f
      (Polynomial.C h.leadingCoeff * Polynomial.X ^ h.natDegree)).totalDegree := by
    rw [hlead]
    exact (totalDegree_polynomial_aeval_le f _).trans_lt <|
      Nat.mul_lt_mul_of_pos_right (h.eraseLead_natDegree_le.trans_lt (by omega)) hf
  conv_lhs => rw [← h.eraseLead_add_C_mul_X_pow, map_add]
  rw [totalDegree_add_eq_right_of_totalDegree_lt hlt, hlead]

/-- Over a semiring without zero divisors, multiplying a polynomial by a nonzero constant and adding
a constant does not change its total degree. -/
theorem totalDegree_C_mul_add_C (f : MvPolynomial σ R) {a : R} (ha : a ≠ 0) (b : R) :
    (C a * f + C b).totalDegree = f.totalDegree := by
  have h := totalDegree_polynomial_aeval f (Polynomial.C a * Polynomial.X + Polynomial.C b)
  simpa [Polynomial.natDegree_linear ha] using h

/-- The total degree of a class of associated polynomials, that is, of any representative. -/
noncomputable def _root_.Associates.totalDegree : Associates (MvPolynomial σ R) → ℕ :=
  Quotient.lift MvPolynomial.totalDegree fun _ _ h ↦ h.totalDegree_eq

/-- The total degree of the class of `p` is the total degree of `p`. -/
@[simp]
theorem _root_.Associates.totalDegree_mk (p : MvPolynomial σ R) :
    (Associates.mk p).totalDegree = p.totalDegree :=
  (rfl)

end NoZeroDivisors
/-- A product of `#s` polynomials `X (f i) - C (a i)` has total degree at most `#s`. -/
theorem totalDegree_prod_X_sub_C_le {σ κ R : Type*} [CommRing R] (s : Finset κ) (a : κ → R)
    (f : κ → σ) : (∏ i ∈ s, (X (f i) - C (a i))).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i _ ↦
    (totalDegree_sub_C_le _ _).trans (TauCeti.totalDegree_X_le (f i))

/-- The coefficient of the monomial `∏ i ∈ s, X (f i)` in `∏ i ∈ s, (X (f i) - C (a i))` is `1`. -/
theorem coeff_sum_single_prod_X_sub_C {σ κ R : Type*} [CommRing R] (s : Finset κ) (a : κ → R)
    (f : κ → σ) :
    (∏ i ∈ s, (X (f i) - C (a i))).coeff (∑ i ∈ s, Finsupp.single (f i) 1) = 1 := by
  classical
  nontriviality R
  -- Any monomial order gives the result; take the lexicographic order of a well-order of `σ`.
  let : LinearOrder σ := linearOrderOfSTO (Function.swap WellOrderingRel)
  have : WellFoundedGT σ := (WellOrderingRel.isWellOrder (α := σ)).wf.mono fun _ _ h ↦ h
  let m : MonomialOrder σ := MonomialOrder.lex
  have h := m.coeff_prod_sum_degree (fun i ↦ X (f i) - C (a i)) s
  rwa [Finset.sum_congr rfl fun i _ ↦ m.degree_X_sub_C (f i) (a i),
    Finset.prod_congr rfl fun i _ ↦ (m.monic_X_sub_C (f i) (a i)).leadingCoeff_eq_one,
    Finset.prod_const_one] at h

end MvPolynomial
