/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Abel
import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# Finite sums and products of polynomials

If each factor `f i` of a finite product has degree at most `n i`, then the product has degree at
most `∑ i, n i`, and its coefficient in that degree is the product of the coefficients of the
factors in the degrees `n i`. Mathlib proves this for a uniform bound `n`
(`Polynomial.coeff_prod_of_natDegree_le`) and for two factors
(`Polynomial.coeff_mul_add_eq_of_natDegree_le`); here the bounds may vary with the factor. This is
what is needed to read off the top coefficient of a determinant whose columns have different
degree bounds.

Without degree bounds, the coefficient of `Xⁿ` in a finite product is the sum, over the ways of
writing `n` as a sum of degrees `l i` indexed by the factors (`Finset.finsuppAntidiag`), of the
products of the coefficients `(f i).coeff (l i)` (`Polynomial.coeff_prod`), as for power series
(`PowerSeries.coeff_prod`). In particular, the coefficient of `X` is the sum over the factors of
their coefficient of `X` times the constant coefficients of the others
(`Polynomial.coeff_one_prod`).

A product of monomials over a list is the monomial of the summed degrees and the ordered product
of the coefficients.

The coefficient of `Xⁿ` in a sum `∑ e ∈ u, X ^ e` of pairwise distinct monomials is `1` if
`n ∈ u` and `0` otherwise (`Polynomial.coeff_sum_X_pow`).

This file also groups products of linear factors according to their constant terms, records
that a sum `∑ j ∈ range N, C (c j) * X ^ (N - j)` has no constant term, reindexes
`∑ i ∈ Icc 1 n, C (c i) * X ^ (n - i)` by the exponent (`Polynomial.sum_Icc_C_mul_X_pow_sub`),
shows that `∑ j ∈ range n, C (d j) * X ^ j` has degree below `n`
(`Polynomial.degree_sum_C_mul_X_pow_lt`), so that `Xⁿ` minus it is monic of degree `n`
(`Polynomial.monic_X_pow_sub_sum`, `Polynomial.natDegree_X_pow_sub_sum`), bounds by `n` the degree
of the polynomial `∑_{i ≤ n} fᵢ Xⁱ` with coefficient vector `f : Fin (n + 1) → R`
(`Polynomial.natDegree_sum_fin_monomial_le`), and computes the top coefficient and the degree
of geometric sums of mixed powers of two polynomials of equal degree and equal leading coefficient
(`Polynomial.coeff_geom_sum₂_mul_natDegree`, `Polynomial.natDegree_geom_sum₂`).

The product of a list of monic polynomials is monic, of degree the sum of the degrees
(`Polynomial.monic_prod_map`, `Polynomial.natDegree_prod_map`).

A product of linear factors `X + C x` over a multiset `m` has degree at most the cardinality of
`m` (`Polynomial.natDegree_multiset_prod_X_add_C_le`).

A finite product of powers `(X - a i) ^ m i` of linear factors is monic of degree `∑ i, m i`, and
a power of a linear factor splits off a product of linear factors over a multiset in which its
root occurs often enough, and `∏_{a ∈ D} (X - a)` evaluates to `∏_{a ∈ D} (z - a)`. Moving the
points of `D` by `-a` or multiplying them by `u` translates or scales this product
(`Polynomial.multiset_prod_X_sub_C_map_sub`, `Polynomial.multiset_prod_X_sub_C_map_mul_comp`).
Without zero divisors, a nonzero constant multiple of `∏_{i ∈ s} (X - r i)` has exactly the
roots `r i` with `i ∈ s` (`TauCeti.isRoot_C_mul_prod_X_sub_C_iff`). Over any commutative ring,
every `a ∈ s` is a root of `∏_{a ∈ s} (X - a)`, and a ring homomorphism maps this product to the
product over the images (`Polynomial.map_multiset_prod_X_sub_C`). If a group acts on a
commutative ring by ring maps, an element `g` sends the product over a finite set `s` to the product
over `g • s` (`Finset.map_prod_X_sub_C_smul`). Along a homomorphism `f` into a
domain, every root has the image of some `a ∈ s`
(`Polynomial.exists_mem_map_eq_of_isRoot_multiset_prod_X_sub_C`).

It also records that the image of a finite product of polynomials under a ring homomorphism into a
ring without zero divisors has degree the sum of the factors' degrees when each factor's image is
nonzero.

Finally, `Polynomial.exists_eval_div_eq_sum_mul_div` clears common denominators in finite linear
combinations of rational functions `p i / q i`, and
`TauCeti.sum_range_monomial_add_monomial_eq_of_eq_add` turns coefficient relations
`cᵢ = bᵢ + qᵢ + qᵢ₋₁` into the polynomial identity
`∑ᵢ₌₀ⁿ cᵢ Xⁱ + qₙ Xⁿ⁺¹ = ∑ᵢ₌₀ⁿ bᵢ Xⁱ + (1 + X) ∑ᵢ₌₀ⁿ qᵢ Xⁱ`, the shape of the Morse polynomial
identity.
-/

public section

namespace Polynomial

open Finset

section Semiring

variable {R : Type*} [Semiring R]

/-- The polynomial `∑ j ∈ range N, C (c j) * X ^ (N - j)` has no constant term. -/
theorem coeff_zero_sum_C_mul_X_pow_sub (c : ℕ → R) (N : ℕ) :
    (∑ j ∈ range N, C (c j) * X ^ (N - j)).coeff 0 = 0 := by
  rw [finsetSum_coeff]
  refine sum_eq_zero fun j hj ↦ ?_
  rw [coeff_C_mul_X_pow, ite_eq_right_iff]
  have := mem_range.1 hj
  omega

/-- A product of monomials over a list is the monomial of the summed degrees and the product
of the coefficients, in the same order. -/
theorem list_prod_map_monomial {α : Type*} (l : List α) (e : α → ℕ) (a : α → R) :
    (l.map fun i ↦ monomial (e i) (a i)).prod = monomial (l.map e).sum (l.map a).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, monomial_mul_monomial]

/-- The polynomial `∑_{i ≤ n} fᵢ Xⁱ` with coefficient vector `f : Fin (n + 1) → R` has degree at
most `n`. -/
theorem natDegree_sum_fin_monomial_le {n : ℕ} (f : Fin (n + 1) → R) :
    (∑ i : Fin (n + 1), monomial i (f i)).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)

/-- The polynomial `d₀ + d₁X + ⋯ + dₙ₋₁Xⁿ⁻¹` has degree less than `n`. -/
theorem degree_sum_C_mul_X_pow_lt (d : ℕ → R) (n : ℕ) :
    (∑ j ∈ range n, C (d j) * X ^ j).degree < (n : WithBot ℕ) := by
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j ↦ C (d j) * X ^ j), degree_sum_fin_lt]

/-- Reindexing `c₁Xⁿ⁻¹ + c₂Xⁿ⁻² + ⋯ + cₙ` by the exponent. -/
theorem sum_Icc_C_mul_X_pow_sub (c : ℕ → R) (n : ℕ) :
    ∑ i ∈ Icc 1 n, C (c i) * X ^ (n - i) = ∑ j ∈ range n, C (c (n - j)) * X ^ j := by
  refine sum_nbij' (n - ·) (n - ·) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    (fun j hj ↦ ?_) fun i hi ↦ ?_ <;>
    simp only [mem_Icc, mem_range] at *
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.sub_sub_self hi.2]

/-- The coefficient of `X ^ n` in `∑ e ∈ u, X ^ e` is `1` if `n ∈ u` and `0` otherwise. -/
theorem coeff_sum_X_pow (u : Finset ℕ) (n : ℕ) :
    (∑ e ∈ u, (X : R[X]) ^ e).coeff n = if n ∈ u then 1 else 0 := by
  simp only [finsetSum_coeff, coeff_X_pow, sum_ite_eq]

end Semiring

section MapProd

variable {ι R S : Type*} [CommSemiring R] [CommSemiring S] [NoZeroDivisors S] (f : R →+* S)

/-- Over a ring without zero divisors, the degree of the image of a finite product of polynomials
is the sum of the degrees of the images of the factors, when each image is nonzero. -/
theorem natDegree_map_prod (s : Finset ι) (P : ι → R[X]) (h : ∀ k ∈ s, (P k).map f ≠ 0) :
    ((∏ k ∈ s, P k).map f).natDegree = ∑ k ∈ s, ((P k).map f).natDegree := by
  rw [Polynomial.map_prod]
  exact natDegree_prod _ _ h

end MapProd

section ProdXSubCPow

variable {ι R : Type*} [CommRing R]

/-- A finite product of powers `(X - a i) ^ m i` of linear factors is monic. -/
theorem monic_prod_X_sub_C_pow (s : Finset ι) (a : ι → R) (m : ι → ℕ) :
    (∏ i ∈ s, (X - C (a i)) ^ m i).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (a i)).pow (m i)

/-- A finite product of powers `(X - a i) ^ m i` of linear factors has degree `∑ i, m i`. -/
@[simp]
theorem natDegree_prod_X_sub_C_pow [Nontrivial R] (s : Finset ι) (a : ι → R) (m : ι → ℕ) :
    (∏ i ∈ s, (X - C (a i)) ^ m i).natDegree = ∑ i ∈ s, m i := by
  rw [natDegree_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (a i)).pow (m i)]
  simp [(monic_X_sub_C _).natDegree_pow]

/-- If `a` occurs at least `n` times in the multiset `D`, then `n` copies of the linear factor
`X - a` split off the product `∏_{b ∈ D} (X - b)`, leaving the product over `D` with `n` copies
of `a` removed. -/
theorem multiset_prod_X_sub_C_eq_pow_mul [DecidableEq R] {D : Multiset R} {a : R} {n : ℕ}
    (hn : n ≤ D.count a) :
    (D.map fun b ↦ X - C b).prod =
      (X - C a) ^ n * ((D - Multiset.replicate n a).map fun b ↦ X - C b).prod := by
  conv_lhs => rw [← add_tsub_cancel_of_le (Multiset.le_count_iff_replicate_le.1 hn)]
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]

/-- The product `∏_{a ∈ D} (X - a)` evaluates at `z` to `∏_{a ∈ D} (z - a)`. -/
@[simp]
theorem eval_multiset_prod_X_sub_C (D : Multiset R) (z : R) :
    (D.map fun a ↦ X - C a).prod.eval z = (D.map fun a ↦ z - a).prod := by
  simp [eval_multiset_prod, Multiset.map_map]

/-- The image of a product of linear factors under a ring homomorphism is the product of the linear
factors at the images. -/
theorem map_multiset_prod_X_sub_C {S : Type*} [CommRing S] (f : R →+* S) (s : Multiset R) :
    ((s.map fun a ↦ X - C a).prod).map f = ((s.map f).map fun a ↦ X - C a).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp)

open scoped Pointwise in
-- Not `@[simp]`: `Polynomial.map_prod` rewrites the left side first.
/-- Acting on the coefficients of a product of linear factors sends its roots to their
translates under the same group element. -/
theorem _root_.Finset.map_prod_X_sub_C_smul {G L : Type*} [Group G] [CommRing L]
    [MulSemiringAction G L] [DecidableEq L] (s : Finset L) (g : G) :
    (∏ y ∈ s, (X - C y)).map (MulSemiringAction.toRingHom G L g) =
      ∏ y ∈ g • s, (X - C y) := by
  rw [Finset.smul_finset_def, Finset.prod_image fun x _ y _ h ↦ MulAction.injective g h,
    Polynomial.map_prod]
  simp

/-- Every element of `s` is a root of `∏_{a ∈ s} (X - a)`, over any commutative ring. -/
theorem isRoot_multiset_prod_X_sub_C_of_mem {s : Multiset R} {b : R} (hb : b ∈ s) :
    ((s.map fun a ↦ X - C a).prod).IsRoot b :=
  dvd_iff_isRoot.1 (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hb))

section Map

variable {K : Type*} [CommRing K] [IsDomain K] (f : R →+* K)

/-- **Images of roots.** If `f` maps into a domain, then a root of
`∏_{a ∈ s} (X - a)` has the same image under `f` as some element of `s`. -/
theorem exists_mem_map_eq_of_isRoot_multiset_prod_X_sub_C {s : Multiset R}
    {b : R} (hb : ((s.map fun a ↦ X - C a).prod).IsRoot b) : ∃ a ∈ s, f b = f a := by
  have h := congrArg f hb.eq_zero
  rw [eval_multiset_prod_X_sub_C, map_zero, map_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.map_map] at h
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 h
  exact ⟨a, ha, sub_eq_zero.1 (by simpa using h0)⟩

end Map

/-- Moving the points of `s` by `-a` translates the product `∏_{b ∈ s} (X - b)`: the product over
the moved points is the Taylor shift `P(X + a)` of the original product `P`. -/
theorem multiset_prod_X_sub_C_map_sub (s : Multiset R) (a : R) :
    ((s.map (· - a)).map fun b ↦ X - C b).prod = taylor a (s.map fun b ↦ X - C b).prod := by
  rw [taylor_apply, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun b _ ↦ ?_)
  simp only [Function.comp_apply, sub_comp, X_comp, C_comp, C_sub]
  ring

/-- Multiplying the points of `s` by `u` scales the product `P = ∏_{b ∈ s} (X - b)`: the product
`P_u` over the moved points satisfies `P_u(u X) = uᵐ P(X)`, where `m` is the cardinality of `s`. -/
theorem multiset_prod_X_sub_C_map_mul_comp (s : Multiset R) (u : R) :
    ((s.map (u * ·)).map fun b ↦ X - C b).prod.comp (C u * X) =
      C (u ^ Multiset.card s) * (s.map fun b ↦ X - C b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_comp, Multiset.card_cons, pow_succ, ih,
      sub_comp, X_comp, C_comp, C_mul]
    ring

end ProdXSubCPow

section XPowSubSum

variable {R : Type*} [Ring R]

/-- The polynomial `Xⁿ - d₀ - d₁X - ⋯ - dₙ₋₁Xⁿ⁻¹` is monic. -/
theorem monic_X_pow_sub_sum (d : ℕ → R) (n : ℕ) :
    (X ^ n - ∑ j ∈ range n, C (d j) * X ^ j).Monic :=
  monic_X_pow_sub (degree_sum_C_mul_X_pow_lt d n)

/-- The polynomial `Xⁿ - d₀ - d₁X - ⋯ - dₙ₋₁Xⁿ⁻¹` has degree `n`. -/
theorem natDegree_X_pow_sub_sum [Nontrivial R] (d : ℕ → R) (n : ℕ) :
    (X ^ n - ∑ j ∈ range n, C (d j) * X ^ j).natDegree = n := by
  refine natDegree_eq_of_degree_eq_some ?_
  rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_C_mul_X_pow_lt d n

end XPowSubSum

section MonicListProd

variable {ι R : Type*} [Semiring R] {F : ι → R[X]} {d : ι → ℕ}

/-- The product of the image of a list under `F` is monic when every `F b`, `b ∈ L`, is. -/
theorem monic_prod_map {L : List ι} (hF : ∀ b ∈ L, (F b).Monic) : (L.map F).prod.Monic := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.map_cons, List.prod_cons]
    exact (hF b (by simp)).mul (ih fun c hc ↦ hF c (by simp [hc]))

/-- The product of the image of a list under `F` has degree the sum of the degrees `d b` when every
`F b`, `b ∈ L`, is monic of degree `d b`. -/
theorem natDegree_prod_map {L : List ι} (hF : ∀ b ∈ L, (F b).Monic)
    (hd : ∀ b ∈ L, (F b).natDegree = d b) : (L.map F).prod.natDegree = (L.map d).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hL : ∀ c ∈ L, (F c).Monic := fun c hc ↦ hF c (by simp [hc])
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
      (hF b (by simp)).natDegree_mul (monic_prod_map hL), hd b (by simp),
      ih hL fun c hc ↦ hd c (by simp [hc])]

end MonicListProd

variable {ι R : Type*} [CommSemiring R]

/-- If each factor `f i` has degree at most `n i`, the coefficient of the product in degree
`∑ i ∈ s, n i` is the product of the coefficients of the factors in the degrees `n i`. -/
theorem coeff_prod_sum_eq_of_natDegree_le (s : Finset ι) (f : ι → R[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (f i).natDegree ≤ n i := fun i hi ↦ h i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a (mem_insert_self a s))
        ((natDegree_prod_le (s := s) (f := f)).trans (sum_le_sum hs)), ih hs]

/-- The coefficient of `Xⁿ` in a finite product of polynomials is the sum, over the ways of
writing `n` as a sum of degrees `l i` indexed by the factors, of the products of the coefficients
`(f i).coeff (l i)`. -/
theorem coeff_prod [DecidableEq ι] (f : ι → R[X]) (n : ℕ) (s : Finset ι) :
    (∏ i ∈ s, f i).coeff n = ∑ l ∈ s.finsuppAntidiag n, ∏ i ∈ s, (f i).coeff (l i) := by
  -- Read the product as a power series, where `PowerSeries.coeff_prod` computes the coefficient.
  rw [← coeff_coe, ← coeToPowerSeries.ringHom_apply, map_prod, PowerSeries.coeff_prod]
  simp only [coeToPowerSeries.ringHom_apply, coeff_coe]

/-- The coefficient of `X` in a finite product of polynomials is the sum over `i ∈ s` of the
coefficient of `X` in `f i` times the constant coefficients of the other factors. -/
theorem coeff_one_prod [DecidableEq ι] (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 * ∏ j ∈ s.erase i, (f j).coeff 0 := by
  -- Read the product as a power series, where `PowerSeries.coeff_one_prod` computes it.
  rw [← coeff_coe, ← coeToPowerSeries.ringHom_apply, map_prod, PowerSeries.coeff_one_prod]
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- A product of linear factors `X + C x` over a multiset `m` has degree at most the cardinality
of `m`. -/
theorem natDegree_multiset_prod_X_add_C_le (m : Multiset R) :
    (m.map fun x ↦ X + C x).prod.natDegree ≤ m.card := by
  refine (natDegree_multiset_prod_le _).trans <|
    (Multiset.sum_le_card_nsmul _ 1 fun n hn ↦ ?_).trans (by simp)
  obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hn
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hf
  rw [natDegree_add_C]
  exact natDegree_X_le

section ProductGrouping

variable [DecidableEq R] (s : Finset ι)

/-- The product of the linear factors over `s` whose constant term equals `a` is the
corresponding power of `X + C a`. -/
theorem pow_card_filter_eq_prod_X_add_C (f : ι → R) (a : R) :
    (X + C a) ^ #{i ∈ s | f i = a} = ∏ i ∈ s with f i = a, (X + C (f i)) :=
  (prod_eq_pow_card fun i hi ↦ by rw [(mem_filter.1 hi).2]).symm

/-- Group a product of linear factors over `s` according to whether their constant term equals
`a`. -/
theorem prod_X_add_C_eq_pow_card_filter_mul_prod_filter_ne (f : ι → R) (a : R) :
    ∏ i ∈ s, (X + C (f i)) =
      (X + C a) ^ #{i ∈ s | f i = a} * ∏ i ∈ s with f i ≠ a, (X + C (f i)) := by
  rw [pow_card_filter_eq_prod_X_add_C, prod_filter_mul_prod_filter_not]

end ProductGrouping

section GeomSum

variable {S : Type*} [Semiring S] {p q : S[X]}

/-- The geometric sum of mixed powers of two polynomials `p` and `q` with `deg q ≤ deg p = g` has
degree at most `(n - 1) g`. -/
theorem natDegree_geom_sum₂_le (hdeg : q.natDegree ≤ p.natDegree) (n : ℕ) :
    (∑ i ∈ range n, p ^ i * q ^ (n - 1 - i)).natDegree ≤ (n - 1) * p.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    refine (natDegree_mul_le_of_le natDegree_pow_le (natDegree_pow_le_of_le _ hdeg)).trans ?_
    rw [← add_mul]
    have := mem_range.mp hi
    gcongr
    omega

/-- The geometric sum of mixed powers of two polynomials of equal degree `g` and equal leading
coefficient `a` has coefficient `n * a ^ (n - 1)` in degree `(n - 1) g`, since each of its `n`
terms has coefficient `a ^ (n - 1)` there. -/
theorem coeff_geom_sum₂_mul_natDegree (hdeg : p.natDegree = q.natDegree)
    (hlc : p.leadingCoeff = q.leadingCoeff) (n : ℕ) :
    (∑ i ∈ range n, p ^ i * q ^ (n - 1 - i)).coeff ((n - 1) * p.natDegree) =
      n * p.leadingCoeff ^ (n - 1) := by
  rw [finsetSum_coeff, sum_congr rfl fun i hi ↦ ?_, sum_const, card_range, nsmul_eq_mul]
  have hi' : i + (n - 1 - i) = n - 1 := by
    have := mem_range.mp hi
    omega
  rw [← hi', add_mul, Nat.add_sub_cancel_left, coeff_mul_add_eq_of_natDegree_le natDegree_pow_le
    (natDegree_pow_le_of_le _ hdeg.ge), coeff_pow_mul_natDegree, hdeg, coeff_pow_mul_natDegree,
    ← hlc, ← pow_add]

/-- The geometric sum of mixed powers of two polynomials of equal degree `g` and equal leading
coefficient `a` has the expected degree `(n - 1) g` when `n * a ^ (n - 1) ≠ 0`. -/
theorem natDegree_geom_sum₂ (hdeg : p.natDegree = q.natDegree)
    (hlc : p.leadingCoeff = q.leadingCoeff) {n : ℕ} (hn : (n * p.leadingCoeff ^ (n - 1) : S) ≠ 0) :
    (∑ i ∈ range n, p ^ i * q ^ (n - 1 - i)).natDegree = (n - 1) * p.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_geom_sum₂_le hdeg.ge n)
    (by rwa [coeff_geom_sum₂_mul_natDegree hdeg hlc])

end GeomSum

/-- **Common denominator for a finite linear combination of polynomial fractions.** Given finite
families `a : ι → K` and `p q : ι → K[X]` over a semifield `K` with `q i ≠ 0` on `s : Finset ι`,
there exist `P Q : K[X]` with `Q ≠ 0`, every root of `Q` a root of some `q i` (`i ∈ s`), and
`P.eval z / Q.eval z = ∑ i ∈ s, a i * ((p i).eval z / (q i).eval z)` at every `z` where no
`q i` (`i ∈ s`) vanishes. -/
theorem exists_eval_div_eq_sum_mul_div {ι K : Type*} [Semifield K] (s : Finset ι)
    (a : ι → K) (p q : ι → K[X]) (hq : ∀ i ∈ s, q i ≠ 0) :
    ∃ P Q : K[X], Q ≠ 0 ∧ (∀ z, Q.eval z = 0 → ∃ i ∈ s, (q i).eval z = 0) ∧
      ∀ z, (∀ i ∈ s, (q i).eval z ≠ 0) →
        P.eval z / Q.eval z = ∑ i ∈ s, a i * ((p i).eval z / (q i).eval z) := by
  classical
  refine ⟨∑ i ∈ s, C (a i) * p i * ∏ j ∈ s.erase i, q j, ∏ j ∈ s, q j,
    Finset.prod_ne_zero_iff.mpr hq, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simpa only [eval_prod, Finset.prod_eq_zero_iff] using hz
  · rw [eval_finsetSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have herase : ∏ j ∈ s.erase i, (q j).eval z ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hz j (Finset.mem_of_mem_erase hj)
    rw [← Finset.mul_prod_erase s q hi]
    simp only [eval_mul, eval_C, eval_prod]
    rw [mul_div_mul_right _ _ herase, mul_div_assoc]

end Polynomial

namespace TauCeti

open Polynomial

/-- A nonzero constant multiple of a product of linear factors over a ring without zero divisors
vanishes exactly at the `r i` with `i ∈ s`. -/
@[simp↓]
theorem isRoot_C_mul_prod_X_sub_C_iff {R ι : Type*} [CommRing R] [NoZeroDivisors R] {l : R}
    (hl : l ≠ 0) (s : Finset ι) (r : ι → R) (z : R) :
    (C l * ∏ i ∈ s, (X - C (r i))).IsRoot z ↔ ∃ i ∈ s, r i = z := by
  have : Nontrivial R := ⟨⟨l, 0, hl⟩⟩
  have := NoZeroDivisors.to_isDomain R
  rw [root_mul, iff_false_intro (not_isRoot_C _ z hl), false_or, isRoot_prod]
  simp only [root_X_sub_C]

/-- **The polynomial form of `cᵢ = bᵢ + qᵢ + qᵢ₋₁`.**  If `c₀ = b₀ + q₀` and
`cᵢ₊₁ = bᵢ₊₁ + qᵢ₊₁ + qᵢ` for `i < n`, then
`∑ᵢ₌₀ⁿ cᵢ Xⁱ + qₙ Xⁿ⁺¹ = ∑ᵢ₌₀ⁿ bᵢ Xⁱ + (1 + X) ∑ᵢ₌₀ⁿ qᵢ Xⁱ`. -/
theorem sum_range_monomial_add_monomial_eq_of_eq_add {R : Type*} [Semiring R]
    {b c q : ℕ → R} {n : ℕ} (h₀ : c 0 = b 0 + q 0)
    (hsucc : ∀ i < n, c (i + 1) = b (i + 1) + q (i + 1) + q i) :
    ∑ i ∈ Finset.range (n + 1), monomial i (c i) + monomial (n + 1) (q n) =
      ∑ i ∈ Finset.range (n + 1), monomial i (b i) +
        (1 + X) * ∑ i ∈ Finset.range (n + 1), monomial i (q i) := by
  -- Multiplying by `1 + X` shifts a copy of `∑ᵢ qᵢ Xⁱ` up by one degree.
  rw [add_mul, one_mul, Finset.mul_sum]
  simp only [X_mul_monomial]
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, h₀, map_add]
    abel
  | succ n ih =>
    have ih := ih fun i hi ↦ hsucc i (hi.trans n.lt_succ_self)
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ (fun i ↦ monomial (i + 1) (q i)) (n + 1), hsucc n n.lt_succ_self]
    simp only [map_add]
    -- Split off the left side of the identity in degree `n` and substitute it.
    calc _ = (∑ i ∈ Finset.range (n + 1), monomial i (c i) + monomial (n + 1) (q n)) +
          monomial (n + 1) (b (n + 1)) + monomial (n + 1) (q (n + 1)) +
          monomial (n + 1 + 1) (q (n + 1)) := by abel
      _ = _ := by rw [ih]; abel

end TauCeti
