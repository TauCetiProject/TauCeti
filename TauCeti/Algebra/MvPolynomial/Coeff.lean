/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import TauCeti.Algebra.Module.Submodule.Lattice
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Coefficients of multivariate polynomials

The coefficients of a power sum `∑ g ∈ s, (∑ i, a g i • X i) ^ n` of linear forms are multinomial
multiples of the power sums `∑ g ∈ s, ∏ i, a g i ^ e i`.

If some combination `∑ i ∈ s, p.coeff (m i) * c i` of coefficients of a multivariate polynomial
`p` equals `1`, then scalar multiplication on `p` is faithful: `r ↦ r • p` is injective, since
taking the same combination of the coefficients of `r • p` recovers `r`. In particular
`r • p = 0` if and only if `r = 0`. This holds in every commutative semiring, including rings with
torsion, where `p` having a nonzero coefficient would not be enough.

The coefficient of a single variable `Xᵢ` in a product obeys the Leibniz rule at `0`, as for the
linear coefficient of a univariate power series (`PowerSeries.coeff_one_mul`).

A linear operator that acts diagonally on the monomials, `X ^ m ↦ w m • X ^ m`, acts on the
coefficients by the same scalars.

For a finite sum of monomials with distinct exponents, the coefficient at each occurring exponent
equals the corresponding summand (`MvPolynomial.coeff_sum_monomial_of_injOn`).

In a sum of squares `∑ i ∈ s, q i ^ 2`, the monomial `x^γ` arises only from pairs of exponents of
the same `q i` adding up to `γ`. So its coefficient is `0` when there is no such pair, and it is
`∑ i ∈ s, (q i).coeff β ^ 2` when `γ = β + β` and `(β, β)` is the only such pair.

Every integer multivariate polynomial is the difference of two multivariate polynomials with
natural-number coefficients (`MvPolynomial.exists_map_nat_sub_map_nat_eq`).

A polynomial has all its coefficients in an additive subgroup `A` exactly when it lies in
`MvPolynomial.coeffsIn` for `A` viewed as a `ℤ`-submodule
(`MvPolynomial.mem_coeffsIn_toIntSubmodule_iff`).

## Main results

* `MvPolynomial.eq_zero_of_add_self_eq_zero`: a polynomial is zero if adding it to itself is
  zero and multiplication by `2` kills only the zero coefficient.
* `MvPolynomial.coeff_sum_linearCombination_X_pow_of_fintype`: the coefficients of a power sum of
  linear forms.
* `MvPolynomial.coeff_sum_X_pow_eq_ite`: the coefficients of a power of the sum of the variables
  are the multinomial coefficients.
* `MvPolynomial.coeff_sum_X_pow_mul_prod_X_pow_mul_prod_factorial`: the factorial-scaled
  coefficient of a power of the sum of the variables times a monomial.
* `MvPolynomial.smul_left_injective_of_sum_coeff_mul_eq_one`: if a combination of the
  coefficients of `p` is `1`, then `r ↦ r • p` is injective.
* `MvPolynomial.smul_eq_zero_iff_left_of_sum_coeff_mul_eq_one`: under the same hypothesis,
  `r • p = 0 ↔ r = 0`.
* `MvPolynomial.coeff_single_one_mul`: the coefficient of `Xᵢ` in `p * q` is
  `pᵢ q(0) + p(0) qᵢ`.
* `MvPolynomial.coeff_single_mul_X_pow`: the coefficient of `Xᵢ ^ k` in `p * Xᵢ ^ n` is that of
  `Xᵢ ^ (k - n)` in `p` when `n ≤ k`, and `0` otherwise.
* `MvPolynomial.coeff_apply_eq_mul_of_apply_monomial`: an operator multiplying each monomial
  `X ^ m` by `w m` multiplies the coefficient of `X ^ m` by `w m`.
* `MvPolynomial.coeff_sum_monomial_of_injOn`:
  `(∑ i ∈ s, monomial (a i) (w i)).coeff (a j) = w j` when `a` is injective on `s` and `j ∈ s`.
* `MvPolynomial.coeff_sum_sq_of_forall_add_eq`: the coefficient of `x^(β + β)` in a sum of
  squares, when `β + β` is the sum of no other pair of exponents of the same summand.
* `MvPolynomial.coeff_sum_sq_eq_zero_of_forall_add_ne`: the coefficient of `x^γ` in a sum of
  squares is `0` when `γ` is the sum of no pair of exponents of the same summand.
* `MvPolynomial.exists_map_nat_sub_map_nat_eq`: every integer multivariate polynomial is the
  difference of two multivariate polynomials with natural-number coefficients.
* `MvPolynomial.mem_coeffsIn_toIntSubmodule_iff`: `p ∈ coeffsIn σ A.toIntSubmodule` exactly
  when every coefficient of `p` lies in the additive subgroup `A`.
* `AddSubgroup.mem_of_forall_coeff_sum_smul_map_intCast_mem`: if a finite family of integer
  polynomials admits finite integer dual functionals on monomial coefficients, then any additive
  subgroup containing all coefficients of an `R`-linear combination contains every scalar.
-/

public section

namespace MvPolynomial

section

variable {σ : Type*}

/-- Every integer multivariate polynomial is the difference of two multivariate polynomials with
natural-number coefficients. -/
theorem exists_map_nat_sub_map_nat_eq (f : MvPolynomial σ ℤ) :
    ∃ p q : MvPolynomial σ ℕ,
      MvPolynomial.map (Nat.castRingHom ℤ) p - MvPolynomial.map (Nat.castRingHom ℤ) q = f := by
  refine ⟨AddMonoidAlgebra.ofCoeff (f.coeff.mapRange Int.toNat rfl),
    AddMonoidAlgebra.ofCoeff (f.coeff.mapRange (fun z => (-z).toNat) rfl), ?_⟩
  ext m
  rw [AddMonoidAlgebra.coeff_sub_apply, coeff_map, coeff_map]
  exact Int.toNat_sub_toNat_neg (f.coeff m)

/-- A polynomial lies in `MvPolynomial.coeffsIn` for an additive subgroup `A` viewed as a
`ℤ`-submodule exactly when all of its coefficients lie in `A`. -/
@[simp]
theorem mem_coeffsIn_toIntSubmodule_iff {R : Type*} [CommRing R] {A : AddSubgroup R}
    {p : MvPolynomial σ R} : p ∈ coeffsIn σ A.toIntSubmodule ↔ ∀ m, p.coeff m ∈ A :=
  mem_coeffsIn.trans <| forall_congr' fun _ ↦ AddSubgroup.mem_toIntSubmodule _ _

end

variable {R σ ι : Type*} [CommSemiring R] {p : MvPolynomial σ R}

/-- A polynomial is zero if adding it to itself is zero and multiplication by `2` kills only
the zero coefficient. -/
theorem eq_zero_of_add_self_eq_zero (p : MvPolynomial σ R)
    (h2 : ∀ r : R, 2 * r = 0 → r = 0) (h : p + p = 0) : p = 0 := by
  ext m
  apply h2
  simpa [two_mul] using congrArg (fun q : MvPolynomial σ R ↦ q.coeff m) h

/-- If some combination `∑ i ∈ s, p.coeff (m i) * c i` of coefficients of `p` is `1`, then
`r ↦ r • p` is injective: the same combination of the coefficients of `r • p` is `r`. -/
theorem smul_left_injective_of_sum_coeff_mul_eq_one (s : Finset ι) (m : ι → σ →₀ ℕ) (c : ι → R)
    (hc : ∑ i ∈ s, p.coeff (m i) * c i = 1) : Function.Injective fun r : R => r • p :=
  Function.LeftInverse.injective (g := fun q => ∑ i ∈ s, q.coeff (m i) * c i) fun r => by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc,
      mul_one]

/-- If some combination `∑ i ∈ s, p.coeff (m i) * c i` of coefficients of `p` is `1`, then
`r • p = 0` if and only if `r = 0`. -/
theorem smul_eq_zero_iff_left_of_sum_coeff_mul_eq_one (s : Finset ι) (m : ι → σ →₀ ℕ)
    (c : ι → R) (hc : ∑ i ∈ s, p.coeff (m i) * c i = 1) {r : R} : r • p = 0 ↔ r = 0 :=
  (smul_left_injective_of_sum_coeff_mul_eq_one s m c hc).eq_iff' (zero_smul R p)

/-- **Coefficients of power sums of linear forms.** The coefficient of `X ^ e` in
`∑ g ∈ s, (∑ i, a g i • X i) ^ n` is `multinomial e * ∑ g ∈ s, ∏ i, a g i ^ e i` if `e` has total
degree `n`, and zero otherwise. -/
theorem coeff_sum_linearCombination_X_pow_of_fintype [Fintype σ] (s : Finset ι) (a : ι → σ → R)
    (e : σ →₀ ℕ) (n : ℕ) :
    (∑ g ∈ s, (∑ i, a g i • X i : MvPolynomial σ R) ^ n).coeff e =
      if e.sum (fun _ m ↦ m) = n then e.multinomial * ∑ g ∈ s, e.prod (fun i m ↦ a g i ^ m)
      else 0 := by
  simp only [coeff_sum, coeff_linearCombination_X_pow_of_fintype]
  split_ifs <;> simp [Finset.mul_sum]

open Finset in
/-- In a sum of monomials with coefficient one, the coefficient at `δ` counts the indices
whose exponent vector is `δ`. -/
theorem _root_.Finset.coeff_sum_prod_X_pow_eq_card_filter [Fintype σ]
    (s : Finset ι) (f : ι → σ → ℕ) (δ : σ →₀ ℕ) :
    (∑ i ∈ s, ∏ v, (X v : MvPolynomial σ R) ^ f i v).coeff δ =
      #{i ∈ s | f i = ⇑δ} := by
  simp only [coeff_sum, coeff_prod_univ_X_pow, ← funext_iff, sum_boole]

/-- The coefficient of `X ^ α` in `(∑ i, X i) ^ n` is the multinomial coefficient of `α` if `α`
has total degree `n`, and zero otherwise. -/
theorem coeff_sum_X_pow_eq_ite [Fintype σ] (α : σ →₀ ℕ) (n : ℕ) :
    ((∑ i, X i : MvPolynomial σ R) ^ n).coeff α =
      if ∑ i, α i = n then (Nat.multinomial Finset.univ α : R) else 0 := by
  rw [coeff_sum_X_pow_of_fintype, Finsupp.sum_fintype _ _ fun _ ↦ rfl,
    Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), Nat.cast_ite, Nat.cast_zero]

/-- If `d` has the total degree of the product of `(∑ i, X i) ^ m` with `∏ i, X i ^ e i`,
its coefficient scaled by the factorials of `d` is `m!` times the product of the
corresponding descending factorials. -/
theorem coeff_sum_X_pow_mul_prod_X_pow_mul_prod_factorial [Fintype σ]
    (d e : σ →₀ ℕ) {m : ℕ} (h : ∑ i, d i = m + ∑ i, e i) :
    ((∑ i, X i) ^ m * ∏ i, X i ^ e i : MvPolynomial σ R).coeff d *
        ∏ i, ((d i).factorial : R) =
      (m.factorial : R) * ∏ i, ((d i).descFactorial (e i) : R) := by
  classical
  have he : (∏ i, X i ^ e i : MvPolynomial σ R) = monomial e 1 := by
    rw [← Finsupp.prod_fintype e (fun i n ↦ (X i : MvPolynomial σ R) ^ n)
      (fun _ ↦ pow_zero _)]
    exact prod_X_pow_eq_monomial
  rw [he, coeff_mul_monomial']
  split_ifs with hed
  · have hsum : (∑ i, (d - e) i) = m := by
      have hcancel : (∑ i, (d - e) i) + ∑ i, e i = ∑ i, d i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hed i)
      exact Nat.add_right_cancel (hcancel.trans h)
    rw [coeff_sum_X_pow_eq_ite, ite_eq_left hsum, mul_one]
    have hprod : (∏ i, (d i).factorial) =
        (∏ i, ((d - e) i).factorial) * ∏ i, (d i).descFactorial (e i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (Nat.factorial_mul_descFactorial (hed i)).symm
    have hn : Nat.multinomial Finset.univ (d - e) * (∏ i, (d i).factorial) =
        m.factorial * ∏ i, (d i).descFactorial (e i) := by
      rw [hprod, mul_left_comm, ← mul_assoc, Nat.multinomial_spec, hsum]
    simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (Nat.cast : ℕ → R) hn
  · obtain ⟨i, hi⟩ : ∃ i, d i < e i := by
      simpa only [Finsupp.le_def, not_forall, not_le] using hed
    have hz : (∏ i, ((d i).descFactorial (e i) : R)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.descFactorial_of_lt hi, Nat.cast_zero])
    rw [hz, zero_mul, mul_zero]


/-- **The linear coefficients of a product**: the coefficient of the variable `Xᵢ` in `p * q` is
`pᵢ q(0) + p(0) qᵢ`, so taking it is a derivation at `0`. -/
theorem coeff_single_one_mul (i : σ) (p q : MvPolynomial σ R) :
    (p * q).coeff (Finsupp.single i 1) =
      p.coeff (Finsupp.single i 1) * constantCoeff q +
        constantCoeff p * q.coeff (Finsupp.single i 1) := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, constantCoeff_eq, add_comm]

/-- The coefficient of `Xᵢ ^ k` in `p * Xᵢ ^ n` is the coefficient of `Xᵢ ^ (k - n)` in `p` when
`n ≤ k`, and `0` otherwise. -/
theorem coeff_single_mul_X_pow (i : σ) (k n : ℕ) (p : MvPolynomial σ R) :
    (p * X i ^ n).coeff (Finsupp.single i k) =
      if n ≤ k then p.coeff (Finsupp.single i (k - n)) else 0 := by
  simp [X_pow_eq_monomial, coeff_mul_monomial', Finsupp.single_tsub]

/-- **Coefficients under an operator diagonal on monomials.** If a linear operator `f` multiplies
each monomial `X ^ m` by a scalar `w m`, then it multiplies the coefficient of `X ^ m` of every
polynomial by `w m`. -/
theorem coeff_apply_eq_mul_of_apply_monomial {f : Module.End R (MvPolynomial σ R)}
    {w : (σ →₀ ℕ) → R} (hf : ∀ m r, f (monomial m r) = w m • monomial m r)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : (f p).coeff m = w m * p.coeff m := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [hf, coeff_sum, smul_monomial, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.1 hm, mul_zero]

/-- If `a` is injective on `s`, then the coefficient of `∑ i ∈ s, monomial (a i) (w i)` at `a j`
for `j ∈ s` is `w j`. -/
theorem coeff_sum_monomial_of_injOn {s : Finset ι} {a : ι → σ →₀ ℕ} {w : ι → R}
    (ha : Set.InjOn a s) {j : ι} (hj : j ∈ s) :
    (∑ i ∈ s, monomial (a i) (w i)).coeff (a j) = w j := by
  classical
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_eq_single_of_mem j hj
    fun i hi hne ↦ ite_eq_right fun h ↦ hne (ha (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) h.symm)]
  simp

/-- Suppose that, for each `i ∈ s`, the only pair of exponents of `q i` adding up to `β + β` is
`(β, β)`. Then the monomial `x^(β + β)` arises in `∑ i ∈ s, q i ^ 2` only as the square of the
monomials `x^β`: its coefficient is `∑ i ∈ s, (q i).coeff β ^ 2`. -/
theorem coeff_sum_sq_of_forall_add_eq (s : Finset ι) (q : ι → MvPolynomial σ R) {β : σ →₀ ℕ}
    (hβ : ∀ i ∈ s, ∀ a ∈ (q i).support, ∀ b ∈ (q i).support, a + b = β + β → a = β ∧ b = β) :
    (∑ i ∈ s, q i ^ 2).coeff (β + β) = ∑ i ∈ s, (q i).coeff β ^ 2 := by
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [sq, sq]
  refine AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun ⦃a b⦄ ha hb he ↦ ?_
  rw [finsupp_support_eq_support] at ha hb
  exact hβ i hi a ha b hb he

/-- If no two exponents of the same polynomial `q i`, `i ∈ s`, add up to `γ`, the monomial `x^γ`
does not arise in `∑ i ∈ s, q i ^ 2`: its coefficient is `0`. -/
theorem coeff_sum_sq_eq_zero_of_forall_add_ne (s : Finset ι) (q : ι → MvPolynomial σ R)
    {γ : σ →₀ ℕ} (hγ : ∀ i ∈ s, ∀ a ∈ (q i).support, ∀ b ∈ (q i).support, a + b ≠ γ) :
    (∑ i ∈ s, q i ^ 2).coeff γ = 0 := by
  classical
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i hi ↦ notMem_support_iff.1 fun hmem ↦ ?_
  rw [sq] at hmem
  obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.1 (support_mul _ _ hmem)
  exact hγ i hi a ha b hb he

/-- If a finite family `f : ι → MvPolynomial σ ℤ` admits finite integer dual functionals `(S, c)`
on monomial coefficients, then over any commutative ring `R`, any additive subgroup `A ≤ R`
containing every coefficient of `∑ U, x U • MvPolynomial.map (Int.castRingHom R) (f U)` contains
every scalar `x T`. -/
theorem _root_.AddSubgroup.mem_of_forall_coeff_sum_smul_map_intCast_mem {R σ ι : Type*}
    [CommRing R] [Fintype ι] [DecidableEq ι] (A : AddSubgroup R) (f : ι → MvPolynomial σ ℤ)
    {S : Finset (σ →₀ ℕ)} {c : ι → (σ →₀ ℕ) → ℤ}
    (hc : ∀ T U : ι, ∑ m ∈ S, c T m * (f U).coeff m = if T = U then 1 else 0)
    {x : ι → R}
    (hx : ∀ m, (∑ U : ι, x U • MvPolynomial.map (Int.castRingHom R) (f U)).coeff m ∈ A)
    (T : ι) : x T ∈ A := by
  have hcoeff (m : σ →₀ ℕ) :
      (∑ U : ι, x U • MvPolynomial.map (Int.castRingHom R) (f U)).coeff m =
        ∑ U : ι, (f U).coeff m • x U := by
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [smul_eq_C_mul, coeff_C_mul, coeff_map]
    simp [mul_comm]
  have hsum : ∑ m ∈ S, c T m •
      (∑ U : ι, x U • MvPolynomial.map (Int.castRingHom R) (f U)).coeff m = x T := by
    simp_rw [hcoeff, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← smul_assoc, smul_eq_mul, ← Finset.sum_smul, hc]
    simp
  rw [← hsum]
  exact A.sum_mem fun m _ ↦ A.zsmul_mem (hx m) (c T m)

end MvPolynomial
