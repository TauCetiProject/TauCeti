/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.GroupTheory.FiniteAbelian.Hall.Column
import TauCeti.Algebra.Polynomial.Eval.Prime
import TauCeti.GroupTheory.FiniteAbelian.Hall.Algebra

/-!
# Hall polynomials

For three partition classes `λ`, `μ`, `ν` of finite abelian `p`-groups there is exactly one
polynomial `g^λ_{μν}` with integer coefficients, the Hall polynomial, whose value at every prime
`p` is the Hall number `G^λ_{μν}(p)`: the number of subgroups of type `ν` and cotype `μ` in the
finite abelian `p`-group of type `λ`. So the structure constants of the Hall algebras of all primes
are specialisations of one family of polynomials.

## Main definitions

* `TauCeti.hallPolynomial λ μ ν`: the Hall polynomial `g^λ_{μν}`, an element of `ℤ[X]`.

## Main results

* `TauCeti.existsUnique_hallPolynomial`: **existence and uniqueness of Hall polynomials.**
* `TauCeti.eval_hallPolynomial`: `g^λ_{μν}(p) = G^λ_{μν}(p)` for every prime `p`.
* `TauCeti.hallPolynomial_eq_iff`: `g^λ_{μν}` is characterised by its values at the primes.
* `TauCeti.hallPolynomial_comm`, `TauCeti.hallPolynomial_assoc`,
  `TauCeti.hallPolynomial_zero_left`, `TauCeti.hallPolynomial_zero_right`: the Hall polynomials
  are the structure constants of a commutative and associative product with unit `u_∅`.
* `TauCeti.hallPolynomial_columnClass_eq_prod`, `TauCeti.hallPolynomial_columnClass_ne_zero_iff`:
  `g^λ_{μ(1^n)}` is an explicit product of powers of `X` and Gaussian binomial coefficients if
  `λ / μ` is a vertical strip of `n` cells, and `0` otherwise.
* `TauCeti.hallPolynomial_columnClass_add`: `g^{(1^{s+r})}_{(1^s)(1^r)} = [s + r, r]_X`.

## Proof

Uniqueness holds because there are infinitely many primes. For existence, call a family `y_p` of
elements of the Hall algebras polynomial if every coefficient of every product `u_μ y_p` is an
integer polynomial in `p`. The claim is that every basis vector `u_ν` is such a family, and by
associativity the polynomial families are closed under products.

* The class `u_{(1^n)}` of an elementary abelian group is a polynomial family: the coefficient
  `G^λ_{μ(1^n)}(p)` of `u_λ` in `u_μ u_{(1^n)}` is a product of powers of `p` and Gaussian binomial
  coefficients at `p` if `λ / μ` is a vertical strip of `n` cells
  (`TauCeti.hallCoeff_columnClass_eq_prod`), and `0` otherwise.
* The product of the elementary classes along the columns of `ν` is `u_ν` plus classes strictly
  dominated by `ν` (`TauCeti.elementaryProduct_unitriangular`), with coefficients that are
  integer polynomials in `p`. So `u_ν` is a polynomial family, by induction on the dominance order.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapters II and III.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Proposition 2.7 and its proof,
  for nilpotent modules over `𝔽_q[t]`.
-/

public section

namespace TauCeti

open Finsupp Polynomial FinAbPGroupClass YoungDiagram

/-! ### Functions of a prime given by an integer polynomial -/

/-- The functions on the primes that are given by an integer polynomial. -/
private noncomputable def primeValues : Subring (Nat.Primes → ℤ) :=
  (RingHom.pi fun p : Nat.Primes ↦ evalRingHom ((p : ℕ) : ℤ)).range

private theorem mem_primeValues {a : Nat.Primes → ℤ} :
    a ∈ primeValues ↔ ∃ g : ℤ[X], ∀ p : Nat.Primes, g.eval ((p : ℕ) : ℤ) = a p := by
  simp [primeValues, funext_iff]

/-- If `λ / μ` is a vertical strip of `n` cells, then `G^λ_{μ(1^n)}(p)` is the value at `p` of a
product of powers of `X` and Gaussian binomial coefficients at `X`. -/
private theorem hallCoeff_columnClass_eq_eval {p : ℕ} (hp : p.Prime) {L mu : FinAbPGroupClass}
    {n N : ℕ} (h : (ofPartition L.2).IsVerticalStrip (ofPartition mu.2)) (hn : L.1 = mu.1 + n)
    (hN : (ofPartition L.2).rowLen 0 ≤ N) :
    (hallCoeff p L mu (columnClass n) : ℤ) = eval (p : ℤ)
      (∏ j ∈ Finset.range N, X ^ (((ofPartition L.2).colLen (j + 1) -
            ∑ i ∈ Finset.Ico (j + 1) N,
              ((ofPartition L.2).colLen i - (ofPartition mu.2).colLen i)) *
          ((ofPartition L.2).colLen j - (ofPartition mu.2).colLen j)) *
        gaussianBinomial X ((ofPartition L.2).colLen j - (ofPartition L.2).colLen (j + 1))
          ((ofPartition L.2).colLen j - (ofPartition mu.2).colLen j)) := by
  rw [hallCoeff_columnClass_eq_prod hp h hn hN, ← Nat.coe_castRingHom, ← coe_evalRingHom]
  simp only [map_prod, map_mul, map_pow, map_gaussianBinomial]
  simp only [coe_evalRingHom, eval_X, Nat.coe_castRingHom]

/-- The Hall coefficient `G^λ_{μ(1^n)}(p)` is an integer polynomial in the prime `p`. -/
private theorem hallCoeff_columnClass_mem_primeValues (L mu : FinAbPGroupClass) (n : ℕ) :
    (fun p : Nat.Primes ↦ (hallCoeff p L mu (columnClass n) : ℤ)) ∈ primeValues := by
  by_cases h : (ofPartition L.2).IsVerticalStrip (ofPartition mu.2) ∧ L.1 = mu.1 + n
  · exact mem_primeValues.2
      ⟨_, fun p ↦ (hallCoeff_columnClass_eq_eval p.property h.1 h.2 le_rfl).symm⟩
  · have h0 (p : Nat.Primes) : hallCoeff p L mu (columnClass n) = 0 :=
      Nat.eq_zero_of_not_pos ((hallCoeff_columnClass_pos_iff p.property L mu n).not.2 h)
    simp only [h0, Nat.cast_zero]
    exact zero_mem _

/-! ### Multiplication by a family of elements of the Hall algebras -/

/-- The classes of size at most `n`. -/
private def classesLE (n : ℕ) : Finset FinAbPGroupClass :=
  (Finset.range (n + 1)).sigma fun _ ↦ Finset.univ

private theorem mem_classesLE {n : ℕ} {A : FinAbPGroupClass} : A ∈ classesLE n ↔ A.1 ≤ n := by
  simp [classesLE]

/-- Only the classes `μ` of size at most `|λ|` contribute to the coefficient of `u_λ` in a product
`f z = ∑_μ f(μ) u_μ z`. -/
private theorem hallMul_apply_eq_sum {p : ℕ} (hp : 1 < p) (f z : FinAbPGroupClass →₀ ℤ)
    (L : FinAbPGroupClass) :
    hallMul p f z L = ∑ mu ∈ classesLE L.1, f mu * hallMul p (single mu 1) z L := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, add_mul, Finset.sum_add_distrib]
  | single nu a =>
  have hsmul : hallMul p (single nu a) z L = a * hallMul p (single nu 1) z L := by
    rw [← smul_single_one nu a, map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul]
  simp only [hsmul, single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', mem_classesLE]
  split_ifs with h
  · rfl
  · rw [hallMul_apply hp, sum_single_index (by simp), Finsupp.sum, Finset.sum_eq_zero, mul_zero]
    intro rho _
    rw [Nat.cast_eq_zero.2 (by_contra fun h' ↦ h ?_), mul_zero]
    exact (Nat.le_add_right _ _).trans_eq (fst_eq_add_of_hallCoeff_ne_zero hp h').symm

/-- A family `y_p` of elements of the Hall algebras of the primes `p` such that every coefficient
of every product `u_μ y_p` is an integer polynomial in `p`. -/
private def IsPolynomialFamily (y : Nat.Primes → FinAbPGroupClass →₀ ℤ) : Prop :=
  ∀ mu L : FinAbPGroupClass, (fun p : Nat.Primes ↦ hallMul p (single mu 1) (y p) L) ∈ primeValues

namespace IsPolynomialFamily

variable {y z : Nat.Primes → FinAbPGroupClass →₀ ℤ}

/-- The coefficients of the members of a polynomial family are polynomials. -/
private theorem apply_mem (hy : IsPolynomialFamily y) (L : FinAbPGroupClass) :
    (fun p ↦ y p L) ∈ primeValues := by
  simpa [fun p : Nat.Primes ↦ hallMul_single_zero_left p.property.one_lt] using hy 0 L

/-- Polynomial families are closed under the Hall product. -/
private theorem mul (hy : IsPolynomialFamily y) (hz : IsPolynomialFamily z) :
    IsPolynomialFamily fun p ↦ hallMul p (y p) (z p) := by
  intro mu L
  simp only [fun p : Nat.Primes ↦ (hallMul_assoc p.property (single mu 1) (y p) (z p)).symm,
    fun p : Nat.Primes ↦
      hallMul_apply_eq_sum p.property.one_lt (hallMul p (single mu 1) (y p)) (z p) L]
  simpa only [Finset.sum_fn, Pi.mul_def] using
    sum_mem fun nu (_ : nu ∈ classesLE L.1) ↦ mul_mem (hy mu nu) (hz nu L)

/-- Combinations of polynomial families whose coefficients are integer polynomials in `p` are
polynomial families. -/
private theorem sum {ι : Type*} (s : Finset ι) {a : ι → Nat.Primes → ℤ}
    {y : ι → Nat.Primes → FinAbPGroupClass →₀ ℤ} (ha : ∀ i ∈ s, a i ∈ primeValues)
    (hy : ∀ i ∈ s, a i ≠ 0 → IsPolynomialFamily (y i)) :
    IsPolynomialFamily fun p ↦ ∑ i ∈ s, a i p • y i p := by
  intro mu L
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
  have key : (∑ i ∈ s, a i * fun p : Nat.Primes ↦ hallMul p (single mu 1) (y i p) L) ∈
      primeValues := sum_mem fun i hi ↦ by
    rcases eq_or_ne (a i) 0 with h0 | h0
    · simp [h0]
    · exact mul_mem (ha i hi) (hy i hi h0 mu L)
  simpa only [Finset.sum_fn, Pi.mul_def] using key

private theorem sub (hy : IsPolynomialFamily y) (hz : IsPolynomialFamily z) :
    IsPolynomialFamily fun p ↦ y p - z p := by
  intro mu L
  simpa only [map_sub, sub_apply, Pi.sub_def] using sub_mem (hy mu L) (hz mu L)

end IsPolynomialFamily

/-! ### Elementary classes, column products and all classes -/

/-- The elementary class `u_{(1^n)}` is a polynomial family. -/
private theorem isPolynomialFamily_columnClass (n : ℕ) :
    IsPolynomialFamily fun _ ↦ single (columnClass n) 1 := by
  intro mu L
  simpa only [fun p : Nat.Primes ↦ hallMul_single_single_apply p.property.one_lt, one_mul] using
    hallCoeff_columnClass_mem_primeValues L mu n

/-- The column products of a class form a polynomial family. -/
private theorem isPolynomialFamily_elementaryProduct (A : FinAbPGroupClass) :
    IsPolynomialFamily fun p ↦ elementaryProduct p A := by
  simp only [elementaryProduct_eq_columnProduct]
  induction A.2.conjugate.parts.sort (· ≥ ·) with
  | nil => simpa using isPolynomialFamily_columnClass 0
  | cons c l ih =>
    simpa only [fun p : Nat.Primes ↦ columnProduct_cons p.property c l] using
      ih.mul (isPolynomialFamily_columnClass c)

/-- Unitriangularity, solved for `u_λ`: it is the column product of `λ` minus a combination of the
other classes of size `|λ|`. -/
private theorem single_eq_elementaryProduct_sub {p : ℕ} (hp : p.Prime) {n : ℕ}
    (nu : Nat.Partition n) :
    single ⟨n, nu⟩ 1 = elementaryProduct p ⟨n, nu⟩ -
      ∑ β ∈ Finset.univ.erase nu, elementaryProduct p ⟨n, nu⟩ ⟨n, β⟩ • single ⟨n, β⟩ (1 : ℤ) := by
  obtain ⟨hone, hdom⟩ := elementaryProduct_unitriangular hp ⟨n, nu⟩
  have hsum : elementaryProduct p ⟨n, nu⟩ =
      ∑ β : Nat.Partition n, elementaryProduct p ⟨n, nu⟩ ⟨n, β⟩ • single ⟨n, β⟩ (1 : ℤ) := by
    ext L
    simp only [smul_single_one]
    rw [sum_single_partition_apply n (elementaryProduct p ⟨n, nu⟩) L, eq_comm, ite_eq_left_iff]
    exact fun h ↦ (by_contra fun h' ↦ h (hdom L h').1 : elementaryProduct p ⟨n, nu⟩ L = 0).symm
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ nu), hone, one_smul]

/-- Every basis vector `u_λ` is a polynomial family. -/
private theorem isPolynomialFamily_single (A : FinAbPGroupClass) :
    IsPolynomialFamily fun _ ↦ single A 1 := by
  obtain ⟨n, nu⟩ := A
  have hwf : WellFounded fun α β : n.Partition ↦ β.StrictlyDominates α :=
    Finite.wellFounded_of_trans_of_irrefl (Function.swap Nat.Partition.StrictlyDominates)
  induction nu using hwf.induction with
  | _ nu ih =>
  rw [funext fun p : Nat.Primes ↦ single_eq_elementaryProduct_sub p.property nu]
  refine (isPolynomialFamily_elementaryProduct _).sub <| IsPolynomialFamily.sum _
    (a := fun β p ↦ elementaryProduct p ⟨n, nu⟩ ⟨n, β⟩) (y := fun β _ ↦ single ⟨n, β⟩ 1)
    (fun β _ ↦ (isPolynomialFamily_elementaryProduct _).apply_mem _) fun β hβ h ↦ ih β ?_
  -- A class whose coefficient is nonzero at some prime is dominated by `ν`.
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h
  obtain ⟨_, hdom⟩ := (elementaryProduct_unitriangular p.property ⟨n, nu⟩).2 ⟨n, β⟩ hp
  exact Nat.Partition.strictlyDominates_iff.2 ⟨hdom, (Finset.ne_of_mem_erase hβ).symm⟩

/-! ### Hall polynomials -/

/-- **Existence and uniqueness of Hall polynomials.** For all classes `λ`, `μ`, `ν` there is exactly
one polynomial with integer coefficients whose value at every prime `p` is the Hall number
`G^λ_{μν}(p)`. -/
theorem existsUnique_hallPolynomial (lam mu nu : FinAbPGroupClass) :
    ∃! g : ℤ[X], ∀ p : ℕ, p.Prime → (hallCoeff p lam mu nu : ℤ) = g.eval (p : ℤ) := by
  obtain ⟨g, hg⟩ := mem_primeValues.1 (isPolynomialFamily_single nu mu lam)
  have hg' (p : ℕ) (hp : p.Prime) : (hallCoeff p lam mu nu : ℤ) = g.eval (p : ℤ) := by
    simpa [hallMul_single_single_apply hp.one_lt] using (hg ⟨p, hp⟩).symm
  exact ⟨g, hg', fun f hf ↦ eq_of_forall_prime_eval_eq fun p hp ↦ (hf p hp).symm.trans (hg' p hp)⟩

/-- The **Hall polynomial** `g^λ_{μν}`: the polynomial with integer coefficients whose value at
every prime `p` is the Hall number `G^λ_{μν}(p)`, the number of subgroups of type `ν` and cotype
`μ` in the finite abelian `p`-group of type `λ`. -/
noncomputable def hallPolynomial (lam mu nu : FinAbPGroupClass) : ℤ[X] :=
  (existsUnique_hallPolynomial lam mu nu).choose

/-- The value of the Hall polynomial `g^λ_{μν}` at a prime `p` is the Hall number
`G^λ_{μν}(p)`. -/
@[simp]
theorem eval_hallPolynomial {p : ℕ} (hp : p.Prime) (lam mu nu : FinAbPGroupClass) :
    (hallPolynomial lam mu nu).eval (p : ℤ) = hallCoeff p lam mu nu :=
  ((existsUnique_hallPolynomial lam mu nu).choose_spec.1 p hp).symm

/-- The Hall polynomial `g^λ_{μν}` is characterised by its values at the primes. -/
theorem hallPolynomial_eq_iff {lam mu nu : FinAbPGroupClass} {g : ℤ[X]} :
    hallPolynomial lam mu nu = g ↔
      ∀ p : ℕ, p.Prime → (hallCoeff p lam mu nu : ℤ) = g.eval (p : ℤ) :=
  (existsUnique_hallPolynomial lam mu nu).choose_eq_iff

/-- **Symmetry of Hall polynomials.** `g^λ_{μν} = g^λ_{νμ}`. -/
theorem hallPolynomial_comm (lam mu nu : FinAbPGroupClass) :
    hallPolynomial lam mu nu = hallPolynomial lam nu mu :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [hallCoeff_comm, eval_hallPolynomial hp]

/-- The Hall polynomial `g^λ_{μν}` vanishes unless `|λ| = |μ| + |ν|`. -/
theorem fst_eq_add_of_hallPolynomial_ne_zero {lam mu nu : FinAbPGroupClass}
    (h : hallPolynomial lam mu nu ≠ 0) : lam.1 = mu.1 + nu.1 := by
  by_contra hne
  refine h (hallPolynomial_eq_iff.2 fun p hp ↦ ?_)
  rw [eval_zero, Nat.cast_eq_zero]
  exact by_contra fun h' ↦ hne (fst_eq_add_of_hallCoeff_ne_zero hp.one_lt h')

/-- The Hall polynomial with trivial cotype: `g^λ_{∅ν}` is `1` if `λ = ν` and `0` otherwise. -/
@[simp]
theorem hallPolynomial_zero_left (lam nu : FinAbPGroupClass) :
    hallPolynomial lam 0 nu = if lam = nu then 1 else 0 :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by
    rw [hallCoeff_zero_left hp.one_lt]
    split_ifs <;> simp

/-- The Hall polynomial with trivial type: `g^λ_{μ∅}` is `1` if `λ = μ` and `0` otherwise. -/
@[simp]
theorem hallPolynomial_zero_right (lam mu : FinAbPGroupClass) :
    hallPolynomial lam mu 0 = if lam = mu then 1 else 0 := by
  rw [hallPolynomial_comm, hallPolynomial_zero_left]

/-- **Associativity of Hall polynomials.** `∑_β g^β_{μν} g^λ_{βρ} = ∑_γ g^λ_{μγ} g^γ_{νρ}`, where
`β` runs over the partitions of `|μ| + |ν|` and `γ` over those of `|ν| + |ρ|`. -/
theorem hallPolynomial_assoc (lam mu nu rho : FinAbPGroupClass) :
    ∑ β : Nat.Partition (mu.1 + nu.1),
        hallPolynomial ⟨_, β⟩ mu nu * hallPolynomial lam ⟨_, β⟩ rho =
      ∑ γ : Nat.Partition (nu.1 + rho.1),
        hallPolynomial lam mu ⟨_, γ⟩ * hallPolynomial ⟨_, γ⟩ nu rho := by
  refine eq_of_forall_prime_eval_eq fun p hp ↦ ?_
  simp only [eval_finsetSum, eval_mul, eval_hallPolynomial hp]
  exact_mod_cast hallCoeff_assoc hp lam mu nu rho

/-! ### Elementary abelian subgroup type -/

/-- The Hall polynomial `g^λ_{μ(1^n)}` is nonzero exactly when `λ / μ` is a vertical strip of `n`
cells. -/
theorem hallPolynomial_columnClass_ne_zero_iff {lam mu : FinAbPGroupClass} {n : ℕ} :
    hallPolynomial lam mu (columnClass n) ≠ 0 ↔
      (ofPartition lam.2).IsVerticalStrip (ofPartition mu.2) ∧ lam.1 = mu.1 + n := by
  rw [Ne, hallPolynomial_eq_iff]
  simp only [eval_zero, Nat.cast_eq_zero]
  refine ⟨fun h ↦ ?_, fun h h0 ↦
    ((hallCoeff_columnClass_pos_iff Nat.prime_two lam mu n).2 h).ne' (h0 2 Nat.prime_two)⟩
  push Not at h
  obtain ⟨p, hp, h⟩ := h
  exact (hallCoeff_columnClass_pos_iff hp lam mu n).1 (Nat.pos_of_ne_zero h)

/-- **Hall polynomials with elementary abelian subgroup type.** If `λ / μ` is a vertical strip of
`n` cells, then
`g^λ_{μ(1^n)} = ∏ⱼ X ^ ((λ'ⱼ₊₁ - ∑_{i > j} dᵢ) dⱼ) [λ'ⱼ - λ'ⱼ₊₁, dⱼ]_X`, where `λ'ⱼ` and `μ'ⱼ` are
the lengths of the columns `j ≥ 0` and `dⱼ = λ'ⱼ - μ'ⱼ` is the number of cells of the strip in
column `j`. Any bound `N` on the largest part of `λ` suffices, and no subtraction is truncated. -/
theorem hallPolynomial_columnClass_eq_prod {lam mu : FinAbPGroupClass} {n N : ℕ}
    (h : (ofPartition lam.2).IsVerticalStrip (ofPartition mu.2)) (hn : lam.1 = mu.1 + n)
    (hN : (ofPartition lam.2).rowLen 0 ≤ N) :
    hallPolynomial lam mu (columnClass n) =
      ∏ j ∈ Finset.range N, X ^ (((ofPartition lam.2).colLen (j + 1) -
            ∑ i ∈ Finset.Ico (j + 1) N,
              ((ofPartition lam.2).colLen i - (ofPartition mu.2).colLen i)) *
          ((ofPartition lam.2).colLen j - (ofPartition mu.2).colLen j)) *
        gaussianBinomial X ((ofPartition lam.2).colLen j - (ofPartition lam.2).colLen (j + 1))
          ((ofPartition lam.2).colLen j - (ofPartition mu.2).colLen j) :=
  hallPolynomial_eq_iff.2 fun _ hp ↦ hallCoeff_columnClass_eq_eval hp h hn hN

/-- `g^{(1^{s+r})}_{(1^s)(1^r)} = [s + r, r]_X`: the Gaussian polynomial that counts the
`r`-dimensional subspaces of a space of dimension `s + r`. -/
theorem hallPolynomial_columnClass_add (s r : ℕ) :
    hallPolynomial (columnClass (s + r)) (columnClass s) (columnClass r) =
      gaussianBinomial X (s + r) r :=
  hallPolynomial_eq_iff.2 fun p hp ↦ by
    rw [hallCoeff_columnClass_add hp, ← coe_evalRingHom, map_gaussianBinomial, coe_evalRingHom,
      eval_X, ← Nat.coe_castRingHom, map_gaussianBinomial, Nat.coe_castRingHom]

end TauCeti
