/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.Order.Partition.Finpartition
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Block-product sums of a composite power series

The *exponential coefficients* of a power series `u` over a commutative ring are the elements
`m! [Xᵐ] u`. Weighting each block `B` of a set partition by the exponential coefficient of `u` of
index `#B`, and summing the products of these weights over the partitions of an `n`-element set into
`k` blocks, gives the value `B_{n,k}(u₁, u₂, …)` of the partial Bell polynomial at the exponential
coefficients of `u`. The infinite matrix `B(u)` with these entries is the *Bell matrix* of `u`, also
called its iteration matrix. The coefficient `u₀` does not occur, since blocks are nonempty.

This file proves that Bell matrices turn composition into the matrix product: if `g(0) = 0`, then
`B(f(g)) = B(g) B(f)`. Since the Bell matrix of `X` is the identity, the Bell matrix of the
compositional inverse of `g` is the inverse of the Bell matrix of `g`. Bell matrices are lower
triangular, so all the sums are finite. The entries are written out as sums over set partitions.

Over a `ℚ`-algebra, the exponential formula with `k` blocks says that `k! B_{n,k}(u) = n! [Xⁿ] uᵏ`
when `u(0) = 0`, and the product formula is the expansion of `f(g)ᵏ = (fᵏ)(g)` in powers of `g`.
Both sides are polynomials with integer coefficients in the coefficients of `f` and `g`, so the
formula holds over `ℤ[x₀, x₁, …]`, which embeds in `ℚ[x₀, x₁, …]`, and therefore over every
commutative ring.

## Main results

* `PowerSeries.sum_finpartition_prod_factorial_mul_coeff_subst`: the Bell matrix of a composite,
  `B_{n,k}(f(g)) = ∑ⱼ B_{n,j}(g) B_{j,k}(f)`.
* `PowerSeries.sum_finpartition_prod_factorial_mul_coeff_X`: the Bell matrix of `X` is the identity
  matrix.
* `PowerSeries.sum_finpartition_mul_finpartition_substInvOfIsUnit_right` and
  `PowerSeries.sum_finpartition_mul_finpartition_substInvOfIsUnit_left`: the Bell matrices of `g`
  and of its compositional inverse are inverse to each other.

## References

* L. Comtet, *Advanced Combinatorics*, Reidel, 1974, Theorem 3.7A, [7e], p. 145.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, Exercise 1.2.4, p. 19.
-/

public section

open Finset
open scoped Nat

namespace PowerSeries

variable {R α : Type*} [DecidableEq α]

section QAlgebra

variable [CommRing R] [Algebra ℚ R]

/-- The exponential formula with `k` blocks, read for the exponential coefficients of a power
series `u` with `u(0) = 0`. -/
private theorem factorial_card_mul_coeff_pow_eq {u : R⟦X⟧} (hu : constantCoeff u = 0)
    (s : Finset α) (k : ℕ) :
    ((#s)! : R) * coeff #s (u ^ k) =
      k ! * ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B u := by
  have hegf : TauCeti.egf (fun m => (m ! : R) * coeff m u) = u := by
    ext m
    rw [TauCeti.coeff_egf, ← mul_assoc, Nat.algebraMap_one_div_mul_natCast_factorial, one_mul]
  have h := s.factorial_card_mul_coeff_egf_pow (fun m => (m ! : R) * coeff m u) (by simpa) k
  rwa [hegf] at h

/-- The Bell matrix of a composite over a `ℚ`-algebra, for an outer series with `f(0) = 0`. -/
private theorem sum_finpartition_prod_factorial_mul_coeff_subst_aux {f g : R⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (s : Finset α) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B (f.subst g) =
      ∑ j ∈ range (#s + 1),
        (∑ P : Finpartition s with #P.parts = j, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B g) *
          ∑ Q : Finpartition (univ : Finset (Fin j)) with #Q.parts = k,
            ∏ B ∈ Q.parts, ((#B)! : R) * coeff #B f := by
  have hfg : constantCoeff (f.subst g) = 0 := by
    simpa [hf] using coeff_subst_eq_sum_range f hg 0
  have hk : IsUnit (k ! : R) :=
    .of_mul_eq_one _ (Nat.natCast_factorial_mul_algebraMap_one_div (K := ℚ) k)
  refine hk.mul_left_cancel ?_
  -- Expand `f(g)ᵏ = (fᵏ)(g)` in powers of `g`.
  rw [← factorial_card_mul_coeff_pow_eq hfg, ← subst_pow (.of_constantCoeff_zero' hg),
    coeff_subst_eq_sum_range _ hg, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hj := factorial_card_mul_coeff_pow_eq hf (univ : Finset (Fin j)) k
  rw [card_univ, Fintype.card_fin] at hj
  rw [mul_left_comm (k ! : R), ← hj, smul_eq_mul, mul_left_comm,
    factorial_card_mul_coeff_pow_eq hg]
  ring

end QAlgebra

/-- A block-product sum depends only on the weights of positive index. -/
private theorem sum_finpartition_prod_factorial_mul_coeff_congr [CommSemiring R] {u v : R⟦X⟧}
    (h : ∀ m ≠ 0, coeff m u = coeff m v) (s : Finset α) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B u =
      ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B v :=
  sum_congr rfl fun P _ => prod_congr rfl fun B hB => by
    rw [h _ (P.nonempty_of_mem_parts hB).card_pos.ne']

/-- The block-product sums of the exponential coefficients of a power series commute with ring
homomorphisms. -/
private theorem map_sum_finpartition_prod_factorial_mul_coeff {S : Type*} [CommSemiring R]
    [CommSemiring S] (e : R →+* S) (u : R⟦X⟧) (s : Finset α) (k : ℕ) :
    e (∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B u) =
      ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, ((#B)! : S) * coeff #B (map e u) := by
  simp

section CommRing

variable [CommRing R]

/-- Every power series over a commutative ring `R` with constant coefficient `0` is the image of a
power series over `ℤ[xᵣ : r ∈ R]` with constant coefficient `0`. -/
private theorem exists_map_aeval_eq {u : R⟦X⟧} (hu : constantCoeff u = 0) :
    ∃ U : (MvPolynomial R ℤ)⟦X⟧, constantCoeff U = 0 ∧
      map (MvPolynomial.aeval (id : R → R)).toRingHom U = u := by
  obtain ⟨v, rfl⟩ := X_dvd_iff.2 hu
  exact ⟨X * mk fun n => .X (coeff n v), by simp, by ext (_ | n) <;> simp [coeff_succ_X_mul]⟩

/-- **The Bell matrix of a composite** (Comtet, Theorem 3.7A). Over a commutative ring, let `g` be a
power series with `g(0) = 0`. Then the sum, over the partitions of a finite set `s` into `k` blocks,
of the products of the exponential coefficients `(#B)! [X^#B] f(g)` over the blocks `B` is
`∑ⱼ B_{#s,j}(g) B_{j,k}(f)`, where `B_{n,k}(u)` denotes the same sum for the series `u` over the
partitions of an `n`-element set, the value of the partial Bell polynomial at the exponential
coefficients of `u`. In matrix form, `B(f(g)) = B(g) B(f)`. -/
theorem sum_finpartition_prod_factorial_mul_coeff_subst (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (s : Finset α) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B (f.subst g) =
      ∑ j ∈ range (#s + 1),
        (∑ P : Finpartition s with #P.parts = j, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B g) *
          ∑ Q : Finpartition (univ : Finset (Fin j)) with #Q.parts = k,
            ∏ B ∈ Q.parts, ((#B)! : R) * coeff #B f := by
  -- Neither side changes when the constant coefficient of `f` is replaced by `0`.
  wlog hf : constantCoeff f = 0 generalizing f
  · have hcoeff (m : ℕ) (hm : m ≠ 0) : coeff m f = coeff m (f - C (constantCoeff f)) := by
      simp [coeff_C, hm]
    have hcoeff' (m : ℕ) (hm : m ≠ 0) :
        coeff m (f.subst g) = coeff m ((f - C (constantCoeff f)).subst g) := by
      rw [coeff_subst_eq_sum_range f hg, coeff_subst_eq_sum_range _ hg]
      refine sum_congr rfl fun j _ => ?_
      rcases eq_or_ne j 0 with rfl | hj
      · simp [coeff_one, hm]
      · rw [hcoeff j hj]
    rw [sum_finpartition_prod_factorial_mul_coeff_congr hcoeff', this _ (by simp)]
    simp_rw [sum_finpartition_prod_factorial_mul_coeff_congr hcoeff]
  -- Lift `f` and `g` to integral polynomials as coefficients, and embed these in rational ones.
  obtain ⟨F, hF, rfl⟩ := exists_map_aeval_eq hf
  obtain ⟨G, hG, rfl⟩ := exists_map_aeval_eq hg
  let ι := MvPolynomial.map (σ := R) (Int.castRingHom ℚ)
  have hι : Function.Injective ι := MvPolynomial.map_injective _ Int.cast_injective
  -- `map_subst` is stated with `MvPowerSeries.map`, which `PowerSeries.map` unfolds to.
  have hmap {S : Type _} [CommRing S] (e : MvPolynomial R ℤ →+* S) :
      map e (F.subst G) = (map e F).subst (map e G) := map_subst (.of_constantCoeff_zero' hG) F
  rw [← hmap]
  simp_rw [← map_sum_finpartition_prod_factorial_mul_coeff, ← map_mul, ← map_sum]
  congr 1
  apply hι
  simp_rw [map_sum ι (fun _ => _ * _), map_mul, map_sum_finpartition_prod_factorial_mul_coeff, hmap]
  exact sum_finpartition_prod_factorial_mul_coeff_subst_aux (by simp [hF]) (by simp [hG]) s k

end CommRing

/-- **The Bell matrix of `X` is the identity.** The sum, over the partitions of a finite set `s`
into `k` blocks, of the products of the exponential coefficients of `X` at the block sizes is `1` if
`#s = k` and `0` otherwise: only the partition into singletons contributes. -/
theorem sum_finpartition_prod_factorial_mul_coeff_X [CommSemiring R] (s : Finset α) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k,
      ∏ B ∈ P.parts, ((#B)! : R) * coeff #B (X : R⟦X⟧) = if #s = k then 1 else 0 := by
  have h (P : Finpartition s) :
      ∏ B ∈ P.parts, ((#B)! : R) * coeff #B (X : R⟦X⟧) = if P = ⊥ then 1 else 0 := by
    simp_rw [P.eq_bot_iff_forall_card_eq_one, ← prod_boole]
    refine prod_congr rfl fun B _ => ?_
    split_ifs with hB <;> simp [coeff_X, hB]
  simp [h, sum_ite_eq']

section CommRing

variable [CommRing R]

/-- **The Bell matrix of the compositional inverse**, as a right inverse. If `g(0) = 0` and `g'(0)`
is a unit, then `B(g) B(h)` is the identity matrix, where `h` is the compositional inverse of `g`
and `B(u)` is the matrix of the block-product sums of the exponential coefficients of `u`. -/
theorem sum_finpartition_mul_finpartition_substInvOfIsUnit_right {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (hg' : IsUnit (coeff 1 g)) (s : Finset α) (k : ℕ) :
    ∑ j ∈ range (#s + 1),
      (∑ P : Finpartition s with #P.parts = j, ∏ B ∈ P.parts, ((#B)! : R) * coeff #B g) *
        ∑ Q : Finpartition (univ : Finset (Fin j)) with #Q.parts = k,
          ∏ B ∈ Q.parts, ((#B)! : R) * coeff #B (g.substInvOfIsUnit hg') =
      if #s = k then 1 else 0 := by
  rw [← sum_finpartition_prod_factorial_mul_coeff_subst _ hg, subst_substInvOfIsUnit_left _ hg,
    sum_finpartition_prod_factorial_mul_coeff_X]

/-- **The Bell matrix of the compositional inverse**, as a left inverse. If `g(0) = 0` and `g'(0)`
is a unit, then `B(h) B(g)` is the identity matrix, where `h` is the compositional inverse of `g`
and `B(u)` is the matrix of the block-product sums of the exponential coefficients of `u`. -/
theorem sum_finpartition_mul_finpartition_substInvOfIsUnit_left {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (hg' : IsUnit (coeff 1 g)) (s : Finset α) (k : ℕ) :
    ∑ j ∈ range (#s + 1),
      (∑ P : Finpartition s with #P.parts = j,
        ∏ B ∈ P.parts, ((#B)! : R) * coeff #B (g.substInvOfIsUnit hg')) *
        ∑ Q : Finpartition (univ : Finset (Fin j)) with #Q.parts = k,
          ∏ B ∈ Q.parts, ((#B)! : R) * coeff #B g =
      if #s = k then 1 else 0 := by
  rw [← sum_finpartition_prod_factorial_mul_coeff_subst _ (constantCoeff_substInvOfIsUnit _ hg'),
    subst_substInvOfIsUnit_right _ hg, sum_finpartition_prod_factorial_mul_coeff_X]

end CommRing

end PowerSeries
