/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Polynomial.Comp.Descent
import TauCeti.Algebra.Polynomial.Comp.XPow
import TauCeti.RingTheory.Polynomial.Dickson
import TauCeti.RingTheory.Polynomial.Dickson.Composition
import TauCeti.RingTheory.Polynomial.Dickson.Descent

/-!
# The normal forms of Ritt's second theorem

Ritt's second theorem describes the solutions of `G ∘ A = H ∘ B` in polynomials over a field with
`deg G = deg B = m`, `deg A = deg H = n` coprime, `m > n > 1`, `G' ≠ 0` and `H' ≠ 0`: up to
polynomials of degree one, they are `X ^ r P ^ n ∘ X ^ n = X ^ n ∘ X ^ r P(X ^ n)` and
`D_m(X, a ^ n) ∘ D_n(X, a) = D_n(X, a ^ m) ∘ D_m(X, a)`, for the Dickson polynomials `D_k(X, a)` of
the first kind. The conditions on the derivatives are automatic in characteristic zero and needed in
positive characteristic.

This file defines these normal forms and proves that they are solutions. It also proves that, for
`m > 2`, `G' ≠ 0` and `H' ≠ 0`, a quadruple over a field `F` is in normal form if it is so over a
larger field. This reduces Ritt's second theorem to algebraically closed fields.

## Main definitions

* `TauCeti.IsRittSolution m n G A H B`: the quadruple `(G, A, H, B)` is in one of the two normal
  forms, up to polynomials of degree one.

## Main results

* `TauCeti.IsRittSolution.comp_eq`: a normal form satisfies `G ∘ A = H ∘ B`.
* `TauCeti.IsRittSolution.comp_linear`: over a ring without zero divisors, normal forms are
  stable under linear changes of variables.
* `TauCeti.IsRittSolution.natDegree_left_inner`, `TauCeti.IsRittSolution.natDegree_right_outer`: in
  a normal form over a ring without zero divisors, `A` and `H` have degree `n`.
* `TauCeti.IsRittSolution.natDegree_left_outer`, `TauCeti.IsRittSolution.natDegree_right_inner`: if
  moreover `G` is not constant, then `G` has degree `m`, and so has `B` for `n ≠ 0`.
* `TauCeti.isRittSolution_of_comp_eq_of_eq_comp_X_pow`: if `G ∘ A = H ∘ B`, and `A` and `H` are the
  power `X ^ n` up to linear maps, with `n` nonzero in the field, then the quadruple is in normal
  form for the degrees `deg G` and `n`.
* `TauCeti.isRittSolution_of_map`: normal forms descend along homomorphisms of fields, for `m > 2`,
  `G' ≠ 0` and `H' ≠ 0`.

## Implementation notes

The descent does not first pass to an algebraically closed field, as the source does. In the first
normal form it is enough to bring `A` and `H` to the form `u ∘ X ^ n ∘ v` over `F`, because the
equation `G ∘ X ^ n = X ^ n ∘ B` can then be solved over `F`. In the second, `B` alone determines
the parameter and the inner linear map over `F`, from its three highest coefficients, and the
other linear maps are then outer factors of composites over `F`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, Lemmas 1 and 2, pp. 24–27, and
  Theorem 8, p. 24.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), files
  `POLY/Composition/RittSecond.lean`, `POLY/Composition/Descent.lean` and
  `POLY/Composition/DicksonFactor.lean`, is a prior formalization of the normal forms, their
  sufficiency and their descent. The definition `IsRittSolution` is the one given there. The descent
  there also works over `F` directly, and brings linear outer factors, inner translations and the
  parameter of the Dickson polynomials down to `F` in the same way. In the first normal form it
  descends `P` as well, where the proof here solves `G ∘ X ^ n = X ^ n ∘ B` over `F`.
-/

public section

open Polynomial

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R] {m n : ℕ} {G A H B : R[X]}

/-- The **normal forms of Ritt's second theorem** for the equation `G ∘ A = H ∘ B`, where `m` is the
intended degree of `G` and `B`, and `n` that of `A` and `H`. Up to polynomials `l₁`, `l₂`, `μ`, `ν`
of degree one, placed as in `G = l₁ ∘ G₀ ∘ μ`, `μ ∘ A = A₀ ∘ l₂`, `H = l₁ ∘ H₀ ∘ ν`,
`ν ∘ B = B₀ ∘ l₂`, the quadruple `(G₀, A₀, H₀, B₀)` is either
`(X ^ r P ^ n, X ^ n, X ^ n, X ^ r P(X ^ n))` with `r + n deg P = m`, or
`(D_m(X, a ^ n), D_n(X, a), D_n(X, a ^ m), D_m(X, a))` for the Dickson polynomials
`D_k(X, a) = dickson 1 a k` of the first kind. The polynomial `P` may be zero, and then
`G` and `B` need not have degree `m`; see `TauCeti.IsRittSolution.natDegree_left_outer` and
`TauCeti.IsRittSolution.natDegree_right_inner`. -/
def IsRittSolution (m n : ℕ) (G A H B : R[X]) : Prop :=
  ∃ l₁ l₂ μ ν : R[X], l₁.natDegree = 1 ∧ l₂.natDegree = 1 ∧ μ.natDegree = 1 ∧ ν.natDegree = 1 ∧
    ∃ G₀ A₀ H₀ B₀ : R[X], G = l₁.comp (G₀.comp μ) ∧ μ.comp A = A₀.comp l₂ ∧
      H = l₁.comp (H₀.comp ν) ∧ ν.comp B = B₀.comp l₂ ∧
      ((∃ (P : R[X]) (r : ℕ), r + n * P.natDegree = m ∧ G₀ = X ^ r * P ^ n ∧ A₀ = X ^ n ∧
          H₀ = X ^ n ∧ B₀ = X ^ r * P.comp (X ^ n)) ∨
        ∃ a : R, G₀ = dickson 1 (a ^ n) m ∧ A₀ = dickson 1 a n ∧
          H₀ = dickson 1 (a ^ m) n ∧ B₀ = dickson 1 a m)

/-- The normal forms of Ritt's second theorem, spelled out. -/
theorem isRittSolution_iff :
    IsRittSolution m n G A H B ↔
      ∃ l₁ l₂ μ ν : R[X], l₁.natDegree = 1 ∧ l₂.natDegree = 1 ∧ μ.natDegree = 1 ∧
        ν.natDegree = 1 ∧ ∃ G₀ A₀ H₀ B₀ : R[X], G = l₁.comp (G₀.comp μ) ∧
          μ.comp A = A₀.comp l₂ ∧ H = l₁.comp (H₀.comp ν) ∧ ν.comp B = B₀.comp l₂ ∧
          ((∃ (P : R[X]) (r : ℕ), r + n * P.natDegree = m ∧ G₀ = X ^ r * P ^ n ∧ A₀ = X ^ n ∧
              H₀ = X ^ n ∧ B₀ = X ^ r * P.comp (X ^ n)) ∨
            ∃ a : R, G₀ = dickson 1 (a ^ n) m ∧ A₀ = dickson 1 a n ∧
              H₀ = dickson 1 (a ^ m) n ∧ B₀ = dickson 1 a m) :=
  Iff.rfl

/-- The first normal form over a nontrivial ring, with trivial linear maps. The degrees are
`m = r + n deg P` and `n`. -/
theorem isRittSolution_X_pow [Nontrivial R] (n r : ℕ) (P : R[X]) :
    IsRittSolution (r + n * P.natDegree) n (X ^ r * P ^ n) (X ^ n) (X ^ n)
      (X ^ r * P.comp (X ^ n)) :=
  ⟨X, X, X, X, natDegree_X, natDegree_X, natDegree_X, natDegree_X, _, _, _, _, by simp, by simp,
    by simp, by simp, .inl ⟨P, r, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The second normal form over a nontrivial ring, with trivial linear maps. -/
theorem isRittSolution_dickson [Nontrivial R] (m n : ℕ) (a : R) :
    IsRittSolution m n (dickson 1 (a ^ n) m) (dickson 1 a n) (dickson 1 (a ^ m) n)
      (dickson 1 a m) :=
  ⟨X, X, X, X, natDegree_X, natDegree_X, natDegree_X, natDegree_X, _, _, _, _, by simp, by simp,
    by simp, by simp, .inr ⟨a, rfl, rfl, rfl, rfl⟩⟩

/-- A normal form stays one under an injective homomorphism of the coefficients. See
`TauCeti.isRittSolution_of_map` for a converse over fields, for `m > 2`, `G' ≠ 0` and `H' ≠ 0`. -/
theorem IsRittSolution.map {S : Type*} [CommRing S] {φ : R →+* S} (hφ : Function.Injective φ)
    (h : IsRittSolution m n G A H B) :
    IsRittSolution m n (G.map φ) (A.map φ) (H.map φ) (B.map φ) := by
  obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, G₀, A₀, H₀, B₀, rfl, hA, rfl, hB, h⟩ := h
  refine ⟨l₁.map φ, l₂.map φ, μ.map φ, ν.map φ, ?_, ?_, ?_, ?_, G₀.map φ, A₀.map φ, H₀.map φ,
    B₀.map φ, by simp only [map_comp], by simp only [← map_comp, hA], by simp only [map_comp],
    by simp only [← map_comp, hB], ?_⟩
  iterate 4 rwa [natDegree_map_eq_of_injective hφ]
  rcases h with ⟨P, r, hP, rfl, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨P.map φ, r, by rwa [natDegree_map_eq_of_injective hφ], by simp, by simp, by simp,
      by simp [map_comp]⟩
  · exact .inr ⟨φ a, by simp [map_dickson], by simp [map_dickson], by simp [map_dickson],
      by simp [map_dickson]⟩

/-- **The normal forms are solutions** (Schinzel, §1.4, Lemma 1): a quadruple in normal form
satisfies `G ∘ A = H ∘ B`. -/
theorem IsRittSolution.comp_eq (h : IsRittSolution m n G A H B) : G.comp A = H.comp B := by
  obtain ⟨l₁, l₂, μ, ν, -, -, -, -, G₀, A₀, H₀, B₀, rfl, hA, rfl, hB, h⟩ := h
  suffices h₀ : G₀.comp A₀ = H₀.comp B₀ by
    rw [comp_assoc, comp_assoc, hA, ← comp_assoc G₀, h₀, comp_assoc, comp_assoc, comp_assoc, hB]
  rcases h with ⟨P, r, -, rfl, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl, rfl⟩
  · rw [mul_comp, X_pow_comp, X_pow_comp, pow_comp, mul_pow, ← pow_mul, ← pow_mul, mul_comm r]
  · rw [dickson_one_comp_dickson_one, dickson_one_comp_dickson_one, mul_comm]

section NoZeroDivisors

variable [NoZeroDivisors R]

/-- **Normal forms are stable under linear changes of variables**, over a ring without zero
divisors: the outer polynomials may be
composed on the left with a common `l` of degree one, the inner ones on the right with a common `l'`
of degree one, and inverse linear maps may be inserted between `G` and `A` and between `H` and `B`.
Take `X` for the maps that are not changed. -/
theorem IsRittSolution.comp_linear (h : IsRittSolution m n G A H B) {l l' u u' v v' : R[X]}
    (hl : l.natDegree = 1) (hl' : l'.natDegree = 1) (hu : u.comp u' = X) (hv : v.comp v' = X) :
    IsRittSolution m n (l.comp (G.comp u)) (u'.comp (A.comp l')) (l.comp (H.comp v))
      (v'.comp (B.comp l')) := by
  obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, G₀, A₀, H₀, B₀, rfl, hA, rfl, hB, h⟩ := h
  have := Nontrivial.of_polynomial_ne (ne_zero_of_natDegree_gt hl.ge)
  have hdeg {p q : R[X]} (h : p.comp q = X) : p.natDegree = 1 :=
    Nat.eq_one_of_mul_eq_one_right (by rw [← natDegree_comp, h, natDegree_X])
  refine ⟨l.comp l₁, l₂.comp l', μ.comp u, ν.comp v, by rw [natDegree_comp, hl, hl₁],
    by rw [natDegree_comp, hl₂, hl'], by rw [natDegree_comp, hμ, hdeg hu],
    by rw [natDegree_comp, hν, hdeg hv], G₀, A₀, H₀, B₀, by simp only [comp_assoc], ?_,
    by simp only [comp_assoc], ?_, h⟩
  · rw [comp_assoc, ← comp_assoc u, hu, X_comp, ← comp_assoc, hA, comp_assoc]
  · rw [comp_assoc, ← comp_assoc v, hv, X_comp, ← comp_assoc, hB, comp_assoc]

/-- Over a ring without zero divisors, in a normal form for the degrees `m` and `n`, the polynomial
`A` has degree `n`. -/
theorem IsRittSolution.natDegree_left_inner (h : IsRittSolution m n G A H B) :
    A.natDegree = n := by
  obtain ⟨l₁, l₂, μ, ν, -, hl₂, hμ, -, G₀, A₀, H₀, B₀, -, hA, -, -, h⟩ := h
  have := Nontrivial.of_polynomial_ne (ne_zero_of_natDegree_gt hl₂.ge)
  have := congrArg natDegree hA
  rw [natDegree_comp, natDegree_comp, hμ, hl₂, one_mul, mul_one] at this
  rcases h with ⟨P, r, -, -, rfl, -, -⟩ | ⟨a, -, rfl, -, -⟩ <;> simpa using this

/-- Over a ring without zero divisors, in a normal form for the degrees `m` and `n`, the polynomial
`H` has degree `n`. -/
theorem IsRittSolution.natDegree_right_outer (h : IsRittSolution m n G A H B) :
    H.natDegree = n := by
  obtain ⟨l₁, l₂, μ, ν, hl₁, -, -, hν, G₀, A₀, H₀, B₀, -, -, rfl, -, h⟩ := h
  have := Nontrivial.of_polynomial_ne (ne_zero_of_natDegree_gt hl₁.ge)
  rw [natDegree_comp, natDegree_comp, hl₁, hν, one_mul, mul_one]
  rcases h with ⟨P, r, -, -, -, rfl, -⟩ | ⟨a, -, -, rfl, -⟩ <;> simp

/-- Over a ring without zero divisors, in a normal form for the degrees `m` and `n`, the polynomial
`G` has degree `m` unless it is constant, as it is in the first normal form with `P = 0` and
`n ≠ 0`. -/
theorem IsRittSolution.natDegree_left_outer (h : IsRittSolution m n G A H B)
    (hG : G.natDegree ≠ 0) : G.natDegree = m := by
  obtain ⟨l₁, l₂, μ, ν, hl₁, -, hμ, -, G₀, A₀, H₀, B₀, rfl, -, -, -, h⟩ := h
  have := Nontrivial.of_polynomial_ne (ne_zero_of_natDegree_gt hl₁.ge)
  rw [natDegree_comp, natDegree_comp, hl₁, hμ, one_mul, mul_one] at hG ⊢
  rcases h with ⟨P, r, hP, rfl, -, -, -⟩ | ⟨a, rfl, -, -, -⟩
  · have hP0 : P ^ n ≠ 0 := by rintro h0; simp [h0] at hG
    rw [natDegree_X_pow_mul _ hP0, natDegree_pow, add_comm, hP]
  · simp

/-- Over a ring without zero divisors, in a normal form for the degrees `m` and `n ≠ 0`, the
polynomial `B` has degree `m` unless `G` is constant. For `n = 0` this fails: in the first normal
form with `P = X - 1` and `r = m ≥ 1`, `G = X ^ m` is not constant and `B = 0`. -/
theorem IsRittSolution.natDegree_right_inner (h : IsRittSolution m n G A H B) (hn : n ≠ 0)
    (hG : G.natDegree ≠ 0) : B.natDegree = m := by
  have := congrArg natDegree h.comp_eq
  rw [natDegree_comp, natDegree_comp, h.natDegree_left_outer hG, h.natDegree_left_inner,
    h.natDegree_right_outer, mul_comm] at this
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) this).symm

end NoZeroDivisors

end CommRing

section Field

variable {F L : Type*} [Field F] [Field L] {φ : F →+* L} {m n : ℕ} {G A H B : F[X]}

/-- **Normal forms from two of the four polynomials**: if `G ∘ A = H ∘ B`, and `A` and `H` are the
power `X ^ n` up to linear maps, with `n` nonzero in `F`, then the quadruple is in normal form for
the degrees `deg G` and `n`. The proof produces the first of the two normal forms. -/
theorem isRittSolution_of_comp_eq_of_eq_comp_X_pow {u v u' v' : F[X]} (hu : u.natDegree = 1)
    (hv : v.natDegree = 1) (hu' : u'.natDegree = 1) (hv' : v'.natDegree = 1) (hn : (n : F) ≠ 0)
    (hA : A = u.comp ((X ^ n).comp v)) (hH : H = u'.comp ((X ^ n).comp v'))
    (h : G.comp A = H.comp B) : IsRittSolution G.natDegree n G A H B := by
  obtain ⟨μ, hμ, huμ, hμu⟩ := exists_comp_eq_X_of_natDegree_eq_one hu
  obtain ⟨w, -, hvw, hwv⟩ := exists_comp_eq_X_of_natDegree_eq_one hv
  obtain ⟨t, ht, hut, htu⟩ := exists_comp_eq_X_of_natDegree_eq_one hu'
  -- after linear changes of variables the equation is `G₀ ∘ X ^ n = X ^ n ∘ B₀`
  obtain ⟨r, P, hG₀, hB₀⟩ : ∃ (r : ℕ) (P : F[X]), t.comp (G.comp u) = X ^ r * P ^ n ∧
      v'.comp (B.comp w) = X ^ r * P.comp (X ^ n) := by
    refine exists_eq_X_pow_mul_of_comp_X_pow_eq hn ?_
    calc (t.comp (G.comp u)).comp (X ^ n)
        = t.comp ((G.comp (u.comp ((X ^ n).comp v))).comp w) := by
          simp only [comp_assoc, hvw, comp_X]
      _ = (t.comp u').comp ((X ^ n).comp (v'.comp (B.comp w))) := by
        rw [← hA, h, hH]
        simp only [comp_assoc]
      _ = (X ^ n).comp (v'.comp (B.comp w)) := by rw [htu, X_comp]
  have hdeg : G.natDegree = (X ^ r * P ^ n).natDegree := by
    rw [← hG₀, natDegree_comp, natDegree_comp, ht, hu, one_mul, mul_one]
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  -- for `P = 0` the exponent `r` is arbitrary, and `r = 0` gives the degree of `G = 0`
  wlog hP : P = 0 → r = 0 generalizing r
  · obtain ⟨rfl, -⟩ := Classical.not_imp.mp hP
    exact this 0 (by simpa [hn0] using hG₀) (by simpa using hB₀) (by simpa [hn0] using hdeg)
      fun _ ↦ rfl
  refine ⟨u', v, μ, v', hu', hv, hμ, hv', _, _, _, _, ?_, ?_, hH, ?_,
    .inl ⟨P, r, ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [← hG₀, comp_assoc, comp_assoc, huμ, comp_X, ← comp_assoc, hut, X_comp]
  · rw [hA, ← comp_assoc, hμu, X_comp]
  · rw [← hB₀, comp_assoc, comp_assoc, hwv, comp_X]
  · rcases eq_or_ne P 0 with rfl | hP0
    · simp [hdeg, hP rfl, hn0]
    · rw [hdeg, natDegree_X_pow_mul _ (pow_ne_zero n hP0), natDegree_pow, add_comm]

/-- Descent for the first normal form, if `H' ≠ 0` and `G ∘ A = H ∘ B`: of the four equations over
`L`, those for `A` and `H` suffice. -/
private theorem isRittSolution_of_map_X_pow {l₁ l₂ μ ν : L[X]} (hl₁ : l₁.natDegree = 1)
    (hl₂ : l₂.natDegree = 1) (hμ : μ.natDegree = 1) (hν : ν.natDegree = 1)
    (hH' : derivative H ≠ 0) (hA : μ.comp (A.map φ) = (X ^ n).comp l₂)
    (hH : H.map φ = l₁.comp ((X ^ n).comp ν)) (h : G.comp A = H.comp B) :
    IsRittSolution G.natDegree n G A H B := by
  have hnF : (n : F) ≠ 0 := fun h0 ↦ hH' <| map_injective φ φ.injective <| by
    have h0' : (n : L) = 0 := by simpa using congrArg φ h0
    rw [← derivative_map, hH, derivative_comp, derivative_comp, derivative_X_pow, h0']
    simp
  obtain ⟨μ', hμ', -, hμ'μ⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ
  replace hA : A.map φ = μ'.comp ((X ^ n).comp l₂) := by rw [← hA, ← comp_assoc, hμ'μ, X_comp]
  obtain ⟨u, v, hu, hv, hA'⟩ := exists_eq_comp_X_pow_comp_of_map_eq hμ' hl₂ hnF hA
  obtain ⟨u', v', hu', hv', hH''⟩ := exists_eq_comp_X_pow_comp_of_map_eq hl₁ hν hnF hH
  exact isRittSolution_of_comp_eq_of_eq_comp_X_pow hu hv hu' hv' hnF hA' hH'' h

/-- If `G' ≠ 0` and `G` is a Dickson polynomial `D_m(X, a)` with `m ≥ 1` up to outer and inner
polynomials over `L`, then `m` is nonzero in `F`, since `D_m(X, a)' = m E_{m - 1}(X, a)`. -/
private theorem natCast_ne_zero_of_map_eq_comp_dickson_comp {l μ : L[X]} {a : L} (hm : m ≠ 0)
    (hG' : derivative G ≠ 0) (hG : G.map φ = l.comp ((dickson 1 a m).comp μ)) : (m : F) ≠ 0 := by
  refine fun h0 ↦ hG' <| map_injective φ φ.injective ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h0' : (m + 1 : L[X]) = 0 := by simpa using congrArg (C.comp φ) h0
  rw [← derivative_map, hG, derivative_comp, derivative_comp, derivative_dickson_one_add_one, h0']
  simp

/-- If `μ ∘ A = D_n(X, k ^ 2 x) ∘ k (X + β)` and `μ'` is a left inverse of `μ`, then
`A = μ' ∘ k ^ n X ∘ D_n(X, x) ∘ (X + β)`: homogeneity moves the scaling by `k` to the outside. -/
private theorem eq_comp_dickson_comp_X_add_C_of_comp_eq {μ μ' A : L[X]} {k x β : L}
    (hμ : μ'.comp μ = X) (h : μ.comp A = (dickson 1 (k ^ 2 * x) n).comp (C k * (X + C β))) :
    A = (μ'.comp (C (k ^ n) * X)).comp ((dickson 1 x n).comp (X + C β)) := by
  calc A = μ'.comp (μ.comp A) := by rw [← comp_assoc, hμ, X_comp]
    _ = _ := by
      rw [h]
      simp only [comp_assoc, dickson_sq_mul_comp_C_mul, mul_comp, C_comp, X_comp]

/-- Descent for the second normal form, if `m ≥ 3`, `n ≠ 0` and `G' ≠ 0`. -/
private theorem isRittSolution_of_map_dickson {l₁ l₂ μ ν : L[X]} {a : L} (hm : 3 ≤ m) (hn : n ≠ 0)
    (hl₁ : l₁.natDegree = 1) (hl₂ : l₂.natDegree = 1) (hμ : μ.natDegree = 1)
    (hν : ν.natDegree = 1) (hG' : derivative G ≠ 0)
    (hG : G.map φ = l₁.comp ((dickson 1 (a ^ n) m).comp μ))
    (hA : μ.comp (A.map φ) = (dickson 1 a n).comp l₂)
    (hH : H.map φ = l₁.comp ((dickson 1 (a ^ m) n).comp ν))
    (hB : ν.comp (B.map φ) = (dickson 1 a m).comp l₂) : IsRittSolution m n G A H B := by
  have hmF := natCast_ne_zero_of_map_eq_comp_dickson_comp (by omega) hG' hG
  -- write `l₂ = k (X + β)` and `a = k ^ 2 x`, and move the scaling by `k` to the outside
  obtain ⟨k, hk, β, rfl⟩ := exists_eq_C_mul_X_add_C_of_natDegree_eq_one hl₂
  obtain ⟨x, rfl⟩ : ∃ x, a = k ^ 2 * x := ⟨a / k ^ 2, by field_simp⟩
  have hpow (y : L) (i : ℕ) : (k ^ 2 * y) ^ i = (k ^ i) ^ 2 * y ^ i := by ring
  have hkm := pow_ne_zero m hk
  have hkn := pow_ne_zero n hk
  have hlin {l : L[X]} (hl : l.natDegree = 1) {c : L} (hc : c ≠ 0) :
      (l.comp (C c * X)).natDegree = 1 := by rw [natDegree_comp, hl, natDegree_C_mul_X _ hc]
  obtain ⟨μ', hμ', hμμ', hμ'μ⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ
  obtain ⟨ν', hν', hνν', hν'ν⟩ := exists_comp_eq_X_of_natDegree_eq_one hν
  replace hA := eq_comp_dickson_comp_X_add_C_of_comp_eq hμ'μ hA
  replace hB := eq_comp_dickson_comp_X_add_C_of_comp_eq hν'ν hB
  -- `B` determines the parameter `e` and the inner linear map `X + b` over `F`
  obtain ⟨u, e, b, huφ, rfl, rfl, hB'⟩ :=
    exists_eq_comp_dickson_comp_X_add_C_of_map_eq (hlin hν' hkm) hm hmF hB
  -- so `A` is `D_n(X, e) ∘ (X + b)` up to an outer linear map `t`
  obtain ⟨t, htφ, hA'⟩ := exists_eq_comp_of_map_eq_comp_map (φ := φ) (p := A)
    (q := (dickson 1 e n).comp (X + C b)) (u := μ'.comp (C (k ^ n) * X))
    (by simpa [natDegree_comp]) (by rw [hA, map_comp, map_dickson]; simp)
  have hμt : μ.comp (t.map φ) = C (k ^ n) * X := by rw [htφ, ← comp_assoc, hμμ', X_comp]
  have hνu : ν.comp (u.map φ) = C (k ^ m) * X := by rw [huφ, ← comp_assoc, hνν', X_comp]
  -- and `G`, `H` are Dickson polynomials up to linear maps, with one outer linear map `s`
  obtain ⟨s, hsφ, hG₁⟩ := exists_eq_comp_of_map_eq_comp_map (φ := φ) (p := G.comp t)
    (q := dickson 1 (e ^ n) m) (u := l₁.comp (C ((k ^ n) ^ m) * X))
    (by rw [natDegree_dickson]; omega) (by
      simp only [Polynomial.map_comp, hG, comp_assoc, hμt, hpow, dickson_sq_mul_comp_C_mul, comp_X,
        map_dickson, map_pow φ, mul_comp, C_comp, X_comp])
  have hH₁ : H.comp u = s.comp (dickson 1 (e ^ m) n) := map_injective φ φ.injective <| by
    simp only [Polynomial.map_comp, hH, hsφ, comp_assoc, hνu, hpow, dickson_sq_mul_comp_C_mul,
      comp_X, map_dickson, map_pow φ, mul_comp, C_comp, X_comp, pow_right_comm k m n]
  have hs : s.natDegree = 1 := by rw [← natDegree_map φ, hsφ, hlin hl₁ (pow_ne_zero m hkn)]
  obtain ⟨t', -, htt', ht't⟩ := exists_comp_eq_X_of_natDegree_eq_one
    (l := t) (by rw [← natDegree_map φ, htφ, hlin hμ' hkn])
  obtain ⟨u', -, huu', hu'u⟩ := exists_comp_eq_X_of_natDegree_eq_one
    (l := u) (by rw [← natDegree_map φ, huφ, hlin hν' hkm])
  have hG₂ : G = s.comp ((dickson 1 (e ^ n) m).comp t') := by
    rw [← comp_assoc, ← hG₁, comp_assoc, htt', comp_X]
  have hH₂ : H = s.comp ((dickson 1 (e ^ m) n).comp u') := by
    rw [← comp_assoc, ← hH₁, comp_assoc, huu', comp_X]
  rw [hG₂, hA', hH₂, hB']
  exact (isRittSolution_dickson m n e).comp_linear hs (natDegree_X_add_C b) ht't hu'u

/-- **Descent of the normal forms of Ritt's second theorem** (Schinzel, §1.4, Lemma 2): let `m > 2`
and let `φ : F → L` be a homomorphism of fields. If `G' ≠ 0`, `H' ≠ 0` and the images of
`(G, A, H, B)` over `L` are in normal form, then `(G, A, H, B)` is in normal form over `F`. This
covers the case `m > n > 1` of Ritt's second theorem; no condition on `n` is needed, and the degrees
`m` and `n` need not be coprime. -/
theorem isRittSolution_of_map (φ : F →+* L) (hm : 2 < m) (hG : derivative G ≠ 0)
    (hH : derivative H ≠ 0) (h : IsRittSolution m n (G.map φ) (A.map φ) (H.map φ) (B.map φ)) :
    IsRittSolution m n G A H B := by
  have hcomp : G.comp A = H.comp B := map_injective φ φ.injective <| by
    simpa only [map_comp] using h.comp_eq
  have hGm : G.natDegree = m := (natDegree_map φ).symm.trans <| h.natDegree_left_outer <| by
    rw [natDegree_map]
    exact fun h0 ↦ hG (derivative_of_natDegree_zero h0)
  have hn : n ≠ 0 := fun h0 ↦ hH <| derivative_of_natDegree_zero <| by
    rw [← natDegree_map φ, h.natDegree_right_outer, h0]
  obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, G₀, A₀, H₀, B₀, hG₀, hA₀, hH₀, hB₀, h⟩ := h
  rcases h with ⟨P, r, -, rfl, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl, rfl⟩
  · exact hGm ▸ isRittSolution_of_map_X_pow hl₁ hl₂ hμ hν hH hA₀ hH₀ hcomp
  · exact isRittSolution_of_map_dickson hm hn hl₁ hl₂ hμ hν hG hG₀ hA₀ hH₀ hB₀

end Field

end TauCeti
