/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Polynomial.Comp.Translation
import TauCeti.Algebra.Polynomial.Comp.XPow
import TauCeti.Algebra.Polynomial.Degree.Comp
import TauCeti.Algebra.Polynomial.Degree.NextCoeff
import TauCeti.RingTheory.Polynomial.Dickson
import TauCeti.RingTheory.Polynomial.Dickson.Composition

/-!
# The normal forms of Ritt's second theorem

Ritt's second theorem describes the solutions of `G ∘ A = H ∘ B` in polynomials over a field with
`deg G = deg B = m`, `deg A = deg H = n` coprime, `m > n > 1`, `G' ≠ 0` and `H' ≠ 0`: up to
polynomials of degree one, they are `X ^ r P ^ n ∘ X ^ n = X ^ n ∘ X ^ r P(X ^ n)` and
`D_m(X, a ^ n) ∘ D_n(X, a) = D_n(X, a ^ m) ∘ D_m(X, a)`, for the Dickson polynomials `D_k(X, a)` of
the first kind. The conditions on the derivatives are automatic in characteristic zero and needed in
positive characteristic.

This file defines these normal forms and proves that they are solutions. It also proves that, for
`m > 2`, `n > 1`, `G' ≠ 0` and `H' ≠ 0`, a quadruple over a field `F` is in normal form if it is so
over a larger field. This reduces Ritt's second theorem to algebraically closed fields.

## Main definitions

* `TauCeti.IsRittSolution m n G A H B`: the quadruple `(G, A, H, B)` is in one of the two normal
  forms, up to polynomials of degree one.

## Main results

* `TauCeti.IsRittSolution.comp_eq`: a normal form satisfies `G ∘ A = H ∘ B`.
* `TauCeti.IsRittSolution.comp_linear`: normal forms are stable under linear changes of variables.
* `TauCeti.IsRittSolution.natDegree_left_inner`, `TauCeti.IsRittSolution.natDegree_right_outer`: in
  a normal form, `A` and `H` have degree `n`.
* `TauCeti.IsRittSolution.natDegree_left_outer`, `TauCeti.IsRittSolution.natDegree_right_inner`: if
  `G` is not constant, then `G` has degree `m`, and so has `B` for `n ≠ 0`.
* `TauCeti.isRittSolution_of_comp_eq_of_eq_comp_X_pow`: if `G ∘ A = H ∘ B`, and `A` and `H` are the
  power `X ^ n` up to linear maps, with `n` nonzero in the field, then the quadruple is in normal
  form.
* `TauCeti.isRittSolution_of_map`: normal forms descend along homomorphisms of fields, for `m > 2`,
  `n > 1`, `G' ≠ 0` and `H' ≠ 0`.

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
  `POLY/Composition/RittSecond.lean` and `POLY/Composition/Descent.lean`, is a prior formalization
  of the normal forms, their sufficiency and their descent. The definition `IsRittSolution` is the
  one given there. The descent there also works over `F` directly, and brings linear outer factors,
  inner translations and the parameter of the Dickson polynomials down to `F` in the same way. In
  the first normal form it descends `P` as well, where the proof here solves
  `G ∘ X ^ n = X ^ n ∘ B` over `F`.
-/

public section

open Polynomial

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R] {m n : ℕ} {G A H B : R[X]}

/-- The **normal forms of Ritt's second theorem** for the equation `G ∘ A = H ∘ B` with
`deg G = deg B = m` and `deg A = deg H = n`. Up to polynomials `l₁`, `l₂`, `μ`, `ν` of degree one,
placed as in `G = l₁ ∘ G₀ ∘ μ`, `μ ∘ A = A₀ ∘ l₂`, `H = l₁ ∘ H₀ ∘ ν`, `ν ∘ B = B₀ ∘ l₂`, the
quadruple `(G₀, A₀, H₀, B₀)` is either `(X ^ r P ^ n, X ^ n, X ^ n, X ^ r P(X ^ n))` with
`r + n deg P = m`, or `(D_m(X, a ^ n), D_n(X, a), D_n(X, a ^ m), D_m(X, a))` for the Dickson
polynomials `D_k(X, a) = dickson 1 a k` of the first kind. -/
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

/-- The first normal form, with trivial linear maps. -/
theorem isRittSolution_X_pow [Nontrivial R] (n r : ℕ) (P : R[X]) :
    IsRittSolution (r + n * P.natDegree) n (X ^ r * P ^ n) (X ^ n) (X ^ n)
      (X ^ r * P.comp (X ^ n)) :=
  ⟨X, X, X, X, natDegree_X, natDegree_X, natDegree_X, natDegree_X, _, _, _, _, by simp, by simp,
    by simp, by simp, .inl ⟨P, r, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The second normal form, with trivial linear maps. -/
theorem isRittSolution_dickson [Nontrivial R] (m n : ℕ) (a : R) :
    IsRittSolution m n (dickson 1 (a ^ n) m) (dickson 1 a n) (dickson 1 (a ^ m) n)
      (dickson 1 a m) :=
  ⟨X, X, X, X, natDegree_X, natDegree_X, natDegree_X, natDegree_X, _, _, _, _, by simp, by simp,
    by simp, by simp, .inr ⟨a, rfl, rfl, rfl, rfl⟩⟩

/-- A normal form stays one under an injective homomorphism of the coefficients. See
`TauCeti.isRittSolution_of_map` for the converse. -/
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
  · rw [dickson_one_comp, dickson_one_comp, mul_comm]

section NoZeroDivisors

variable [NoZeroDivisors R]

/-- **Normal forms are stable under linear changes of variables**: the outer polynomials may be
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

/-- In a normal form for the degrees `m` and `n`, the polynomial `A` has degree `n`. -/
theorem IsRittSolution.natDegree_left_inner (h : IsRittSolution m n G A H B) :
    A.natDegree = n := by
  obtain ⟨l₁, l₂, μ, ν, -, hl₂, hμ, -, G₀, A₀, H₀, B₀, -, hA, -, -, h⟩ := h
  have := Nontrivial.of_polynomial_ne (ne_zero_of_natDegree_gt hl₂.ge)
  have := congrArg natDegree hA
  rw [natDegree_comp, natDegree_comp, hμ, hl₂, one_mul, mul_one] at this
  rcases h with ⟨P, r, -, -, rfl, -, -⟩ | ⟨a, -, rfl, -, -⟩ <;> simpa using this

/-- In a normal form for the degrees `m` and `n`, the polynomial `H` has degree `n`. -/
theorem IsRittSolution.natDegree_right_outer (h : IsRittSolution m n G A H B) :
    H.natDegree = n := by
  obtain ⟨l₁, l₂, μ, ν, hl₁, -, -, hν, G₀, A₀, H₀, B₀, -, -, rfl, -, h⟩ := h
  have := Nontrivial.of_polynomial_ne (ne_zero_of_natDegree_gt hl₁.ge)
  rw [natDegree_comp, natDegree_comp, hl₁, hν, one_mul, mul_one]
  rcases h with ⟨P, r, -, -, -, rfl, -⟩ | ⟨a, -, -, rfl, -⟩ <;> simp

/-- In a normal form for the degrees `m` and `n`, the polynomial `G` has degree `m` unless it is
constant, as it is in the first normal form with `P = 0`. -/
theorem IsRittSolution.natDegree_left_outer (h : IsRittSolution m n G A H B)
    (hG : G.natDegree ≠ 0) : G.natDegree = m := by
  obtain ⟨l₁, l₂, μ, ν, hl₁, -, hμ, -, G₀, A₀, H₀, B₀, rfl, -, -, -, h⟩ := h
  have := Nontrivial.of_polynomial_ne (ne_zero_of_natDegree_gt hl₁.ge)
  rw [natDegree_comp, natDegree_comp, hl₁, hμ, one_mul, mul_one] at hG ⊢
  rcases h with ⟨P, r, hP, rfl, -, -, -⟩ | ⟨a, rfl, -, -, -⟩
  · have hP0 : P ^ n ≠ 0 := by rintro h0; simp [h0] at hG
    rw [natDegree_X_pow_mul _ hP0, natDegree_pow, add_comm, hP]
  · simp

/-- In a normal form for the degrees `m` and `n ≠ 0`, the polynomial `B` has degree `m` unless `G`
is constant. For `n = 0` this fails: `B = 0` for `P = X - 1` and every `r`. -/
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

/-- If the image over `L` of a polynomial `p` over `F` is `u ∘ q` with `u` of degree one and `q`
nonconstant over `F`, then `u` has coefficients in `F`, and `p = u ∘ q` over `F`. -/
private theorem exists_eq_comp_of_map_eq {p q : F[X]} (hq : q.natDegree ≠ 0) {u : L[X]}
    (hu : u.natDegree = 1) (h : p.map φ = u.comp (q.map φ)) :
    ∃ u' : F[X], u'.map φ = u ∧ u'.natDegree = 1 ∧ p = u'.comp q := by
  obtain ⟨c, -, d, rfl⟩ := natDegree_eq_one.mp hu
  have hcoeff (i : ℕ) : φ (p.coeff i) = c * φ (q.coeff i) + (C d).coeff i := by
    rw [← coeff_map, h]
    simp
  have hq0 : φ q.leadingCoeff ≠ 0 :=
    (map_ne_zero φ).mpr (leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hq))
  obtain ⟨c, rfl⟩ : ∃ c', φ c' = c := by
    refine ⟨p.coeff q.natDegree / q.leadingCoeff, ?_⟩
    rw [map_div₀, hcoeff, coeff_C, ite_eq_right hq, add_zero, coeff_natDegree,
      mul_div_cancel_right₀ _ hq0]
  obtain ⟨d, rfl⟩ : ∃ d', φ d' = d :=
    ⟨p.coeff 0 - c * q.coeff 0, by rw [map_sub, map_mul, hcoeff, coeff_C_zero, add_sub_cancel_left]⟩
  have hmap : (C c * X + C d).map φ = C (φ c) * X + C (φ d) := by simp
  exact ⟨C c * X + C d, hmap, by rw [← natDegree_map φ, hmap, hu],
    map_injective φ φ.injective (by rw [h, map_comp, hmap])⟩

/-- Rescaling the variable keeps the degree of a linear polynomial. -/
private theorem natDegree_comp_C_pow_mul_X {l : L[X]} (hl : l.natDegree = 1) {k : L} (hk : k ≠ 0)
    (i : ℕ) : (l.comp (C (k ^ i) * X)).natDegree = 1 := by
  rw [natDegree_comp, hl, natDegree_C_mul_X _ (pow_ne_zero i hk)]

/-- Inner translations descend through an outer linear map: if the image of `p` over `L` is
`w ∘ q ∘ (X + β)` with `w` of degree one, where `q` has degree at least two, nonzero in `F`, and no
subleading term, then `β` comes from `F`. -/
private theorem exists_map_eq_of_map_eq_comp_comp_X_add_C {p : F[X]} {w q : L[X]} {β : L}
    (hw : w.natDegree = 1) (hq : 2 ≤ q.natDegree) (hqF : (q.natDegree : F) ≠ 0)
    (hnext : q.nextCoeff = 0) (h : p.map φ = w.comp (q.comp (X + C β))) : ∃ b, φ b = β := by
  rw [← comp_assoc] at h
  refine exists_map_eq_of_map_eq_comp_X_add_C ?_ (by rw [nextCoeff_comp _ hq, hnext, mul_zero]) h
  rwa [← natDegree_map φ, h, natDegree_comp, natDegree_comp, hw, natDegree_X_add_C, one_mul,
    mul_one]

/-- If the image of `p` over `L` is a power `X ^ n` up to linear maps, with `n ≥ 2` nonzero in `F`,
then `p` is `X ^ n` up to linear maps over `F`. -/
private theorem exists_eq_comp_X_pow_comp {p : F[X]} {u v : L[X]} (hu : u.natDegree = 1)
    (hv : v.natDegree = 1) (hn : 2 ≤ n) (hnF : (n : F) ≠ 0)
    (h : p.map φ = u.comp ((X ^ n).comp v)) :
    ∃ u' v' : F[X], u'.natDegree = 1 ∧ v'.natDegree = 1 ∧ p = u'.comp ((X ^ n).comp v') := by
  -- `v = k (X + β)`
  obtain ⟨k, hk, c, rfl⟩ := natDegree_eq_one.mp hv
  obtain ⟨β, rfl⟩ : ∃ β, c = k * β := ⟨c / k, by field_simp⟩
  replace h : p.map φ = (u.comp (C (k ^ n) * X)).comp ((X ^ n).comp (X + C β)) := by
    rw [h, comp_assoc]
    simp [mul_pow, ← mul_add]
  have hu' := natDegree_comp_C_pow_mul_X hu hk n
  have hnext : (X ^ n : L[X]).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simp; omega), natDegree_X_pow, coeff_X_pow,
      ite_eq_right (by omega)]
  obtain ⟨b, rfl⟩ := exists_map_eq_of_map_eq_comp_comp_X_add_C hu' (by simpa) (by simpa) hnext h
  obtain ⟨u', -, hu'', rfl⟩ := exists_eq_comp_of_map_eq (q := (X ^ n).comp (X + C b))
    (by simp; omega) hu' (by rw [h]; simp)
  exact ⟨u', X + C b, hu'', natDegree_X_add_C b, rfl⟩

/-- Normalizing the inner linear map of a Dickson polynomial to a translation: the scaling
`X ↦ k X` turns the parameter `k ^ 2 x` into `x`. -/
private theorem comp_dickson_comp_C_mul_X_add_C (l : L[X]) (k x β : L) (j : ℕ) :
    l.comp ((dickson 1 (k ^ 2 * x) j).comp (C k * (X + C β))) =
      (l.comp (C (k ^ j) * X)).comp ((dickson 1 x j).comp (X + C β)) := by
  rw [show C k * (X + C β) = (C k * X).comp (X + C β) by simp, ← comp_assoc _ _ (X + C β),
    dickson_sq_mul_comp_C_mul_X, comp_assoc]
  simp

/-- If the image of `p` over `L` is a Dickson polynomial `D_m(X, a)` up to linear maps, with
`m ≥ 3` nonzero in `F`, then `p` is a Dickson polynomial up to linear maps over `F`. The parameter
and the inner linear map are determined up to scaling `X`. -/
private theorem exists_eq_comp_dickson_comp {p : F[X]} {u v : L[X]} {a : L}
    (hu : u.natDegree = 1) (hv : v.natDegree = 1) (hm : 3 ≤ m) (hmF : (m : F) ≠ 0)
    (h : p.map φ = u.comp ((dickson 1 a m).comp v)) :
    ∃ (u' : F[X]) (b e : F) (k : L), u'.map φ = u.comp (C (k ^ m) * X) ∧ u'.natDegree = 1 ∧
      k ≠ 0 ∧ k ^ 2 * φ e = a ∧ v = C k * (X + C (φ b)) ∧
      p = u'.comp ((dickson 1 e m).comp (X + C b)) := by
  obtain ⟨k, hk, c, rfl⟩ := natDegree_eq_one.mp hv
  obtain ⟨β, rfl⟩ : ∃ β, c = k * β := ⟨c / k, by field_simp⟩
  have hβ (β : L) : C k * X + C (k * β) = C k * (X + C β) := by rw [C_mul, mul_add]
  -- normalize the inner linear map to a translation, changing the parameter
  obtain ⟨a, rfl⟩ : ∃ a', a = k ^ 2 * a' := ⟨a / k ^ 2, by field_simp⟩
  rw [hβ, comp_dickson_comp_C_mul_X_add_C] at h
  have hw := natDegree_comp_C_pow_mul_X hu hk m
  generalize hwu : u.comp (C (k ^ m) * X) = w at h hw
  obtain ⟨b, rfl⟩ := exists_map_eq_of_map_eq_comp_comp_X_add_C hw
    (by rw [natDegree_dickson]; omega) (by rwa [natDegree_dickson]) (nextCoeff_dickson 1 a m) h
  -- the parameter is a quotient of coefficients of `p(X - b)`
  have hpb : (p.comp (X - C b)).map φ = w.comp (dickson 1 a m) := by
    rw [map_comp, h, comp_assoc, comp_assoc]
    simp
  obtain ⟨c, hc, d, rfl⟩ := natDegree_eq_one.mp hw
  have hcoeff (j : ℕ) (hj : j ≠ 0) :
      φ ((p.comp (X - C b)).coeff j) = c * (dickson 1 a m).coeff j := by
    rw [← coeff_map, hpb]
    simp [coeff_C, hj]
  have hc₁ := hcoeff m (by omega)
  have hc₂ := hcoeff (m - 2) (by omega)
  rw [coeff_dickson_self 1 a (by omega), mul_one] at hc₁
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  rw [Nat.add_sub_cancel, coeff_dickson_add_two] at hc₂
  have hmL := (map_ne_zero φ).mpr hmF
  rw [map_natCast] at hmL
  obtain ⟨e, rfl⟩ : ∃ e, φ e = a := by
    refine ⟨-(p.comp (X - C b)).coeff j / ((j + 2 : ℕ) * (p.comp (X - C b)).coeff (j + 2)), ?_⟩
    rw [map_div₀, map_neg, map_mul, map_natCast, hc₁, hc₂]
    field_simp
    push_cast
    ring
  obtain ⟨u', hu', hu'', rfl⟩ := exists_eq_comp_of_map_eq
    (q := (dickson 1 e (j + 2)).comp (X + C b))
    (by rw [natDegree_comp, natDegree_dickson, natDegree_X_add_C]; omega)
    hw (by rw [h, map_comp, map_dickson]; simp)
  exact ⟨u', b, e, k, hu'.trans hwu.symm, hu'', hk, rfl, hβ _, rfl⟩

/-- **Normal forms from two of the four polynomials**: if `G ∘ A = H ∘ B`, and `A` and `H` are the
power `X ^ n` up to linear maps, with `n` nonzero in `F`, then the quadruple is in normal form. The
proof produces the first of the two normal forms. -/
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

/-- Descent for the first normal form. -/
private theorem isRittSolution_of_map_X_pow {l₁ l₂ μ ν P : L[X]} {r : ℕ} (hn : 2 ≤ n)
    (hl₁ : l₁.natDegree = 1) (hl₂ : l₂.natDegree = 1) (hμ : μ.natDegree = 1)
    (hν : ν.natDegree = 1) (hG' : derivative G ≠ 0) (hH' : derivative H ≠ 0)
    (hP : r + n * P.natDegree = m) (hG : G.map φ = l₁.comp ((X ^ r * P ^ n).comp μ))
    (hA : μ.comp (A.map φ) = (X ^ n).comp l₂) (hH : H.map φ = l₁.comp ((X ^ n).comp ν))
    (h : G.comp A = H.comp B) : IsRittSolution m n G A H B := by
  have hnF : (n : F) ≠ 0 := fun h0 ↦ hH' <| map_injective φ φ.injective <| by
    have : (n : L) = 0 := by rw [← map_natCast φ, h0, map_zero]
    rw [← derivative_map, hH, derivative_comp, derivative_comp, derivative_X_pow, this]
    simp
  have hP0 : P ≠ 0 := by
    rintro rfl
    refine hG' <| map_injective φ φ.injective ?_
    rw [← derivative_map, hG]
    simp [show n ≠ 0 by omega]
  have hGm : G.natDegree = m := by
    rw [← natDegree_map φ, hG, natDegree_comp, natDegree_comp, hl₁, hμ, one_mul, mul_one,
      natDegree_X_pow_mul _ (pow_ne_zero n hP0), natDegree_pow, add_comm, hP]
  obtain ⟨μ', hμ', -, hμ'μ⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ
  replace hA : A.map φ = μ'.comp ((X ^ n).comp l₂) := by rw [← hA, ← comp_assoc, hμ'μ, X_comp]
  obtain ⟨u, v, hu, hv, hA'⟩ := exists_eq_comp_X_pow_comp hμ' hl₂ hn hnF hA
  obtain ⟨u', v', hu', hv', hH''⟩ := exists_eq_comp_X_pow_comp hl₁ hν hn hnF hH
  exact hGm ▸ isRittSolution_of_comp_eq_of_eq_comp_X_pow hu hv hu' hv' hnF hA' hH'' h

/-- The scaling `X ↦ k ^ i X` turns the parameter `(k ^ 2 x) ^ i` into `x ^ i`. -/
private theorem comp_dickson_comp_C_mul_X (l : L[X]) (k x : L) (i j : ℕ) :
    l.comp ((dickson 1 ((k ^ 2 * x) ^ i) j).comp (C (k ^ i) * X)) =
      (l.comp (C (k ^ (i * j)) * X)).comp (dickson 1 (x ^ i) j) := by
  rw [show (k ^ 2 * x) ^ i = (k ^ i) ^ 2 * x ^ i by ring, dickson_sq_mul_comp_C_mul_X, comp_assoc,
    mul_comp, C_comp, X_comp, ← pow_mul]

/-- Descent for the second normal form. -/
private theorem isRittSolution_of_map_dickson {l₁ l₂ μ ν : L[X]} {a : L} (hm : 3 ≤ m) (hn : n ≠ 0)
    (hl₁ : l₁.natDegree = 1) (hl₂ : l₂.natDegree = 1) (hμ : μ.natDegree = 1)
    (hν : ν.natDegree = 1) (hG' : derivative G ≠ 0)
    (hG : G.map φ = l₁.comp ((dickson 1 (a ^ n) m).comp μ))
    (hA : μ.comp (A.map φ) = (dickson 1 a n).comp l₂)
    (hH : H.map φ = l₁.comp ((dickson 1 (a ^ m) n).comp ν))
    (hB : ν.comp (B.map φ) = (dickson 1 a m).comp l₂) : IsRittSolution m n G A H B := by
  have hmF : (m : F) ≠ 0 := fun h0 ↦ hG' <| map_injective φ φ.injective <| by
    have h0' : (m : L) = 0 := by rw [← map_natCast φ, h0, map_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have : (m + 1 : L[X]) = 0 := by rw [← map_natCast C, ← C_1, ← C_add, ← Nat.cast_succ, h0', C_0]
    rw [← derivative_map, hG, derivative_comp, derivative_comp, derivative_dickson_one, this]
    simp
  obtain ⟨μ', hμ', hμμ', hμ'μ⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ
  obtain ⟨ν', hν', hνν', hν'ν⟩ := exists_comp_eq_X_of_natDegree_eq_one hν
  replace hA : A.map φ = μ'.comp ((dickson 1 a n).comp l₂) := by
    rw [← hA, ← comp_assoc, hμ'μ, X_comp]
  replace hB : B.map φ = ν'.comp ((dickson 1 a m).comp l₂) := by
    rw [← hB, ← comp_assoc, hν'ν, X_comp]
  -- `B` determines the parameter `e` and the inner linear map `X + b` over `F`
  obtain ⟨u, b, e, k, huφ, hu, hk, rfl, rfl, hB'⟩ := exists_eq_comp_dickson_comp hν' hl₂ hm hmF hB
  -- so `A` is `D_n(X, e) ∘ (X + b)` up to an outer linear map `t`
  obtain ⟨t, htφ, ht, hA'⟩ := exists_eq_comp_of_map_eq (φ := φ) (p := A)
    (q := (dickson 1 e n).comp (X + C b)) (by simpa [natDegree_comp])
    (natDegree_comp_C_pow_mul_X hμ' hk n) (by
      rw [hA, comp_dickson_comp_C_mul_X_add_C, map_comp, map_dickson]
      simp)
  -- and `G`, `H` are Dickson polynomials up to linear maps, with one outer linear map `s`
  obtain ⟨s, hsφ, hs, hG₁⟩ := exists_eq_comp_of_map_eq (φ := φ) (p := G.comp t)
    (q := dickson 1 (e ^ n) m) (by rw [natDegree_dickson]; omega)
    (natDegree_comp_C_pow_mul_X hl₁ hk (n * m)) (by
      rw [map_dickson, map_pow φ, ← comp_dickson_comp_C_mul_X, map_comp, hG, htφ, comp_assoc,
        comp_assoc, ← comp_assoc μ, hμμ', X_comp])
  have hH₁ : H.comp u = s.comp (dickson 1 (e ^ m) n) := map_injective φ φ.injective <| by
    rw [map_comp φ s, hsφ, map_dickson, map_pow φ, mul_comm n m, ← comp_dickson_comp_C_mul_X,
      map_comp, hH, huφ, comp_assoc, comp_assoc, ← comp_assoc ν, hνν', X_comp]
  obtain ⟨t', -, htt', ht't⟩ := exists_comp_eq_X_of_natDegree_eq_one ht
  obtain ⟨u', -, huu', hu'u⟩ := exists_comp_eq_X_of_natDegree_eq_one hu
  have hG₂ : G = s.comp ((dickson 1 (e ^ n) m).comp t') := by
    rw [← comp_assoc, ← hG₁, comp_assoc, htt', comp_X]
  have hH₂ : H = s.comp ((dickson 1 (e ^ m) n).comp u') := by
    rw [← comp_assoc, ← hH₁, comp_assoc, huu', comp_X]
  rw [hG₂, hA', hH₂, hB']
  exact (isRittSolution_dickson m n e).comp_linear hs (natDegree_X_add_C b) ht't hu'u

/-- **Descent of the normal forms of Ritt's second theorem** (Schinzel, §1.4, Lemma 2): let
`m > 2` and `n > 1`, and let `φ : F → L` be a homomorphism of fields. If `G' ≠ 0`, `H' ≠ 0` and the
images of `(G, A, H, B)` over `L` are in normal form, then `(G, A, H, B)` is in normal form over
`F`. This covers the case `m > n > 1` of Ritt's second theorem; the degrees `m` and `n` need not be
coprime. -/
theorem isRittSolution_of_map (φ : F →+* L) (hm : 2 < m) (hn : 1 < n) (hG : derivative G ≠ 0)
    (hH : derivative H ≠ 0) (h : IsRittSolution m n (G.map φ) (A.map φ) (H.map φ) (B.map φ)) :
    IsRittSolution m n G A H B := by
  have hcomp : G.comp A = H.comp B := map_injective φ φ.injective <| by
    simpa only [map_comp] using h.comp_eq
  obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, G₀, A₀, H₀, B₀, hG₀, hA₀, hH₀, hB₀, h⟩ := h
  rcases h with ⟨P, r, hP, rfl, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl, rfl⟩
  · exact isRittSolution_of_map_X_pow hn hl₁ hl₂ hμ hν hG hH hP hG₀ hA₀ hH₀ hcomp
  · exact isRittSolution_of_map_dickson hm (by omega) hl₁ hl₂ hμ hν hG hG₀ hA₀ hH₀ hB₀

end Field

end TauCeti
