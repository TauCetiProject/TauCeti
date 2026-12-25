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

Ritt's second theorem describes the solutions of `G ∘ A = H ∘ B` in polynomials with
`deg G = deg B = m`, `deg A = deg H = n` coprime and `m > n > 1`: up to polynomials of degree one,
they are `X ^ r P ^ n ∘ X ^ n = X ^ n ∘ X ^ r P(X ^ n)` and
`D_m(X, a ^ n) ∘ D_n(X, a) = D_n(X, a ^ m) ∘ D_m(X, a)`, for the Dickson polynomials `D_k(X, a)` of
the first kind. This file defines these normal forms, proves that they are solutions, and proves
that a quadruple over a field `F` is in normal form as soon as it is so over a larger field. The
last statement reduces Ritt's second theorem to algebraically closed fields.

## Main definitions

* `TauCeti.IsRittSolution m n G A H B`: the quadruple `(G, A, H, B)` is in one of the two normal
  forms, up to polynomials of degree one.

## Main results

* `TauCeti.IsRittSolution.comp_eq`: a normal form satisfies `G ∘ A = H ∘ B`.
* `TauCeti.isRittSolution_of_comp_eq_of_eq_comp_X_pow`: if `G ∘ A = H ∘ B`, and `A` and `H` are the
  power `X ^ n` up to linear maps, then the quadruple is in the first normal form.
* `TauCeti.isRittSolution_of_map`: normal forms descend along homomorphisms of fields, for
  `m > n > 1`, `G' ≠ 0` and `H' ≠ 0`.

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

end CommRing

section Field

variable {F L : Type*} [Field F] [Field L] {φ : F →+* L} {m n : ℕ} {G A H B : F[X]}

/-- A polynomial of degree one over a field is a nonzero multiple of a translation. -/
private theorem exists_eq_C_mul_X_add_C {v : L[X]} (hv : v.natDegree = 1) :
    ∃ k β : L, k ≠ 0 ∧ v = C k * (X + C β) := by
  obtain ⟨k, hk, c, rfl⟩ := natDegree_eq_one.mp hv
  exact ⟨k, c / k, hk, by rw [mul_add, ← C_mul, mul_div_cancel₀ _ hk]⟩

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

/-- If the image of `p` over `L` is a power `X ^ n` up to linear maps, with `n ≥ 2` nonzero in `F`,
then `p` is `X ^ n` up to linear maps over `F`. -/
private theorem exists_eq_comp_X_pow_comp {p : F[X]} {u v : L[X]} (hu : u.natDegree = 1)
    (hv : v.natDegree = 1) (hn : 2 ≤ n) (hnF : (n : F) ≠ 0)
    (h : p.map φ = u.comp ((X ^ n).comp v)) :
    ∃ u' v' : F[X], u'.natDegree = 1 ∧ v'.natDegree = 1 ∧ p = u'.comp ((X ^ n).comp v') := by
  obtain ⟨k, β, hk, rfl⟩ := exists_eq_C_mul_X_add_C hv
  replace h : p.map φ = (u.comp (C (k ^ n) * X)).comp ((X ^ n).comp (X + C β)) := by
    rw [h, comp_assoc]
    simp [mul_pow]
  have hu' : (u.comp (C (k ^ n) * X)).natDegree = 1 := by
    rw [natDegree_comp, hu, natDegree_C_mul_X _ (pow_ne_zero n hk)]
  have hp : p.natDegree = n := by
    rw [← natDegree_map φ, h, natDegree_comp, hu']
    simp
  have hnext : (X ^ n : L[X]).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simp; omega), natDegree_X_pow, coeff_X_pow,
      ite_eq_right (by omega)]
  obtain ⟨b, rfl⟩ := exists_map_eq_of_map_eq_comp_X_add_C (hp ▸ hnF)
    (by rw [nextCoeff_comp _ (by simpa), hnext, mul_zero]) (h.trans (comp_assoc ..).symm)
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

/-- The coefficient of `X ^ (m - 2)` in `D_m(X, a)`, which determines `a` when `m ≠ 0` in `L`. -/
private theorem coeff_dickson_one_sub_two (a : L) (hm : 2 ≤ m) :
    (dickson 1 a m).coeff (m - 2) = -(m * a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, coeff_dickson_add_two]
  push_cast
  ring

/-- If the image of `p` over `L` is a Dickson polynomial `D_m(X, a)` up to linear maps, with
`m ≥ 3` nonzero in `F`, then `p` is a Dickson polynomial up to linear maps over `F`. The parameter
and the inner linear map are determined up to scaling `X`. -/
private theorem exists_eq_comp_dickson_comp {p : F[X]} {u v : L[X]} {a : L}
    (hu : u.natDegree = 1) (hv : v.natDegree = 1) (hm : 3 ≤ m) (hmF : (m : F) ≠ 0)
    (h : p.map φ = u.comp ((dickson 1 a m).comp v)) :
    ∃ (u' : F[X]) (b e : F) (k : L), u'.map φ = u.comp (C (k ^ m) * X) ∧ u'.natDegree = 1 ∧
      k ≠ 0 ∧ k ^ 2 * φ e = a ∧ v = C k * (X + C (φ b)) ∧
      p = u'.comp ((dickson 1 e m).comp (X + C b)) := by
  obtain ⟨k, β, hk, rfl⟩ := exists_eq_C_mul_X_add_C hv
  -- normalize the inner linear map to a translation, changing the parameter
  obtain ⟨a, rfl⟩ : ∃ a', a = k ^ 2 * a' := ⟨a / k ^ 2, by field_simp⟩
  have hdeg := (isMonicOfDegree_dickson 1 a (by omega : m ≠ 0)).natDegree_eq
  replace h : p.map φ = (u.comp (C (k ^ m) * X)).comp ((dickson 1 a m).comp (X + C β)) := by
    rw [h, comp_dickson_comp_C_mul_X_add_C]
  have hw : (u.comp (C (k ^ m) * X)).natDegree = 1 := by
    rw [natDegree_comp, hu, natDegree_C_mul_X _ (pow_ne_zero m hk)]
  generalize hwu : u.comp (C (k ^ m) * X) = w at h hw
  have hp : p.natDegree = m := by
    rw [← natDegree_map φ, h, natDegree_comp, hw, natDegree_comp, hdeg]
    simp
  obtain ⟨b, rfl⟩ := exists_map_eq_of_map_eq_comp_X_add_C (hp ▸ hmF)
    (by rw [nextCoeff_comp _ (by omega), nextCoeff_dickson, mul_zero])
    (h.trans (comp_assoc ..).symm)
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
  rw [coeff_dickson_one_sub_two a (by omega)] at hc₂
  have hmL : (m : L) ≠ 0 := by
    rw [← map_natCast φ]
    exact (map_ne_zero φ).mpr hmF
  obtain ⟨e, rfl⟩ : ∃ e, φ e = a := by
    refine ⟨-(p.comp (X - C b)).coeff (m - 2) / (m * (p.comp (X - C b)).coeff m), ?_⟩
    rw [map_div₀, map_neg, map_mul, map_natCast, hc₁, hc₂]
    field_simp
  obtain ⟨u', hu', hu'', rfl⟩ := exists_eq_comp_of_map_eq (q := (dickson 1 e m).comp (X + C b))
    (by
      rw [natDegree_comp, (isMonicOfDegree_dickson 1 e (by omega)).natDegree_eq, natDegree_X_add_C]
      omega)
    hw (by rw [h, map_comp, map_dickson]; simp)
  exact ⟨u', b, e, k, hu'.trans hwu.symm, hu'', hk, rfl, rfl, rfl⟩

/-- **The first normal form, from two of the four polynomials**: if `G ∘ A = H ∘ B` with `G`
nonconstant, and `A` and `H` are the power `X ^ n` up to linear maps, with `n` nonzero in `F`, then
the quadruple is in the first normal form. -/
theorem isRittSolution_of_comp_eq_of_eq_comp_X_pow {u v u' v' : F[X]} (hu : u.natDegree = 1)
    (hv : v.natDegree = 1) (hu' : u'.natDegree = 1) (hv' : v'.natDegree = 1) (hn : (n : F) ≠ 0)
    (hG : G.natDegree ≠ 0) (hA : A = u.comp ((X ^ n).comp v)) (hH : H = u'.comp ((X ^ n).comp v'))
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
  refine ⟨u', v, μ, v', hu', hv, hμ, hv', _, _, _, _, ?_, ?_, hH, ?_,
    .inl ⟨P, r, ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [← hG₀, comp_assoc, comp_assoc, huμ, comp_X, ← comp_assoc, hut, X_comp]
  · rw [hA, ← comp_assoc, hμu, X_comp]
  · rw [← hB₀, comp_assoc, comp_assoc, hwv, comp_X]
  · have hP : P ≠ 0 := by
      rintro rfl
      rw [zero_pow (by rintro rfl; simp at hn), mul_zero, natDegree_zero] at hdeg
      exact hG hdeg
    rw [hdeg, natDegree_X_pow_mul _ (pow_ne_zero n hP), natDegree_pow, add_comm]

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
  have hG0 : G.natDegree ≠ 0 := fun h0 ↦ hG' (derivative_of_natDegree_zero h0)
  obtain ⟨μ', hμ', -, hμ'μ⟩ := exists_comp_eq_X_of_natDegree_eq_one hμ
  replace hA : A.map φ = μ'.comp ((X ^ n).comp l₂) := by rw [← hA, ← comp_assoc, hμ'μ, X_comp]
  obtain ⟨u, v, hu, hv, hA'⟩ := exists_eq_comp_X_pow_comp hμ' hl₂ hn hnF hA
  obtain ⟨u', v', hu', hv', hH''⟩ := exists_eq_comp_X_pow_comp hl₁ hν hn hnF hH
  exact hGm ▸ isRittSolution_of_comp_eq_of_eq_comp_X_pow hu hv hu' hv' hnF hG0 hA' hH'' h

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
  have hlin (l : L[X]) (hl : l.natDegree = 1) (i : ℕ) : (l.comp (C (k ^ i) * X)).natDegree = 1 := by
    rw [natDegree_comp, hl, natDegree_C_mul_X _ (pow_ne_zero i hk)]
  -- so `A` is `D_n(X, e) ∘ (X + b)` up to an outer linear map `t`
  have hdeg (x : F) {j : ℕ} (hj : j ≠ 0) : (dickson 1 x j).natDegree ≠ 0 := by
    rwa [(isMonicOfDegree_dickson 1 x hj).natDegree_eq]
  obtain ⟨t, htφ, ht, hA'⟩ := exists_eq_comp_of_map_eq (φ := φ) (p := A)
    (q := (dickson 1 e n).comp (X + C b)) (by simpa [natDegree_comp] using hdeg e hn)
    (hlin μ' hμ' n) (by
      rw [hA, comp_dickson_comp_C_mul_X_add_C, map_comp, map_dickson]
      simp)
  -- and `G`, `H` are Dickson polynomials up to linear maps, with one outer linear map `s`
  obtain ⟨s, hsφ, hs, hG₁⟩ := exists_eq_comp_of_map_eq (φ := φ) (p := G.comp t)
    (q := dickson 1 (e ^ n) m) (hdeg _ (by omega)) (hlin l₁ hl₁ (n * m)) (by
      rw [map_dickson, map_pow φ, ← comp_dickson_comp_C_mul_X, map_comp, hG, htφ, comp_assoc,
        comp_assoc, ← comp_assoc μ, hμμ', X_comp])
  have hH₁ : H.comp u = s.comp (dickson 1 (e ^ m) n) := map_injective φ φ.injective <| by
    rw [map_comp φ s, hsφ, map_dickson, map_pow φ, mul_comm n m, ← comp_dickson_comp_C_mul_X,
      map_comp, hH, huφ, comp_assoc, comp_assoc, ← comp_assoc ν, hνν', X_comp]
  obtain ⟨t', ht', htt', ht't⟩ := exists_comp_eq_X_of_natDegree_eq_one ht
  obtain ⟨u', hu', huu', hu'u⟩ := exists_comp_eq_X_of_natDegree_eq_one hu
  refine ⟨s, X + C b, t', u', hs, natDegree_X_add_C b, ht', hu', _, _, _, _, ?_, ?_, ?_, ?_,
    .inr ⟨e, rfl, rfl, rfl, rfl⟩⟩
  · rw [← comp_assoc, ← hG₁, comp_assoc, htt', comp_X]
  · rw [hA', ← comp_assoc, ht't, X_comp]
  · rw [← comp_assoc, ← hH₁, comp_assoc, huu', comp_X]
  · rw [hB', ← comp_assoc, hu'u, X_comp]

/-- **Descent of the normal forms of Ritt's second theorem** (Schinzel, §1.4, Lemma 2): let
`m > n > 1` and let `φ : F → L` be a homomorphism of fields. If `G' ≠ 0`, `H' ≠ 0` and the images of
`(G, A, H, B)` over `L` are in normal form, then `(G, A, H, B)` is in normal form over `F`. The
degrees `m` and `n` need not be coprime. -/
theorem isRittSolution_of_map (φ : F →+* L) (hmn : n < m) (hn : 1 < n) (hG : derivative G ≠ 0)
    (hH : derivative H ≠ 0) (h : IsRittSolution m n (G.map φ) (A.map φ) (H.map φ) (B.map φ)) :
    IsRittSolution m n G A H B := by
  have hcomp : G.comp A = H.comp B := map_injective φ φ.injective <| by
    simpa only [map_comp] using h.comp_eq
  obtain ⟨l₁, l₂, μ, ν, hl₁, hl₂, hμ, hν, G₀, A₀, H₀, B₀, hG₀, hA₀, hH₀, hB₀, h⟩ := h
  rcases h with ⟨P, r, hP, rfl, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl, rfl⟩
  · exact isRittSolution_of_map_X_pow hn hl₁ hl₂ hμ hν hG hH hP hG₀ hA₀ hH₀ hcomp
  · exact isRittSolution_of_map_dickson (by omega) (by omega) hl₁ hl₂ hμ hν hG hG₀ hA₀ hH₀ hB₀

end Field

end TauCeti
