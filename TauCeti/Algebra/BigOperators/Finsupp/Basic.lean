/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Products over finitely supported functions

This file evaluates the product over a finitely supported function to which a nonzero value has been
added at a point outside its support (`Finsupp.prod_add_single_of_notMem_support`). Unlike in
`Finsupp.prod_add_index`, nothing is assumed about the factors, not even that they are `1` at `0`.
Consequently, for factors in a commutative semiring without zero divisors, if adding such a value is
a bijection between two sets of finitely supported functions, the sum of the products over the
second set is `h a b` times that over the first
(`Finsupp.finsum_mem_prod_eq_mul_of_bijOn_add_single`). The sets may be infinite: without zero
divisors, multiplying by `h a b ≠ 0` keeps nonzero products nonzero, so a sum with infinitely many
nonzero terms, which is `0` by convention, stays one.

It also evaluates a nested product over a family of finitely supported functions `g a`, restricted
to a finite set of pairs, as a product over these pairs (`Finsupp.prod_prod_ite_mem`,
`Finsupp.prod_prod_comp_ite_mem`).

Finally, it computes the coefficients of the polynomial `p λⁱ (λ + μ)ʲ` in two variables, written
as a finitely supported function (`Finsupp.sum_single_antidiagonal_apply`).
-/

public section

namespace Finsupp

variable {α M N : Type*} [AddZeroClass M] [CommMonoid N]

/-- Adding a nonzero value `b` at a point `a` outside the support of `f` multiplies the product over
`f` by the factor `h a b`. -/
@[to_additive /-- Adding a nonzero value `b` at a point `a` outside the support of `f` adds the
summand `h a b` to the sum over `f`. -/]
theorem prod_add_single_of_notMem_support {f : α →₀ M} {a : α} (ha : a ∉ f.support) {b : M}
    (hb : b ≠ 0) (h : α → M → N) : (f + single a b).prod h = h a b * f.prod h := by
  rw [prod, support_add_single ha hb, Finset.prod_cons, prod, add_apply, single_eq_same,
    notMem_support_iff.1 ha, zero_add]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [add_apply, single_eq_of_ne (ne_of_mem_of_not_mem hx ha), add_zero]

/-- Let the factors take values in a commutative semiring without zero divisors. If adding a nonzero
value `b` at the point `a` maps the set `t` of finitely supported functions bijectively onto `t'`,
and `a` lies outside the support of every function in `t`, then the sum of the products over `t'`
is the factor `h a b` times the sum of the products over `t`. -/
theorem finsum_mem_prod_eq_mul_of_bijOn_add_single {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {t t' : Set (α →₀ M)} {a : α} {b : M} (hb : b ≠ 0) (h : α → M → R)
    (hbij : Set.BijOn (· + single a b) t t') (ht : ∀ f ∈ t, a ∉ f.support) :
    ∑ᶠ f ∈ t', f.prod h = h a b * ∑ᶠ f ∈ t, f.prod h := by
  rw [mul_finsum_mem]
  exact (finsum_mem_eq_of_bijOn _ hbij fun f hf ↦
    (prod_add_single_of_notMem_support (ht f hf) hb h).symm).symm

/-- Let `f` be a finitely supported function and `g a` a family of finitely supported functions
which vanish where `f` does. The product over `f` and `g a` of the factors with index `(a, b)` in a
finite set `s` is the product over `s`. -/
@[to_additive /-- Let `f` be a finitely supported function and `g a` a family of finitely supported
functions which vanish where `f` does. The sum over `f` and `g a` of the terms with index `(a, b)`
in a finite set `s` is the sum over `s`. -/]
theorem prod_prod_ite_mem {β P Q : Type*} [Zero P] [Zero Q] [DecidableEq α] [DecidableEq β]
    {f : α →₀ P} {g : α → β →₀ Q} (s : Finset (α × β)) (hg : ∀ p ∈ s, f p.1 = 0 → g p.1 p.2 = 0)
    {h : α → β → Q → N} (hh : ∀ p ∈ s, h p.1 p.2 0 = 1) :
    (f.prod fun a _ ↦ (g a).prod fun b y ↦ if (a, b) ∈ s then h a b y else 1) =
      ∏ p ∈ s, h p.1 p.2 (g p.1 p.2) := by
  simp only [Finsupp.prod]
  rw [Finset.prod_sigma', ← Finset.prod_filter]
  refine Finset.prod_bij_ne_one (fun x _ _ ↦ (x.1, x.2)) (by simp +contextual) ?_ ?_ (by simp)
  · rintro ⟨⟩ _ _ ⟨⟩ _ _ h
    simpa using h
  · rintro ⟨a, b⟩ hp hne
    have h2 : g a b ≠ 0 := fun h0 ↦ hne (by rw [h0, hh _ hp])
    have h1 : f a ≠ 0 := fun h0 ↦ h2 (hg _ hp h0)
    exact ⟨⟨a, b⟩, by simp_all, hne, rfl⟩

/-- The case of `Finsupp.prod_prod_ite_mem` in which the finitely supported function `g a` is a
function `G` of the value `f a`, where `G` maps zero to zero. -/
@[to_additive /-- The case of `Finsupp.sum_sum_ite_mem` in which the finitely supported function
`g a` is a function `G` of the value `f a`, where `G` maps zero to zero. -/]
theorem prod_prod_comp_ite_mem {β P Q : Type*} [Zero P] [Zero Q] [DecidableEq α] [DecidableEq β]
    {f : α →₀ P} {G : P → β →₀ Q} (s : Finset (α × β)) (hG : ∀ p ∈ s, G 0 p.2 = 0)
    {h : α → β → Q → N} (hh : ∀ p ∈ s, h p.1 p.2 0 = 1) :
    (f.prod fun a x ↦ (G x).prod fun b y ↦ if (a, b) ∈ s then h a b y else 1) =
      ∏ p ∈ s, h p.1 p.2 (G (f p.1) p.2) :=
  prod_prod_ite_mem (g := fun a ↦ G (f a)) s (fun p hp ha ↦ by rw [ha, hG p hp]) hh

open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal) in
/-- **The coefficient of `λᵐ μⁿ` in `p λⁱ (λ + μ)ʲ`** is `j.choose n • p` if `i + j = m + n`, and
zero otherwise. A polynomial in `λ` and `μ` is written as the finitely supported function of its
coefficients, and `(λ + μ)ʲ` is expanded by the binomial theorem. -/
theorem sum_single_antidiagonal_apply {M : Type*} [AddCommMonoid M] (i j m n : ℕ) (p : M) :
    ∑ q ∈ antidiagonal j, single (i + q.1, q.2) (j.choose q.1 • p) (m, n) =
      if i + j = m + n then j.choose n • p else 0 := by
  classical
  simp only [single_apply, Prod.mk.injEq]
  split_ifs with h
  · rcases le_or_gt n j with hn | hn
    · rw [Finset.sum_eq_single_of_mem (j - n, n) (by simp [hn]) fun q hq hne ↦
          ite_eq_right fun h' ↦ hne ?_,
        ite_eq_left ⟨by dsimp only; omega, rfl⟩, Nat.choose_symm hn]
      rw [mem_antidiagonal] at hq
      ext <;> dsimp only <;> omega
    · rw [Nat.choose_eq_zero_of_lt hn, zero_smul]
      refine Finset.sum_eq_zero fun q hq ↦ ite_eq_right ?_
      rw [mem_antidiagonal] at hq
      omega
  · refine Finset.sum_eq_zero fun q hq ↦ ite_eq_right ?_
    rw [mem_antidiagonal] at hq
    omega

end Finsupp
