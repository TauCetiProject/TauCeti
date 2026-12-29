/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Finite products and sums over an involution

When an involution `τ` preserves a finite set `s`, grouping `s` by its orbits `{x, τ x}` partitions
any commutative product or sum over `s` into singletons at fixed points and two-element pairs on
free orbits. If every fixed point contributes an element of a submonoid `S` and every two-element
orbit has its paired product (or sum) in `S`, then the whole product (or sum) over `s` lies in `S`.
Unlike `Finset.prod_involution`, which requires paired factors to cancel to `1`, this needs no
inverses or quotients and applies directly to submonoids such as squares (`Submonoid.square`) and
even elements (`AddSubmonoid.even`).

If instead every pair `f x * f (τ x)` equals one fixed element `c`, reindexing along `τ` gives
`(∏ x ∈ s, f x) ^ 2 = c ^ #s`, fixed points included. Additively, `f x + f (τ x) = c` gives
`2 • ∑ x ∈ s, f x = #s • c`; over a field with `2 ≠ 0` and `c = 1` this says that the sum is
half the cardinality of `s`. If `τ` has no fixed points on `s`, the product itself is
`c ^ (#s / 2)`, one factor `c` for each orbit `{x, τ x}`. The squared form is the averaging step
in Martin's proof of Chen's divisibility theorem for Markoff graphs.

## Main results

* `Finset.prod_mem_of_involution`, `Finset.sum_mem_of_involution`: submonoid (or additive
  submonoid) membership of a finite product (or sum) over a `τ`-invariant `Finset`.
* `Finset.sq_prod_eq_pow_card_of_involution`, `Finset.two_nsmul_sum_eq_card_nsmul_of_involution`:
  the square of a product (twice a sum) over a `τ`-invariant `Finset` whose paired values are
  constant.
* `Finset.prod_eq_pow_card_div_two_of_involution`: a product over a `τ`-invariant `Finset` without
  fixed points of `τ` whose paired values are constant (additively
  `Finset.sum_eq_card_div_two_nsmul_of_involution`).
* `Finset.prod_eq_prod_of_involution`, `Finset.sum_eq_sum_of_involution`: two products (or sums)
  over a `τ`-invariant `Finset` are equal if they agree at the fixed points and on every
  two-element orbit.
* `Finset.prod_eq_prod_filter_of_involution`, `Finset.sum_eq_sum_filter_of_involution`: if the
  paired values cancel, a product (or sum) over a `τ`-invariant `Finset` is the product (or sum)
  over the fixed points of `τ`.

## References

* D. E. Martin, *A new proof of Chen's theorem for Markoff graphs*, Invent. Math. 241 (2025),
  623–626, §2, equations (2.3)–(2.5).
-/

public section

namespace Finset

/-- **Submonoid membership of a product over an involution.** Let `τ` map `s` into itself with
`τ (τ x) = x` on `s`. If `f x ∈ S` at every fixed point of `τ` in `s` and `f x * f (τ x) ∈ S` on
every non-fixed element of `s`, then `∏ x ∈ s, f x ∈ S`. -/
@[to_additive /-- **Additive-submonoid membership of a sum over an involution.** Let `τ` map `s`
into itself with `τ (τ x) = x` on `s`. If `f x ∈ S` at every fixed point of `τ` in `s` and
`f x + f (τ x) ∈ S` on every non-fixed element of `s`, then `∑ x ∈ s, f x ∈ S`. -/]
theorem prod_mem_of_involution {ι M B : Type*} [CommMonoid M] [SetLike B M] [SubmonoidClass B M]
    (s : Finset ι) {S : B} {f : ι → M} (τ : ι → ι)
    (hmem : ∀ x ∈ s, τ x ∈ s) (hτ : ∀ x ∈ s, τ (τ x) = x)
    (hfix : ∀ x ∈ s, τ x = x → f x ∈ S)
    (horb : ∀ x ∈ s, τ x ≠ x → f x * f (τ x) ∈ S) :
    ∏ x ∈ s, f x ∈ S := by
  classical
  let orb : ι → Finset ι := fun x ↦ {x, τ x}
  rw [← prod_fiberwise_of_maps_to (s := s) (g := orb) (fun x hx ↦ mem_image_of_mem orb hx)]
  refine prod_mem fun o ho ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ho
  have hfib : {y ∈ s | orb y = orb x} = {x, τ x} := by
    ext y
    simp only [orb, mem_filter]
    refine ⟨fun ⟨_, hy⟩ ↦ hy ▸ mem_insert_self y {τ y}, ?_⟩
    rw [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact ⟨hx, rfl⟩
    · exact ⟨hmem x hx, by rw [hτ x hx, pair_comm]⟩
  rw [hfib]
  rcases eq_or_ne (τ x) x with h | h
  · simpa [h] using hfix x hx h
  · rw [prod_pair h.symm]
    exact horb x hx h

/-- **Products over an involution with constant pairs.** Let `τ` map `s` into itself with
`τ (τ x) = x` on `s`. If `f x * f (τ x) = c` for every `x ∈ s`, then
`(∏ x ∈ s, f x) ^ 2 = c ^ #s`. Fixed points of `τ` are allowed: there the hypothesis reads
`f x * f x = c`. -/
@[to_additive two_nsmul_sum_eq_card_nsmul_of_involution
/-- **Sums over an involution with constant pairs.** Let `τ` map `s` into itself with
`τ (τ x) = x` on `s`. If `f x + f (τ x) = c` for every `x ∈ s`, then
`2 • ∑ x ∈ s, f x = #s • c`. Fixed points of `τ` are allowed: there the hypothesis reads
`f x + f x = c`. -/]
theorem sq_prod_eq_pow_card_of_involution {ι M : Type*} [CommMonoid M] (s : Finset ι)
    {f : ι → M} {c : M} (τ : ι → ι) (hmem : ∀ x ∈ s, τ x ∈ s) (hτ : ∀ x ∈ s, τ (τ x) = x)
    (hf : ∀ x ∈ s, f x * f (τ x) = c) :
    (∏ x ∈ s, f x) ^ 2 = c ^ #s := by
  have hcomp : ∏ x ∈ s, f (τ x) = ∏ x ∈ s, f x :=
    prod_nbij' τ τ hmem hmem hτ hτ fun _ _ ↦ rfl
  rw [sq]
  nth_rw 2 [← hcomp]
  rw [← prod_mul_distrib, prod_congr rfl hf, prod_const]

/-- **Products over a fixed-point-free involution with constant pairs.** Let `τ` map `s` into
itself with `τ (τ x) = x` and `τ x ≠ x` on `s`. If `f x * f (τ x) = c` for every `x ∈ s`, then
`∏ x ∈ s, f x = c ^ (#s / 2)`: `s` splits into the `#s / 2` orbits `{x, τ x}`, each contributing
`c`. When `τ` may have fixed points only the square of the product is determined
(`Finset.sq_prod_eq_pow_card_of_involution`). -/
@[to_additive sum_eq_card_div_two_nsmul_of_involution
/-- **Sums over a fixed-point-free involution with constant pairs.** Let `τ` map `s`
into itself with `τ (τ x) = x` and `τ x ≠ x` on `s`. If `f x + f (τ x) = c` for every `x ∈ s`,
then `∑ x ∈ s, f x = (#s / 2) • c`: `s` splits into the `#s / 2` orbits `{x, τ x}`, each
contributing `c`. -/]
theorem prod_eq_pow_card_div_two_of_involution {ι M : Type*} [CommMonoid M] (s : Finset ι)
    {f : ι → M} {c : M} (τ : ι → ι) (hmem : ∀ x ∈ s, τ x ∈ s) (hτ : ∀ x ∈ s, τ (τ x) = x)
    (hne : ∀ x ∈ s, τ x ≠ x) (hf : ∀ x ∈ s, f x * f (τ x) = c) :
    ∏ x ∈ s, f x = c ^ (#s / 2) := by
  classical
  induction s using Finset.strongInduction with | H s ih => ?_
  obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  -- Remove the orbit `{x, τ x}` and apply the induction hypothesis to the rest of `s`.
  have hτx : τ x ∈ s.erase x := mem_erase.2 ⟨hne x hx, hmem x hx⟩
  set t := (s.erase x).erase (τ x) with ht
  have hmemt : ∀ y ∈ t, τ y ∈ t := by
    intro y hy
    simp only [ht, mem_erase] at hy ⊢
    refine ⟨fun h ↦ hy.2.1 ?_, fun h ↦ hy.1 ?_, hmem y hy.2.2⟩
    · rw [← hτ y hy.2.2, h, hτ x hx]
    · rw [← hτ y hy.2.2, h]
  have hprod : ∏ y ∈ t, f y = c ^ (#t / 2) :=
    ih t ((erase_ssubset hτx).trans (erase_ssubset hx)) hmemt
      (fun y hy ↦ hτ y (mem_of_mem_erase (mem_of_mem_erase hy)))
      (fun y hy ↦ hne y (mem_of_mem_erase (mem_of_mem_erase hy)))
      fun y hy ↦ hf y (mem_of_mem_erase (mem_of_mem_erase hy))
  have hcard : #s = #t + 2 := by
    have := card_pos.2 ⟨x, hx⟩
    rw [ht, card_erase_of_mem hτx, card_erase_of_mem hx]
    have := card_pos.2 ⟨τ x, hτx⟩
    rw [card_erase_of_mem hx] at this
    omega
  rw [← mul_prod_erase s f hx, ← mul_prod_erase _ f hτx, ← ht, ← mul_assoc, hf x hx, hprod,
    hcard, Nat.add_div_right _ Nat.zero_lt_two, pow_succ']

/-- **Comparing two products over an involution.** Let `τ` map `s` into itself with
`τ (τ x) = x` on `s`. If `f x = g x` at every fixed point of `τ` in `s` and
`f x * f (τ x) = g x * g (τ x)` on every non-fixed element of `s`, then
`∏ x ∈ s, f x = ∏ x ∈ s, g x`. -/
@[to_additive /-- **Comparing two sums over an involution.** Let `τ` map `s` into itself with
`τ (τ x) = x` on `s`. If `f x = g x` at every fixed point of `τ` in `s` and
`f x + f (τ x) = g x + g (τ x)` on every non-fixed element of `s`, then
`∑ x ∈ s, f x = ∑ x ∈ s, g x`. -/]
theorem prod_eq_prod_of_involution {ι M : Type*} [CommMonoid M] (s : Finset ι) {f g : ι → M}
    (τ : ι → ι) (hmem : ∀ x ∈ s, τ x ∈ s) (hτ : ∀ x ∈ s, τ (τ x) = x)
    (hfix : ∀ x ∈ s, τ x = x → f x = g x)
    (horb : ∀ x ∈ s, τ x ≠ x → f x * f (τ x) = g x * g (τ x)) :
    ∏ x ∈ s, f x = ∏ x ∈ s, g x := by
  -- The pairs `(f x, g x)` have their product in the diagonal of `M × M`.
  have h : ∏ x ∈ s, (f x, g x) ∈ (MonoidHom.fst M M).eqLocusM (MonoidHom.snd M M) :=
    prod_mem_of_involution s τ hmem hτ
      (fun x hx hfx ↦ MonoidHom.mem_eqLocusM.mpr (by simpa using hfix x hx hfx))
      (fun x hx hne ↦ MonoidHom.mem_eqLocusM.mpr (by simpa using horb x hx hne))
  simpa [Prod.fst_prod, Prod.snd_prod] using MonoidHom.mem_eqLocusM.mp h

/-- **Cancellation outside the fixed points.** Let `τ` map `s` into itself with `τ (τ x) = x` on
`s`. If `f x * f (τ x) = 1` on every non-fixed element of `s`, then the product of `f` over `s` is
its product over the fixed points of `τ` in `s`. -/
@[to_additive /-- **Cancellation outside the fixed points.** Let `τ` map `s` into itself with
`τ (τ x) = x` on `s`. If `f x + f (τ x) = 0` on every non-fixed element of `s`, then the sum of `f`
over `s` is its sum over the fixed points of `τ` in `s`. -/]
theorem prod_eq_prod_filter_of_involution {ι M : Type*} [DecidableEq ι] [CommMonoid M]
    (s : Finset ι) {f : ι → M} (τ : ι → ι) (hmem : ∀ x ∈ s, τ x ∈ s)
    (hτ : ∀ x ∈ s, τ (τ x) = x) (horb : ∀ x ∈ s, τ x ≠ x → f x * f (τ x) = 1) :
    ∏ x ∈ s, f x = ∏ x ∈ s with τ x = x, f x := by
  rw [prod_filter]
  refine prod_eq_prod_of_involution s τ hmem hτ (fun x _ hfx ↦ by simp [hfx]) fun x hx hne ↦ ?_
  simp [horb x hx hne, hτ x hx, hne, hne.symm]

end Finset
