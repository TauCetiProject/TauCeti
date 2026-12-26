/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
import TauCeti.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Abel

/-!
# Maps on a group that are additive on a subgroup

Let `f : G → A` be a map from a group to an abelian group with `f (a * b) = f a + f b` for `a, b`
in a subgroup `N`. Then `f 1 = 0` (`TauCeti.apply_one_of_apply_mul`) and `f (a ^ k) = k • f a` for
`a ∈ N` (`TauCeti.apply_pow_of_apply_mul`). If `f (a * b) = f a + f b` for `a ∈ N` and `b` in a
larger subgroup `H`, then `f (δ ^ m * (g * g' * (u / u'))) = f g + f g' + (f u - f u')` when `δ`,
`g`, `g'` and `u / u'` lie in `N`, `u'` in `H` and `m • f δ = 0`
(`TauCeti.apply_pow_mul_mul_mul_div`).

## Provenance

Adapted from `New.Selmer.additive_apply_pow_mul_conj` in
`src/New/Congruences/FirstOrder/TrianglePrimes.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean.
-/

public section

namespace TauCeti

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- A map to an abelian group that is additive on a subgroup `N` vanishes at `1`. -/
theorem apply_one_of_apply_mul {N : Subgroup G} {f : G → A}
    (hf : ∀ a ∈ N, ∀ b ∈ N, f (a * b) = f a + f b) : f 1 = 0 := by
  simpa using hf 1 N.one_mem 1 N.one_mem

/-- A map to an abelian group that is additive on a subgroup `N` takes powers of elements of `N`
to multiples. -/
theorem apply_pow_of_apply_mul {N : Subgroup G} {f : G → A}
    (hf : ∀ a ∈ N, ∀ b ∈ N, f (a * b) = f a + f b) {a : G} (ha : a ∈ N) (k : ℕ) :
    f (a ^ k) = k • f a := by
  simpa using map_pow_eq_nsmul_of_map_mul_eq_add (u := fun a : N ↦ f a)
    (fun a b ↦ hf a a.property b b.property) ⟨a, ha⟩ k

/-- Let `N ≤ H` be subgroups of `G` and let `f : G → A` satisfy `f (a * b) = f a + f b` for `a ∈ N`
and `b ∈ H`. If `δ`, `g`, `g'` and `u / u'` lie in `N`, `u'` lies in `H` and `m • f δ = 0`, then
`f (δ ^ m * (g * g' * (u / u'))) = f g + f g' + (f u - f u')`. -/
theorem apply_pow_mul_mul_mul_div {N H : Subgroup G}
    (hN : N ≤ H) {f : G → A} (hf : ∀ a ∈ N, ∀ b ∈ H, f (a * b) = f a + f b) {m : ℕ}
    {δ g g' u u' : G} (hδ : δ ∈ N) (hg : g ∈ N) (hg' : g' ∈ N) (hu' : u' ∈ H)
    (huu' : u / u' ∈ N) (hm : m • f δ = 0) :
    f (δ ^ m * (g * g' * (u / u'))) = f g + f g' + (f u - f u') := by
  have h_rest : f (g * g' * (u / u')) = f g + f g' + f (u / u') := by
    rw [hf _ (N.mul_mem hg hg') _ (hN huu'), hf g hg _ (hN hg')]
  have h_div : f u = f (u / u') + f u' := by simpa using hf (u / u') huu' u' hu'
  have h_pow (k : ℕ) : f (δ ^ k * (g * g' * (u / u'))) = k • f δ + f (g * g' * (u / u')) := by
    rw [hf _ (N.pow_mem hδ k) _ (hN (N.mul_mem (N.mul_mem hg hg') huu')),
      apply_pow_of_apply_mul (fun a ha b hb ↦ hf a ha b (hN hb)) hδ]
  rw [h_pow, hm, zero_add, h_rest, h_div]
  abel

end TauCeti
