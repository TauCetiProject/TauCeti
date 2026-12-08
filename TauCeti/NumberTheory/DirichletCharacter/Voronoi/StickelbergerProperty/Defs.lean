/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# The Stickelberger property

For `N ≥ 1` and `e ≥ 1`, a natural number `X` has the *Stickelberger property* for `(N, e)` if

* `X` is positive,
* for every prime `l`, some `c ≡ 1 mod N` prime to `l` has `(cᵉ - 1)(cᵉ⁺¹ - 1) ∣ X`, and
* for every `c ≡ 1 mod N` and every Dirichlet character `ψ` modulo `N` with values in a
  commutative ring `O` and `ψ(-1) = -(-1)ᵉ`, there is `w ∈ O` with
  `(cᵉ⁺¹ - 1) X ≡ 2 w ∑_{a < N m} ψ(a) aᵉ ⌊c a / (N m)⌋ mod m` for every `m` prime to `c`.

Such an `X` stands in for a Bernoulli number in the annihilation of odd cyclotomic Selmer
components: it is the common integer from which explicit annihilators of these components, such
as `4 X²`, are built at every prime. The bounded existence of such an `X` is
`TauCeti.exists_hasStickelbergerProperty`, in
`TauCeti.NumberTheory.DirichletCharacter.Voronoi.StickelbergerProperty.Bound`; this file only
states the property, so results that assume it need not import that proof.

## Main definitions

* `TauCeti.HasStickelbergerProperty N e X`: the Stickelberger property of `X` for `(N, e)`.

## Main results

* `TauCeti.hasStickelbergerProperty_iff`: the property is the conjunction of its three conditions.

## Provenance

Adapted from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0, which
descends from https://github.com/lsernau/grh-lean), file `src/Lib/Cyclotomic/Voronoi.lean`,
declaration `New.OddPart.IsStickelbergerBound`. Here the congruence is stated in every
commutative ring.
-/

public section

open Finset

namespace TauCeti

universe u

/-- **The Stickelberger property** of a natural number `X` for `(N, e)`: `X` is positive; for every
prime `l`, some `c ≡ 1 mod N` prime to `l` has `(cᵉ - 1)(cᵉ⁺¹ - 1) ∣ X`; and for every
`c ≡ 1 mod N` and every Dirichlet character `ψ` modulo `N` with `ψ(-1) = -(-1)ᵉ`, some `w` has
`(cᵉ⁺¹ - 1) X ≡ 2 w ∑_{a < N m} ψ(a) aᵉ ⌊c a / (N m)⌋` modulo every `m` prime to `c`. -/
structure HasStickelbergerProperty (N e X : ℕ) : Prop where
  /-- `X` is positive. -/
  pos : 0 < X
  /-- For every prime `l`, some `c ≡ 1 mod N` prime to `l` has `(cᵉ - 1)(cᵉ⁺¹ - 1) ∣ X`. -/
  exists_modEq_one_coprime_dvd {l : ℕ} (hl : l.Prime) :
    ∃ c : ℕ, c ≡ 1 [MOD N] ∧ c.Coprime l ∧ (c ^ e - 1) * (c ^ (e + 1) - 1) ∣ X
  /-- For `c ≡ 1 mod N` and a character `ψ` modulo `N` with `ψ(-1) = -(-1)ᵉ`, one `w` has
  `(cᵉ⁺¹ - 1) X ≡ 2 w ∑_{a < N m} ψ(a) aᵉ ⌊c a / (N m)⌋` modulo every `m` prime to `c`. -/
  exists_dvd_sub_mul_floor_sum {c : ℕ} (hc : c ≡ 1 [MOD N]) {O : Type u} [CommRing O]
    (ψ : DirichletCharacter O N) (hψ : ψ (-1) = -(-1) ^ e) :
    ∃ w : O, ∀ m : ℕ, m.Coprime c →
      (m : O) ∣ ((c : O) ^ (e + 1) - 1) * X -
        2 * w * ∑ a ∈ range (N * m), ψ a * (a : O) ^ e * (c * a / (N * m) : ℕ)

/-- `TauCeti.HasStickelbergerProperty N e X` holds exactly when all three of its conditions do:
`0 < X`, the divisibility at every prime `l`, and the floor-sum congruence for every
`c ≡ 1 mod N` and every character `ψ` modulo `N` with `ψ(-1) = -(-1)ᵉ`. -/
theorem hasStickelbergerProperty_iff {N e X : ℕ} :
    HasStickelbergerProperty.{u} N e X ↔
      0 < X ∧ (∀ {l : ℕ}, l.Prime →
        ∃ c : ℕ, c ≡ 1 [MOD N] ∧ c.Coprime l ∧ (c ^ e - 1) * (c ^ (e + 1) - 1) ∣ X) ∧
      ∀ {c : ℕ}, c ≡ 1 [MOD N] → ∀ {O : Type u} [CommRing O] (ψ : DirichletCharacter O N),
        ψ (-1) = -(-1) ^ e → ∃ w : O, ∀ m : ℕ, m.Coprime c →
          (m : O) ∣ ((c : O) ^ (e + 1) - 1) * X -
            2 * w * ∑ a ∈ range (N * m), ψ a * (a : O) ^ e * (c * a / (N * m) : ℕ) :=
  ⟨fun h ↦ ⟨h.pos, h.exists_modEq_one_coprime_dvd, h.exists_dvd_sub_mul_floor_sum⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

end TauCeti
