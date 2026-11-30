/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.LocalRing
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
public import TauCeti.Topology.Algebra.Valued.RootsOfUnity
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Unramified.Maximal

/-!
# Roots of unity of prime-to-`p` order in the algebraic closure of `ℚ_p`

Let `O = 𝒪[PadicAlgCl p]` be the valuation ring of the algebraic closure `PadicAlgCl p` of `ℚ_p`
and `κ = 𝓀[PadicAlgCl p]` its residue field. For `m` prime to `p`, reduction modulo the maximal
ideal identifies the `m`-th roots of unity of `PadicAlgCl p` with those of `κ`:

`μ_m(PadicAlgCl p) ≃* μ_m(κ)`.

This is the general `Valued.rootsOfUnityResidueEquiv`: `O` is henselian
(`PadicAlgCl.instHenselianLocalRingInteger`), and `m` is a unit of `O` because `κ` has
characteristic `p` (`IsLocalRing.isUnit_natCast_iff_not_dvd`).

Specializing the general local-field unramified-extension results in
`TauCeti.NumberTheory.LocalField.Unramified.Existence` and
`TauCeti.NumberTheory.LocalField.Unramified.Maximal` to `K = ℚ_[p]` (where `Nat.card 𝓀[ℚ_[p]] = p`),
every `ℚ_p`-automorphism `σ` of `PadicAlgCl p` acts on `(p ^ k - 1)`-th roots of unity as
`ζ ↦ ζ ^ p ^ j` for some `j < k` (`exists_lt_apply_eq_pow_prime_pow_of_pow_eq_one`, and for any
prime-to-`p` root of unity, `exists_apply_eq_pow_prime_pow`), and the degree of `ζ` over `ℚ_p`
divides `k` (`natDegree_minpoly_dvd_of_pow_prime_pow_sub_one`) and is at most `k`
(`natDegree_minpoly_le_of_pow_prime_pow_sub_one`).

## Main definitions and results

* `TauCeti.PadicAlgCl.rootsOfUnityResidueEquiv`: reduction `μ_m(PadicAlgCl p) ≃* μ_m(κ)` for `m`
  prime to `p`.
* `TauCeti.PadicAlgCl.exists_lt_apply_eq_pow_prime_pow_of_pow_eq_one`: if
  `ζ ^ (p ^ k - 1) = 1` with `k ≠ 0`, every `σ ∈ Gal(PadicAlgCl p / ℚ_[p])` sends `ζ` to
  `ζ ^ p ^ j` for some `j < k`.
* `TauCeti.PadicAlgCl.exists_apply_eq_pow_prime_pow`: if `ζ ^ m = 1` with `¬ p ∣ m`,
  every `σ ∈ Gal(PadicAlgCl p / ℚ_[p])` sends `ζ` to `ζ ^ p ^ j` for some `j : ℕ`.
* `TauCeti.PadicAlgCl.natDegree_minpoly_dvd_of_pow_prime_pow_sub_one`: if `ζ ^ (p ^ k - 1) = 1`
  with `k ≠ 0`, then `(minpoly ℚ_[p] ζ).natDegree ∣ k`.
* `TauCeti.PadicAlgCl.natDegree_minpoly_le_of_pow_prime_pow_sub_one`: if `ζ ^ (p ^ k - 1) = 1` with
  `k ≠ 0`, then `(minpoly ℚ_[p] ζ).natDegree ≤ k`.

## Provenance

The Frobenius-action and degree-bound statements are adapted from `New.exists_apply_eq_pow` in
`grh/src/Lib/ClassField/Places/TameInertia.lean` and `New.Selmer.natDegree_minpoly_le_of_pow_eq_one`
in `grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), proved here via the general local-field unramified-extension API.
-/

public section

noncomputable section

open IsLocalRing Valued

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- **Roots of unity of prime-to-`p` order reduce isomorphically**: for `m` prime to `p`,
reduction modulo the maximal ideal of `𝒪[PadicAlgCl p]` is an isomorphism from the `m`-th roots of
unity of `PadicAlgCl p` onto those of its residue field. It unfolds to
`Valued.rootsOfUnityResidueEquiv`, whose evaluation lemmas apply to it. -/
abbrev rootsOfUnityResidueEquiv (hm : ¬ p ∣ m) :
    rootsOfUnity m (PadicAlgCl p) ≃* rootsOfUnity m 𝓀[PadicAlgCl p] :=
  Valued.rootsOfUnityResidueEquiv
    (isUnit_natCast_iff_not_dvd.mpr (by rwa [ringChar.eq 𝓀[PadicAlgCl p] p]))

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` sends a `(p ^ k - 1)`-th root of unity (`k ≠ 0`)
to its `p ^ j`-th power for some `j < k`. -/
theorem exists_lt_apply_eq_pow_prime_pow_of_pow_eq_one {k : ℕ} (hk : k ≠ 0)
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j < k, σ ζ = ζ ^ p ^ j := by
  obtain ⟨j, hj, hact⟩ :=
    exists_lt_apply_eq_pow_natCard_pow_of_pow_natCard_pow_eq_self (K := ℚ_[p]) hk σ
  have hfix : ζ ^ p ^ k = ζ := by
    rw [← pow_sub_one_mul (pow_ne_zero k (Fact.out : p.Prime).ne_zero), hζ, one_mul]
  exact ⟨j, hj, by simpa only [Padic.natCard_residueField] using hact ζ (by
    simpa only [Padic.natCard_residueField] using hfix)⟩

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` sends a prime-to-`p` root of unity `ζ` to
`ζ ^ p ^ j` for some `j : ℕ`. -/
theorem exists_apply_eq_pow_prime_pow (hm : ¬ p ∣ m) {ζ : PadicAlgCl p}
    (hζ : ζ ^ m = 1) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j : ℕ, σ ζ = ζ ^ p ^ j := by
  have hcop : (Nat.card 𝓀[ℚ_[p]]).Coprime m := by
    rw [show Nat.card 𝓀[ℚ_[p]] = p from Padic.natCard_residueField p]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm
  obtain ⟨j, hact⟩ := exists_apply_eq_pow_natCard_pow_of_pow_eq_one (K := ℚ_[p]) hcop σ
  exact ⟨j, by simpa only [Padic.natCard_residueField] using hact ζ hζ⟩

/-- An element `ζ` of `PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1` (`k ≠ 0`) has minimal polynomial
over `ℚ_p` of degree dividing `k`. -/
theorem natDegree_minpoly_dvd_of_pow_prime_pow_sub_one {k : ℕ} (hk : k ≠ 0) {ζ : PadicAlgCl p}
    (hζ : ζ ^ (p ^ k - 1) = 1) : (minpoly ℚ_[p] ζ).natDegree ∣ k := by
  have hfix : ζ ^ Nat.card 𝓀[ℚ_[p]] ^ k = ζ := by
    rw [show Nat.card 𝓀[ℚ_[p]] = p from Padic.natCard_residueField p,
      ← pow_sub_one_mul (pow_ne_zero k (Fact.out : p.Prime).ne_zero), hζ, one_mul]
  exact natDegree_minpoly_dvd_of_pow_natCard_pow_eq_self (K := ℚ_[p]) hk hfix

/-- An element `ζ` of `PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1` (`k ≠ 0`) has minimal polynomial
of degree at most `k` over `ℚ_p`. -/
theorem natDegree_minpoly_le_of_pow_prime_pow_sub_one {k : ℕ} (hk : k ≠ 0) {ζ : PadicAlgCl p}
    (hζ : ζ ^ (p ^ k - 1) = 1) : (minpoly ℚ_[p] ζ).natDegree ≤ k :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (natDegree_minpoly_dvd_of_pow_prime_pow_sub_one hk hζ)

end TauCeti.PadicAlgCl
