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
import TauCeti.NumberTheory.LocalField.Unramified.Existence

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
`TauCeti.NumberTheory.LocalField.Unramified.Existence` to `K = ℚ_[p]` (where
`Nat.card 𝓀[ℚ_[p]] = p`):

* For `k ≠ 0`, every `ℚ_p`-automorphism `σ` of `PadicAlgCl p` admits a single exponent `j < k`
  such that `σ ζ = ζ ^ p ^ j` for all `(p ^ k - 1)`-th roots of unity `ζ`
  (`exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one`).
* For any `m` not divisible by `p`, every `ℚ_p`-automorphism `σ` of `PadicAlgCl p` admits a
  single exponent `j : ℕ` such that `σ ζ = ζ ^ p ^ j` for all `m`-th roots of unity `ζ`
  (`exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one`).
* For any `k : ℕ` and any `ζ : PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1`, the degree of `ζ` over
  `ℚ_p` divides `k` (`natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one`).

## Main definitions and results

* `TauCeti.PadicAlgCl.rootsOfUnityResidueEquiv`: reduction `μ_m(PadicAlgCl p) ≃* μ_m(κ)` for `m`
  prime to `p`.
* `TauCeti.PadicAlgCl.exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one`: for `k ≠ 0`, every
  `σ ∈ Gal(PadicAlgCl p / ℚ_[p])` acts on all `(p ^ k - 1)`-th roots of unity as `ζ ↦ ζ ^ p ^ j`
  for a single `j < k`.
* `TauCeti.PadicAlgCl.exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one`: for `¬ p ∣ m`, every
  `σ ∈ Gal(PadicAlgCl p / ℚ_[p])` acts on all `m`-th roots of unity as `ζ ↦ ζ ^ p ^ j` for a
  single `j : ℕ`.
* `TauCeti.PadicAlgCl.natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one`: if
  `ζ ^ (p ^ k - 1) = 1`, then `(minpoly ℚ_[p] ζ).natDegree ∣ k`.

## Provenance

The Frobenius-action and degree-divisibility statements are adapted from `New.exists_apply_eq_pow`
in `grh/src/Lib/ClassField/Places/TameInertia.lean` and
`New.Selmer.natDegree_minpoly_le_of_pow_eq_one` in
`grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `grh-lean`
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

private theorem pow_eq_self_of_pow_sub_one_eq_one {n : ℕ} (hn : n ≠ 0) {ζ : PadicAlgCl p}
    (hζ : ζ ^ (n - 1) = 1) : ζ ^ n = ζ := by
  rw [← pow_sub_one_mul hn, hζ, one_mul]

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` acts on all `(p ^ k - 1)`-th roots of unity
(`k ≠ 0`) as `ζ ↦ ζ ^ p ^ j` for a single `j < k`. -/
theorem exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one {k : ℕ} (hk : k ≠ 0)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j < k, ∀ ζ : PadicAlgCl p, ζ ^ (p ^ k - 1) = 1 → σ ζ = ζ ^ p ^ j := by
  obtain ⟨j, hj, hact⟩ :=
    exists_lt_forall_apply_eq_pow_natCard_pow_of_pow_natCard_pow_eq_self (K := ℚ_[p]) hk σ
  refine ⟨j, hj, fun ζ hζ ↦ ?_⟩
  simpa only [Padic.natCard_residueField] using hact ζ (by
    simpa only [Padic.natCard_residueField] using
      pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero k (Fact.out : p.Prime).ne_zero) hζ)

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` acts on all `m`-th roots of unity (`¬ p ∣ m`) as
`ζ ↦ ζ ^ p ^ j` for a single `j : ℕ`. -/
theorem exists_forall_apply_eq_pow_prime_pow_of_pow_eq_one (hm : ¬ p ∣ m)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j : ℕ, ∀ ζ : PadicAlgCl p, ζ ^ m = 1 → σ ζ = ζ ^ p ^ j := by
  obtain ⟨j, hact⟩ := exists_forall_apply_eq_pow_natCard_pow_of_pow_eq_one (K := ℚ_[p])
    (by rw [Padic.natCard_residueField]; exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm) σ
  exact ⟨j, fun ζ hζ ↦ by simpa only [Padic.natCard_residueField] using hact ζ hζ⟩

/-- An element `ζ` of `PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1` has minimal polynomial over `ℚ_p`
of degree dividing `k`. -/
theorem natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one {k : ℕ} {ζ : PadicAlgCl p}
    (hζ : ζ ^ (p ^ k - 1) = 1) : (minpoly ℚ_[p] ζ).natDegree ∣ k :=
  natDegree_minpoly_dvd_of_pow_natCard_pow_eq_self (K := ℚ_[p])
    (by simpa only [Padic.natCard_residueField] using
      pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero k (Fact.out : p.Prime).ne_zero) hζ)

end TauCeti.PadicAlgCl
