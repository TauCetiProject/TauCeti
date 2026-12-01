/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.CharP.LocalRing
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
public import TauCeti.Topology.Algebra.Valued.RootsOfUnity
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import TauCeti.Algebra.Group.Pow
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
* `TauCeti.PadicAlgCl.isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one` and
  `TauCeti.PadicAlgCl.natDegree_minpoly_padicInt_dvd_of_pow_prime_pow_sub_one_eq_one`: if
  `ζ ^ (p ^ k - 1) = 1`, then `ζ` is integral over `ℤ_[p]` (for `k ≠ 0`) and
  `(minpoly ℤ_[p] ζ).natDegree ∣ k`.
* `TauCeti.PadicAlgCl.tameExponent`, `TauCeti.PadicAlgCl.tameExponent_def`,
  `TauCeti.PadicAlgCl.tameExponent_zero`, `TauCeti.PadicAlgCl.dvd_tameExponent`, and
  `TauCeti.PadicAlgCl.pow_tameExponent_eq_one`: the tame exponent `lcm_{1 ≤ i ≤ r} (p ^ i - 1)`
  kills every `(p ^ a - 1)`-th root of unity with `1 ≤ a ≤ r`.
* `TauCeti.PadicAlgCl.exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_eq_one`: any finite
  set `S` of such roots of unity is annihilated by a monic polynomial over `ℤ_[p]` of degree at
  most `S.card * r`.
* `TauCeti.PadicAlgCl.IsTameType`, `TauCeti.PadicAlgCl.isTameType_iff`, and
  `TauCeti.PadicAlgCl.isTameType_of_roots`: a polynomial predicate over a `ℤ_[p]`-algebra `O`
  (compatible with `PadicAlgCl p`) that holds whenever a polynomial vanishes on `S` (`S.card ≤ N`)
  is a tame type for `(p, r, N * r)`.

## Provenance

The Frobenius-action and degree-divisibility statements are adapted from `New.exists_apply_eq_pow`
in `grh/src/Lib/ClassField/Places/TameInertia.lean` and
`New.Selmer.natDegree_minpoly_le_of_pow_eq_one` in
`grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), proved here via the general local-field unramified-extension API.
`IsTameType` and `isTameType_of_roots` are adapted from `New.Lift.IsTameType` in
`grh/src/New/Congruences/Lifting/CupOrthogonalityBounds.lean` and `New.Selmer.isTameType_of_roots`
in `grh/src/New/Congruences/LocalLoss/LocalLattices.lean` of `grh-lean` (same commit and license),
proved directly via `minpoly ℤ_[p] ζ` and `IsIntegrallyClosed` without auxiliary Witt vectors.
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

private theorem pow_prime_pow_eq_self {k : ℕ} {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1) :
    ζ ^ Nat.card (ResidueField (ValuativeRel.valuation ℚ_[p]).integer) ^ k = ζ := by
  rw [Padic.natCard_residueField]
  exact pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero k (Fact.out : p.Prime).ne_zero) hζ

/-- Every `ℚ_p`-automorphism of `PadicAlgCl p` acts on all `(p ^ k - 1)`-th roots of unity
(`k ≠ 0`) as `ζ ↦ ζ ^ p ^ j` for a single `j < k`. -/
theorem exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one {k : ℕ} (hk : k ≠ 0)
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ j < k, ∀ ζ : PadicAlgCl p, ζ ^ (p ^ k - 1) = 1 → σ ζ = ζ ^ p ^ j := by
  obtain ⟨j, hj, hact⟩ :=
    exists_lt_forall_apply_eq_pow_natCard_pow_of_pow_natCard_pow_eq_self (K := ℚ_[p]) hk σ
  exact ⟨j, hj, fun ζ hζ ↦ by
    simpa only [Padic.natCard_residueField] using hact ζ (pow_prime_pow_eq_self hζ)⟩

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
  natDegree_minpoly_dvd_of_pow_natCard_pow_eq_self (K := ℚ_[p]) (pow_prime_pow_eq_self hζ)

section TameType

open scoped Polynomial

/-- An element `ζ : PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1` (`k ≠ 0`) is integral over `ℤ_[p]`. -/
theorem isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one {k : ℕ} (hk : k ≠ 0)
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1) : IsIntegral ℤ_[p] ζ := by
  have hpos : 0 < p ^ k - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hk)
  refine ⟨Polynomial.X ^ (p ^ k - 1) - 1, Polynomial.monic_X_pow_sub_C 1 hpos.ne', ?_⟩
  simp [hζ]

/-- An element `ζ : PadicAlgCl p` with `ζ ^ (p ^ k - 1) = 1` has minimal polynomial over `ℤ_[p]` of
degree dividing `k`. -/
theorem natDegree_minpoly_padicInt_dvd_of_pow_prime_pow_sub_one_eq_one {k : ℕ}
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ k - 1) = 1) :
    (minpoly ℤ_[p] ζ).natDegree ∣ k := by
  by_cases hk : k = 0
  · simp [hk]
  have hint := isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one hk hζ
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hint
  have hdeg : (minpoly ℤ_[p] ζ).natDegree = (minpoly ℚ_[p] ζ).natDegree := by
    rw [hmap, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])]
  rw [hdeg]
  exact natDegree_minpoly_dvd_of_pow_prime_pow_sub_one_eq_one hζ

/-- The tame inertia exponent `lcm_{1 ≤ i ≤ r} (p ^ i - 1)`. -/
def tameExponent (p r : ℕ) : ℕ :=
  (Finset.Icc 1 r).lcm fun i ↦ p ^ i - 1

/-- Definitional formula for `tameExponent p r`. -/
theorem tameExponent_def (p r : ℕ) :
    tameExponent p r = (Finset.Icc 1 r).lcm fun i ↦ p ^ i - 1 :=
  (rfl)

/-- For `r = 0`, the tame exponent is `1`. -/
@[simp]
theorem tameExponent_zero (p : ℕ) : tameExponent p 0 = 1 := by
  simp [tameExponent]

/-- For `1 ≤ a ≤ r`, `p ^ a - 1` divides `tameExponent p r`. -/
theorem dvd_tameExponent {p r a : ℕ} (ha : a ∈ Finset.Icc 1 r) :
    p ^ a - 1 ∣ tameExponent p r :=
  Finset.dvd_lcm (f := fun i ↦ p ^ i - 1) ha

/-- Every `(p ^ a - 1)`-th root of unity with `1 ≤ a ≤ r` is a `tameExponent p r`-th root of
unity. -/
theorem pow_tameExponent_eq_one {r a : ℕ} (ha : a ∈ Finset.Icc 1 r)
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ a - 1) = 1) :
    ζ ^ tameExponent p r = 1 := by
  obtain ⟨m, hm⟩ := dvd_tameExponent (p := p) ha
  rw [hm, pow_mul, hζ, one_pow]

/-- **Integral annihilating polynomial of bounded degree for tame roots of unity.** Any finite set
`S` of elements of `PadicAlgCl p`, each satisfying `y ^ (p ^ a - 1) = 1` for some `1 ≤ a ≤ r`, is
annihilated by a monic polynomial `q ∈ ℤ_[p][X]` of degree at most `S.card * r`. -/
theorem exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_eq_one {r : ℕ}
    (S : Finset (PadicAlgCl p))
    (hS : ∀ y ∈ S, ∃ a ∈ Finset.Icc 1 r, y ^ (p ^ a - 1) = 1) :
    ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ S.card * r ∧
      ∀ y ∈ S, Polynomial.aeval y q = 0 := by
  refine ⟨∏ y ∈ S, minpoly ℤ_[p] y, ?_, ?_, ?_⟩
  · refine Polynomial.monic_prod_of_monic S _ fun y hy ↦ ?_
    obtain ⟨a, ha, hy_pow⟩ := hS y hy
    have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
    exact minpoly.monic (isIntegral_padicInt_of_pow_prime_pow_sub_one_eq_one ha0 hy_pow)
  · calc (∏ y ∈ S, minpoly ℤ_[p] y).natDegree
        ≤ ∑ y ∈ S, (minpoly ℤ_[p] y).natDegree := Polynomial.natDegree_prod_le S _
      _ ≤ ∑ _y ∈ S, r := Finset.sum_le_sum fun y hy ↦ by
          obtain ⟨a, ha, hy_pow⟩ := hS y hy
          have ha_mem := Finset.mem_Icc.mp ha
          have hdvd := natDegree_minpoly_padicInt_dvd_of_pow_prime_pow_sub_one_eq_one hy_pow
          exact (Nat.le_of_dvd (by omega) hdvd).trans ha_mem.2
      _ = S.card * r := by simp
  · intro y hy
    rw [map_prod]
    exact Finset.prod_eq_zero hy (minpoly.aeval ℤ_[p] y)

/-- A predicate `K` on polynomials over a `ℤ_[p]`-algebra `O` is a **tame type** for `(p, r, N)` if
it holds for `X ^ tameExponent p r - 1` and for the image in `O[X]` of some monic polynomial in
`ℤ_[p][X]` of degree at most `N`. -/
def IsTameType (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (r N : ℕ) (K : O[X] → Prop) : Prop :=
  K (Polynomial.X ^ tameExponent p r - 1) ∧
    ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ N ∧ K (q.map (algebraMap ℤ_[p] O))

/-- Characterizing `IsTameType p r N K` by its two defining conditions. -/
theorem isTameType_iff (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (r N : ℕ) (K : O[X] → Prop) :
    IsTameType p r N K ↔
      K (Polynomial.X ^ tameExponent p r - 1) ∧
        ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ N ∧ K (q.map (algebraMap ℤ_[p] O)) :=
  Iff.rfl

/-- **Tame types from roots of unity.** Let `O` be a commutative `ℤ_[p]`-algebra such that
`PadicAlgCl p` is an `O`-algebra compatible with `ℤ_[p]` (`IsScalarTower ℤ_[p] O (PadicAlgCl p)`),
and let `S` be a finite set of at most `N` elements of `PadicAlgCl p`, each satisfying
`y ^ (p ^ a - 1) = 1` for some `1 ≤ a ≤ r`. Any predicate `K` on `O[X]` that holds for every
polynomial vanishing on `S` is a tame type for `(p, r, N * r)`. -/
theorem isTameType_of_roots {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    [Algebra O (PadicAlgCl p)] [IsScalarTower ℤ_[p] O (PadicAlgCl p)]
    {r N : ℕ} (S : Finset (PadicAlgCl p)) (hcard : S.card ≤ N)
    (hS : ∀ y ∈ S, ∃ a ∈ Finset.Icc 1 r, y ^ (p ^ a - 1) = 1)
    {K : O[X] → Prop} (hK : ∀ Q : O[X], (∀ y ∈ S, Polynomial.aeval y Q = 0) → K Q) :
    IsTameType p r (N * r) K := by
  refine (isTameType_iff p r (N * r) K).mpr ⟨hK _ fun y hy ↦ ?_, ?_⟩
  · obtain ⟨a, ha, hy_pow⟩ := hS y hy
    simp [pow_tameExponent_eq_one ha hy_pow]
  · obtain ⟨q, hq_monic, hq_deg, hq_zero⟩ :=
      exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_eq_one S hS
    refine ⟨q, hq_monic, hq_deg.trans (Nat.mul_le_mul_right r hcard), hK _ fun y hy ↦ ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact hq_zero y hy

end TameType

end TauCeti.PadicAlgCl
