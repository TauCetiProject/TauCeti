/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity

/-!
# Tame types from roots of unity over `ℤ_p`

For `p, r : ℕ`, let `lcmPowSubOne p r = lcm_{1 ≤ i ≤ r} (p ^ i - 1)`. A predicate `K` on
polynomials over a commutative `ℤ_[p]`-algebra `O` is a **tame type** (`TauCeti.IsTameType p r N K`)
if `K` holds for `X ^ lcmPowSubOne p r - 1` and for the image in `O[X]` of some monic polynomial in
`ℤ_[p][X]` of degree at most `N`.

When `PadicAlgCl p` is a compatible `O`-algebra (`IsScalarTower ℤ_[p] O (PadicAlgCl p)`), any
predicate `K` that holds whenever a polynomial vanishes on a finite set `S` of at most `N` roots of
unity of orders `p ^ a - 1` (`1 ≤ a ≤ r`) is a tame type for `(p, r, N * r)`
(`TauCeti.PadicAlgCl.isTameType_of_roots`).

## Main definitions and results

* `TauCeti.lcmPowSubOne`: `lcm_{1 ≤ i ≤ r} (p ^ i - 1)`, with `lcmPowSubOne_def`,
  `lcmPowSubOne_zero`, `dvd_lcmPowSubOne`, `lcmPowSubOne_dvd_iff`, `lcmPowSubOne_ne_zero`,
  `lcmPowSubOne_pos`, `lcmPowSubOne_dvd_lcmPowSubOne`, and `pow_lcmPowSubOne_eq_one` (for any
  monoid).
* `TauCeti.IsTameType`: tame-type predicate on `O[X]` for a `ℤ_[p]`-algebra `O`, with
  `isTameType_iff`, `IsTameType.mono_right`, and `IsTameType.mono`.
* `TauCeti.PadicAlgCl.isTameType_of_roots`: any polynomial predicate holding on all polynomials
  vanishing on a finite set `S` (`S.card ≤ N`) of `(p ^ a - 1)`-th roots of unity (`1 ≤ a ≤ r`) in
  `PadicAlgCl p` is a tame type for `(p, r, N * r)`.

## Provenance

`IsTameType` and `isTameType_of_roots` are adapted from `New.Lift.IsTameType` in
`grh/src/New/Congruences/Lifting/CupOrthogonalityBounds.lean` and `New.Selmer.isTameType_of_roots`
in `grh/src/New/Congruences/LocalLoss/LocalLattices.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
proved directly via `minpoly ℤ_[p] ζ` and `IsIntegrallyClosed` without auxiliary Witt vectors.
-/

public section

noncomputable section

open scoped Polynomial

namespace TauCeti

/-- The least common multiple `lcm_{1 ≤ i ≤ r} (p ^ i - 1)`. -/
def lcmPowSubOne (p r : ℕ) : ℕ :=
  (Finset.Icc 1 r).lcm fun i ↦ p ^ i - 1

/-- Definitional formula for `lcmPowSubOne p r`. -/
theorem lcmPowSubOne_def (p r : ℕ) :
    lcmPowSubOne p r = (Finset.Icc 1 r).lcm fun i ↦ p ^ i - 1 := by
  simp [lcmPowSubOne]

/-- For `r = 0`, `lcmPowSubOne p 0 = 1`. -/
@[simp]
theorem lcmPowSubOne_zero (p : ℕ) : lcmPowSubOne p 0 = 1 := by
  simp [lcmPowSubOne]

/-- For `1 ≤ a ≤ r`, `p ^ a - 1` divides `lcmPowSubOne p r`. -/
theorem dvd_lcmPowSubOne {p r a : ℕ} (ha : a ∈ Finset.Icc 1 r) :
    p ^ a - 1 ∣ lcmPowSubOne p r :=
  Finset.dvd_lcm (f := fun i ↦ p ^ i - 1) ha

/-- Universal property of `lcmPowSubOne p r`. -/
theorem lcmPowSubOne_dvd_iff {p r n : ℕ} :
    lcmPowSubOne p r ∣ n ↔ ∀ a ∈ Finset.Icc 1 r, p ^ a - 1 ∣ n := by
  rw [lcmPowSubOne_def, Finset.lcm_dvd_iff]

/-- For `1 < p`, `lcmPowSubOne p r` is nonzero. -/
theorem lcmPowSubOne_ne_zero {p : ℕ} (hp : 1 < p) (r : ℕ) : lcmPowSubOne p r ≠ 0 := by
  rw [lcmPowSubOne_def, ne_eq, Finset.lcm_eq_zero_iff]
  rintro ⟨a, ha, ha0⟩
  have h1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hgt : 1 < p ^ a := one_lt_pow₀ hp (by omega)
  omega

/-- For `1 < p`, `lcmPowSubOne p r` is positive. -/
theorem lcmPowSubOne_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < lcmPowSubOne p r :=
  Nat.pos_of_ne_zero (lcmPowSubOne_ne_zero hp r)

/-- Monotonicity of `lcmPowSubOne p r` in `r` under divisibility. -/
theorem lcmPowSubOne_dvd_lcmPowSubOne {p r s : ℕ} (h : r ≤ s) :
    lcmPowSubOne p r ∣ lcmPowSubOne p s :=
  lcmPowSubOne_dvd_iff.mpr fun _ ha ↦
    dvd_lcmPowSubOne (Finset.Icc_subset_Icc_right h ha)

/-- In any monoid, every element satisfying `ζ ^ (p ^ a - 1) = 1` with `1 ≤ a ≤ r` satisfies
`ζ ^ lcmPowSubOne p r = 1`. -/
theorem pow_lcmPowSubOne_eq_one {M : Type*} [Monoid M] {p r a : ℕ} (ha : a ∈ Finset.Icc 1 r)
    {ζ : M} (hζ : ζ ^ (p ^ a - 1) = 1) :
    ζ ^ lcmPowSubOne p r = 1 := by
  obtain ⟨m, hm⟩ := dvd_lcmPowSubOne (p := p) ha
  rw [hm, pow_mul, hζ, one_pow]

/-- A predicate `K` on polynomials over a `ℤ_[p]`-algebra `O` is a **tame type** for `(p, r, N)` if
it holds for `X ^ lcmPowSubOne p r - 1` and for the image in `O[X]` of some monic polynomial in
`ℤ_[p][X]` of degree at most `N`. -/
def IsTameType (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (r N : ℕ) (K : O[X] → Prop) : Prop :=
  K (Polynomial.X ^ lcmPowSubOne p r - 1) ∧
    ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ N ∧ K (q.map (algebraMap ℤ_[p] O))

/-- Characterizing `IsTameType p r N K` by its two defining conditions. -/
theorem isTameType_iff (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    (r N : ℕ) (K : O[X] → Prop) :
    IsTameType p r N K ↔
      K (Polynomial.X ^ lcmPowSubOne p r - 1) ∧
        ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ N ∧ K (q.map (algebraMap ℤ_[p] O)) := by
  simp [IsTameType]

/-- Weakening the degree bound `N` in `IsTameType`. -/
theorem IsTameType.mono_right {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    {r N N' : ℕ} {K : O[X] → Prop} (hK : IsTameType p r N K) (hN : N ≤ N') :
    IsTameType p r N' K := by
  rcases (isTameType_iff p r N K).mp hK with ⟨h1, q, hq_monic, hq_deg, hqK⟩
  exact (isTameType_iff p r N' K).mpr ⟨h1, q, hq_monic, hq_deg.trans hN, hqK⟩

/-- Weakening the polynomial predicate `K` in `IsTameType`. -/
theorem IsTameType.mono {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    {r N : ℕ} {K K' : O[X] → Prop} (hK : IsTameType p r N K) (h : ∀ Q, K Q → K' Q) :
    IsTameType p r N K' := by
  rcases (isTameType_iff p r N K).mp hK with ⟨h1, q, hq_monic, hq_deg, hqK⟩
  exact (isTameType_iff p r N K').mpr ⟨h _ h1, q, hq_monic, hq_deg, h _ hqK⟩

end TauCeti

namespace TauCeti.PadicAlgCl

/-- **Tame types from roots of unity.** Let `O` be a commutative `ℤ_[p]`-algebra such that
`PadicAlgCl p` is an `O`-algebra compatible with `ℤ_[p]` (`IsScalarTower ℤ_[p] O (PadicAlgCl p)`),
and let `S` be a finite set of at most `N` elements of `PadicAlgCl p`, each satisfying
`y ^ (p ^ a - 1) = 1` for some `1 ≤ a ≤ r`. Any predicate `K` on `O[X]` that holds for every
polynomial vanishing on `S` is a tame type for `(p, r, N * r)`. -/
theorem isTameType_of_roots {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    [Algebra O (PadicAlgCl p)] [IsScalarTower ℤ_[p] O (PadicAlgCl p)]
    {r N : ℕ} (S : Finset (PadicAlgCl p)) (hcard : S.card ≤ N)
    (hS : ∀ y ∈ S, ∃ a ∈ Finset.Icc 1 r, y ^ (p ^ a - 1) = 1)
    {K : O[X] → Prop} (hK : ∀ Q : O[X], (∀ y ∈ S, Polynomial.aeval y Q = 0) → K Q) :
    IsTameType p r (N * r) K := by
  refine (isTameType_iff p r (N * r) K).mpr ⟨hK _ fun y hy ↦ ?_, ?_⟩
  · obtain ⟨a, ha, hy_pow⟩ := hS y hy
    simp [pow_lcmPowSubOne_eq_one ha hy_pow]
  · obtain ⟨q, hq_monic, hq_deg, hq_zero⟩ :=
      exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_prime_pow_sub_one_eq_one S hS
    refine ⟨q, hq_monic, hq_deg.trans (Nat.mul_le_mul_right r hcard), hK _ fun y hy ↦ ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact hq_zero y hy

end TauCeti.PadicAlgCl
