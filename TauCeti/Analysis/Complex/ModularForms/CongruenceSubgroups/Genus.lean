/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Signature
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Cofinite
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

/-!
# The genus formula for modular curves

For a finite-index subgroup `H ≤ SL(2, ℤ)`, let `X(H)` be the compactified quotient of the upper
half-plane by the effective image of `H` in `PSL(2, ℝ)`, a compact Riemann surface. Write
`d = [SL(2, ℤ) : ±H]` for the degree of `X(H) → X(1)`, `ε₂` and `ε₃` for the numbers of elliptic
points of orders `2` and `3`, and `ε∞` for the number of cusps. The topological genus `g` of
`X(H)` is then given by

`g = 1 + d / 12 - ε₂ / 4 - ε₃ / 3 - ε∞ / 2`

(Diamond–Shurman, Theorem 3.1.1). These are the invariants entering the dimension formulas for
spaces of modular forms on `H`.

The formula is Riemann–Hurwitz for `X(H) → X(1)`
(`TauCeti.Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree`),
with the ramification expressed through elliptic orders and cusp counts
(`TauCeti.Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub`). The level-one
curve has genus `0`, one cusp, and elliptic orbits of orders `2` and `3`. The remaining input is
that every elliptic point of `H` has order `2` or `3`, being a translate of `i` or `ρ`, so that
the elliptic defect `∑ (1 - 1 / m)` of `H` is `ε₂ / 2 + 2 ε₃ / 3`.

Specializing the counts already computed gives the genus of `X₀(N)`, `X₁(N)` and `X(N)`. For
example `X₀(2)` has genus `0`, `X₀(11)` has genus `1`, `X₁(13)` has genus `2`, and `X(3)` has
genus `0`.

## Main definitions

* `CongruenceSubgroup.gamma0Genus`: the closed form of the genus of `X₀(N)`, as a rational number.

## Main results

* `Subgroup.mem_ellipticOrbits_map_sl2zToPSL2R_iff`: the elliptic orbits of `H` are those of
  order `2` or `3`.
* `Subgroup.finsum_mem_ellipticOrbits_map_sl2zToPSL2R_comp`: a sum over the elliptic orbits of a
  function `g` of the stabilizer order is `ε₂ • g 2 + ε₃ • g 3`.
* `Subgroup.finsum_mem_ellipticOrbits_map_sl2zToPSL2R`: the elliptic defect of `H` is
  `ε₂ / 2 + 2 ε₃ / 3`.
* `Subgroup.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add`: the genus formula in the
  integral form `12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + d`.
* `Subgroup.genus_compactifiedQuotient_map_sl2zToPSL2R_eq`: the genus formula
  `g = 1 + d / 12 - ε₂ / 4 - ε₃ / 3 - ε∞ / 2`.
* `CongruenceSubgroup.twelve_mul_genus_compactifiedQuotient_Gamma0_add`: the genus of `X₀(N)`,
  and `CongruenceSubgroup.twelve_mul_genus_compactifiedQuotient_Gamma0_add_of_prime` its form
  `12 g + 3 ε₂ + 4 ε₃ = p + 1` at a prime level `p`.
* `CongruenceSubgroup.gamma0Genus_eq_genus`: the genus of `X₀(N)` in closed form,
  `g = 1 + d / 12 - ε₂ / 4 - ε₃ / 3 - ε∞ / 2` with `d = N ∏_{p ∣ N} (1 + 1/p)` and the closed forms
  of `ε₂`, `ε₃` and `ε∞`.
* `CongruenceSubgroup.twenty_four_mul_genus_compactifiedQuotient_Gamma1_add`: the genus of
  `X₁(N)` for `N ≥ 4`, and
  `CongruenceSubgroup.twenty_four_mul_genus_compactifiedQuotient_Gamma1_add_of_prime` its form
  `24 g + 12 (p - 1) = 24 + (p - 1) (p + 1)` at a prime level `p ≥ 5`.
* `CongruenceSubgroup.twelve_mul_genus_compactifiedQuotient_Gamma_add`: the genus of `X(N)` for
  `N ≥ 2`.
* `CongruenceSubgroup.genus_compactifiedQuotient_Gamma0_eq_zero_iff_of_prime`: for a prime `p`,
  `X₀(p)` has genus `0` exactly when `p ∈ {2, 3, 5, 7, 13}`.
* `CongruenceSubgroup.genus_compactifiedQuotient_Gamma0_two`,
  `CongruenceSubgroup.genus_compactifiedQuotient_Gamma0_four`,
  `CongruenceSubgroup.genus_compactifiedQuotient_Gamma0_eleven`,
  `CongruenceSubgroup.genus_compactifiedQuotient_Gamma1_thirteen` and
  `CongruenceSubgroup.genus_compactifiedQuotient_Gamma_three`: `X₀(2)`, `X₀(4)`, `X₀(11)`,
  `X₁(13)` and `X(3)` have genus `0`, `0`, `1`, `2` and `0`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorem 3.1.1 and §§3.7–3.9.
-/

public noncomputable section

open MulAction UpperHalfPlane TauCeti TauCeti.RiemannSurface
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

/-- **The elliptic orbits of a subgroup of `SL(2, ℤ)`** are its orbits with stabilizer of order
`2` or `3` in the effective image: every elliptic point is a translate of `i` or of `ρ`. -/
theorem mem_ellipticOrbits_map_sl2zToPSL2R_iff (q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ) :
    q ∈ (H.map sl2zToPSL2R).ellipticOrbits ↔
      cardStabilizerOnOrbit q = 2 ∨ cardStabilizerOnOrbit q = 3 := by
  induction q using Quotient.inductionOn with
  | h z =>
    rw [quotientMk_mem_ellipticOrbits_iff, cardStabilizerOnOrbit_mk, mem_freeLocus,
      ← card_eq_one]
    refine ⟨fun h ↦ ?_, fun h h1 ↦ by omega⟩
    rcases H.exists_smul_eq_of_card_stabilizer_ne_one h with ⟨_, _, h2⟩ | ⟨_, _, h3⟩
    exacts [Or.inl h2, Or.inr h3]

variable [H.FiniteIndex]

/-- For a finite-index subgroup, there are finitely many orbits of stabilizer order `2` or `3`. -/
private theorem finite_setOf_cardStabilizerOnOrbit_eq {m : ℕ} (hm : m = 2 ∨ m = 3) :
    {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ | cardStabilizerOnOrbit q = m}.Finite :=
  H.isCofinite_map_sl2zToPSL2R.finite_ellipticOrbits.subset fun q hq ↦
    (H.mem_ellipticOrbits_map_sl2zToPSL2R_iff q).mpr (hq ▸ hm)

/-- **Sums over the elliptic orbits of a modular curve.** Every elliptic orbit of a finite-index
subgroup of `SL(2, ℤ)` has stabilizer of order `2` or `3`, so summing a function of the stabilizer
order over the elliptic orbits gives `ε₂` times its value at `2` plus `ε₃` times its value at
`3`. -/
theorem finsum_mem_ellipticOrbits_map_sl2zToPSL2R_comp {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ᶠ q ∈ (H.map sl2zToPSL2R).ellipticOrbits, g (cardStabilizerOnOrbit q) =
      Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} • g 2 +
        Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} •
          g 3 := by
  have hconst (m : ℕ) :
      ∑ᶠ q ∈ {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ | cardStabilizerOnOrbit q = m},
          g (cardStabilizerOnOrbit q) =
        Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = m} •
          g m := by
    rw [finsum_mem_congr rfl fun q (hq : cardStabilizerOnOrbit q = m) ↦ by rw [hq]]
    exact Set.finsum_mem_const _ _
  have hdisj : Disjoint {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ | cardStabilizerOnOrbit q = 2}
      {q | cardStabilizerOnOrbit q = 3} :=
    Set.disjoint_left.mpr fun q h2 h3 ↦ by simp_all
  have hunion : (H.map sl2zToPSL2R).ellipticOrbits =
      {q | cardStabilizerOnOrbit q = 2} ∪ {q | cardStabilizerOnOrbit q = 3} :=
    Set.ext H.mem_ellipticOrbits_map_sl2zToPSL2R_iff
  rw [hunion, finsum_mem_union hdisj (H.finite_setOf_cardStabilizerOnOrbit_eq (Or.inl rfl))
      (H.finite_setOf_cardStabilizerOnOrbit_eq (Or.inr rfl)), hconst, hconst]

/-- **The elliptic defect of a finite-index subgroup of `SL(2, ℤ)`.** Summing `1 - 1 / m` over the
elliptic orbits, of orders `m = 2` and `m = 3`, gives `ε₂ / 2 + 2 ε₃ / 3`. -/
theorem finsum_mem_ellipticOrbits_map_sl2zToPSL2R :
    ∑ᶠ q ∈ (H.map sl2zToPSL2R).ellipticOrbits, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} / 2 +
      2 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} /
        3 := by
  rw [H.finsum_mem_ellipticOrbits_map_sl2zToPSL2R_comp fun m ↦ 1 - (m : ℝ)⁻¹, nsmul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

/-- The modular curve `X(H)` of a finite-index subgroup `H ≤ SL(2, ℤ)` has finite CW type, so its
Euler characteristic and topological genus are defined. -/
instance finiteCWType_compactifiedQuotient_map_sl2zToPSL2R :
    FiniteCWType (H.map sl2zToPSL2R).CompactifiedQuotient :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

/-- **The genus formula for modular curves** (Diamond–Shurman, Theorem 3.1.1), in integral form.
For a finite-index subgroup `H ≤ SL(2, ℤ)`, the genus `g` of `X(H)`, its numbers `ε₂`, `ε₃` of
elliptic points of orders `2` and `3`, and its number `ε∞` of cusps satisfy
`12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + d`, where `d = [SL(2, ℤ) : ±H]` is the degree of
`X(H) → X(1)`. -/
theorem twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add :
    12 * genus (H.map sl2zToPSL2R).CompactifiedQuotient +
        3 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} +
        4 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} +
        6 * Nat.card (H.map sl2zToPSL2R).CuspOrbit =
      12 + H.withCenter.index := by
  have h := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hΓ := ModularGroup.isCofinite_psl2zToPSL2RRange
  -- Riemann–Hurwitz for `X(H) → X(1)`, with `X(1)` of genus `0`
  have hRH : (2 * genus (H.map sl2zToPSL2R).CompactifiedQuotient - 2 : ℝ) =
      H.withCenter.index * (2 * 0 - 2) + ramificationDegree (compactifiedQuotientMap h) := by
    have := Fuchsian.two_mul_genus_compactifiedQuotient_sub_two_eq_index_mul_add_ramificationDegree
      h hΓ
    rw [ModularGroup.genus_compactifiedQuotient, ← relIndex, H.relIndex_map_sl2zToPSL2R] at this
    exact_mod_cast this
  -- the ramification through cusps and elliptic orders, `X(1)` having one cusp and defect `7 / 6`
  have hR := Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub h hΓ
  rw [ModularGroup.finsum_mem_ellipticOrbits_psl2zToPSL2RRange,
    H.finsum_mem_ellipticOrbits_map_sl2zToPSL2R, Nat.card_unique, ← relIndex,
    H.relIndex_map_sl2zToPSL2R] at hR
  rw [hR] at hRH
  rw [← Nat.cast_inj (R := ℝ)]
  push_cast at hRH ⊢
  linarith

/-- **The genus formula for modular curves** (Diamond–Shurman, Theorem 3.1.1). For a finite-index
subgroup `H ≤ SL(2, ℤ)`, the genus of `X(H)` is `1 + d / 12 - ε₂ / 4 - ε₃ / 3 - ε∞ / 2`, where
`d = [SL(2, ℤ) : ±H]` is the degree of `X(H) → X(1)`, `ε₂` and `ε₃` count the elliptic points of
orders `2` and `3`, and `ε∞` counts the cusps. -/
theorem genus_compactifiedQuotient_map_sl2zToPSL2R_eq :
    (genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℚ) =
      1 + H.withCenter.index / 12 -
        Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} /
          4 -
        Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} /
          3 -
        Nat.card (H.map sl2zToPSL2R).CuspOrbit / 2 := by
  have h : (_ : ℚ) = _ := congrArg (Nat.cast : ℕ → ℚ)
    H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  push_cast at h
  linarith

end Subgroup

namespace CongruenceSubgroup

/-- The closed form of the genus of `X₀(N)`, as a rational number:
`1 + d / 12 - ε₂ / 4 - ε₃ / 3 - ε∞ / 2`, with `d = N ∏_{p ∣ N} (1 + 1/p)` the index of `Γ₀(N)` and
the closed forms `gamma0EllipticTwo`, `gamma0EllipticThree` and `gamma0Cusps` of `ε₂`, `ε₃` and
`ε∞` (`CongruenceSubgroup.gamma0Genus_eq_genus`). -/
def gamma0Genus (N : ℕ) : ℚ :=
  1 + N * (∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹)) / 12 - gamma0EllipticTwo N / 4 -
    gamma0EllipticThree N / 3 - gamma0Cusps N / 2

theorem gamma0Genus_def (N : ℕ) :
    gamma0Genus N = 1 + N * (∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹)) / 12 -
      gamma0EllipticTwo N / 4 - gamma0EllipticThree N / 3 - gamma0Cusps N / 2 :=
  (rfl)

variable (N : ℕ) [NeZero N]

/-- **The genus of `X₀(N)`** (Diamond–Shurman, §3.9): `12 g + 3 ε₂ + 4 ε₃ + 6 ε∞` equals
`12 + [SL(2, ℤ) : Γ₀(N)]`, where `ε₂` and `ε₃` count the roots of `x² + 1` and of `x² - x + 1`
modulo `N`, and `ε∞ = ∑_{g ∣ N} φ(gcd(g, N / g))`. -/
theorem twelve_mul_genus_compactifiedQuotient_Gamma0_add :
    12 * genus ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient +
        3 * Nat.card {x : ZMod N // x ^ 2 + 1 = 0} +
        4 * Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} +
        6 * ∑ g ∈ N.divisors, Nat.totient (Nat.gcd g (N / g)) =
      12 + (Gamma0 N).index := by
  rw [← card_orderTwoElliptic_Gamma0, ← card_orderThreeElliptic_Gamma0, ← card_cuspOrbit_Gamma0,
    (Gamma0 N).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add, Gamma0_withCenter]

/-- **The genus of `X₀(p)` for a prime `p`**: there `[SL(2, ℤ) : Γ₀(p)] = p + 1` and `ε∞ = 2`,
so `12 g + 3 ε₂ + 4 ε₃ = p + 1`. -/
theorem twelve_mul_genus_compactifiedQuotient_Gamma0_add_of_prime (hp : N.Prime) :
    12 * genus ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient +
        3 * Fintype.card {x : ZMod N // x ^ 2 + 1 = 0} +
        4 * Fintype.card {x : ZMod N // x ^ 2 - x + 1 = 0} = N + 1 := by
  have : Fact N.Prime := ⟨hp⟩
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add N
  rw [← card_cuspOrbit_Gamma0, card_cuspOrbit_Gamma0_of_prime, Gamma0_prime_index N hp,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  omega

/-- **The genus of `X₀(N)` in closed form**: `g = 1 + d / 12 - ε₂ / 4 - ε₃ / 3 - ε∞ / 2` with
`d = N ∏_{p ∣ N} (1 + 1/p)`, `ε₂ = ∏_{p ∣ N} (1 + χ₄(p))` (or `0` if `4 ∣ N`),
`ε₃ = ∏_{p ∣ N} (1 + (p | 3))` (or `0` if `9 ∣ N`) and `ε∞ = ∑_{d ∣ N} φ(gcd(d, N / d))`. -/
theorem gamma0Genus_eq_genus :
    gamma0Genus N = genus ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient := by
  rw [(Gamma0 N).genus_compactifiedQuotient_map_sl2zToPSL2R_eq, Gamma0_withCenter,
    Gamma0_index_eq_mul_prod_one_add_inv, gamma0Genus_def, gamma0EllipticTwo_eq_card,
    gamma0EllipticThree_eq_card, gamma0Cusps_eq_card]

/-- **The genus of `X₁(N)` for `N ≥ 4`**: then `X₁(N)` has no elliptic points and
`-I ∉ Γ₁(N)`, so `24 g + 12 ε∞ = 24 + [SL(2, ℤ) : Γ₁(N)]`. -/
theorem twenty_four_mul_genus_compactifiedQuotient_Gamma1_add (hN : 4 ≤ N) :
    24 * genus ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient +
        12 * Nat.card ((Gamma1 N).map sl2zToPSL2R).CuspOrbit =
      24 + (Gamma1 N).index := by
  have h := (Gamma1 N).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  have hneg : (-1 : SL(2, ℤ)) ∉ Gamma1 N := neg_one_notMem_Gamma1 (by omega)
  rw [card_orderTwoElliptic_Gamma1, card_orderThreeElliptic_Gamma1] at h
  simp only [show ¬(N = 1 ∨ N = 2) by omega, show ¬(N = 1 ∨ N = 3) by omega, ↓reduceIte] at h
  rw [Matrix.SpecialLinearGroup.index_eq_two_mul_index_withCenter_of_neg_one_notMem hneg]
  omega

/-- **The genus of `X₁(p)` for a prime `p ≥ 5`**: there `[SL(2, ℤ) : Γ₁(p)] = (p - 1) (p + 1)`
and `ε∞ = p - 1`, so `24 g + 12 (p - 1) = 24 + (p - 1) (p + 1)`. -/
theorem twenty_four_mul_genus_compactifiedQuotient_Gamma1_add_of_prime (hp : N.Prime)
    (hN : 5 ≤ N) :
    24 * genus ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient + 12 * (N - 1) =
      24 + (N - 1) * (N + 1) := by
  have : Fact N.Prime := ⟨hp⟩
  have h := twenty_four_mul_genus_compactifiedQuotient_Gamma1_add N (by omega)
  rwa [card_cuspOrbit_Gamma1_of_prime (by omega), Gamma1_prime_index N hp] at h

/-- **The genus of `X(N)` for `N ≥ 2`**: then `X(N)` has no elliptic points and all its cusps have
width `N`, so `12 g + 6 ε∞ = 12 + N ε∞`, that is, `g = 1 + (N - 6) ε∞ / 12`. -/
theorem twelve_mul_genus_compactifiedQuotient_Gamma_add (hN : 2 ≤ N) :
    12 * genus ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient +
        6 * Nat.card ((Gamma N).map sl2zToPSL2R).CuspOrbit =
      12 + N * Nat.card ((Gamma N).map sl2zToPSL2R).CuspOrbit := by
  have h := (Gamma N).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [card_orderTwoElliptic_Gamma, card_orderThreeElliptic_Gamma, ← mul_card_cuspOrbit_Gamma] at h
  simp only [show N ≠ 1 by omega, ↓reduceIte] at h
  omega

/-- The invariants `(d, ε₂, ε₃, ε∞)` of `X₀(p)` for a prime `p`: `d = p + 1`, `ε₂` and `ε₃` count
the roots of `x² + 1` and of `x² - x + 1` modulo `p`, and a prime level has two cusps. -/
private theorem invariants_Gamma0_of_prime (hp : N.Prime) :
    ((Gamma0 N).withCenter.index,
      Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2},
      Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 3},
      Nat.card ((Gamma0 N).map sl2zToPSL2R).CuspOrbit) =
      (N + 1, Fintype.card {x : ZMod N // x ^ 2 + 1 = 0},
        Fintype.card {x : ZMod N // x ^ 2 - x + 1 = 0}, 2) := by
  have : Fact N.Prime := ⟨hp⟩
  rw [Gamma0_withCenter, Gamma0_prime_index N hp, card_orderTwoElliptic_Gamma0,
    card_orderThreeElliptic_Gamma0, card_cuspOrbit_Gamma0_of_prime, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]

/-- **The invariants of `X₀(11)`** are `(d, ε₂, ε₃, ε∞) = (12, 0, 0, 2)`: `d = 11 + 1`, neither
`x² + 1` nor `x² - x + 1` has a root modulo `11`, and a prime level has two cusps. -/
example :
    ((Gamma0 11).withCenter.index,
      Nat.card {q : orbitRel.Quotient ((Gamma0 11).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2},
      Nat.card {q : orbitRel.Quotient ((Gamma0 11).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 3},
      Nat.card ((Gamma0 11).map sl2zToPSL2R).CuspOrbit) = (12, 0, 0, 2) := by
  rw [invariants_Gamma0_of_prime 11 (by decide)]
  decide

/-- **`X₀(11)` has genus `1`**: `d = 12`, `ε₂ = ε₃ = 0` and `ε∞ = 2`, so `g = 1 + 1 - 1`. -/
theorem genus_compactifiedQuotient_Gamma0_eleven :
    genus ((Gamma0 11).map sl2zToPSL2R).CompactifiedQuotient = 1 := by
  have h2 : Fintype.card {x : ZMod 11 // x ^ 2 + 1 = 0} = 0 := by decide
  have h3 : Fintype.card {x : ZMod 11 // x ^ 2 - x + 1 = 0} = 0 := by decide
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add_of_prime 11 (by decide)
  rw [h2, h3] at h
  omega

/-- **The invariants of `X₀(2)`** are `(d, ε₂, ε₃, ε∞) = (3, 1, 0, 2)`: `d = 2 + 1`, `x² + 1` has
the single root `1` modulo `2` while `x² - x + 1` has none, and a prime level has two cusps. -/
example :
    ((Gamma0 2).withCenter.index,
      Nat.card {q : orbitRel.Quotient ((Gamma0 2).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2},
      Nat.card {q : orbitRel.Quotient ((Gamma0 2).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 3},
      Nat.card ((Gamma0 2).map sl2zToPSL2R).CuspOrbit) = (3, 1, 0, 2) := by
  rw [invariants_Gamma0_of_prime 2 Nat.prime_two]
  decide

/-- **`X₀(2)` has genus `0`**: `d = 3`, `ε₂ = 1`, `ε₃ = 0` and `ε∞ = 2`, so
`g = 1 + 1/4 - 1/4 - 1`. -/
theorem genus_compactifiedQuotient_Gamma0_two :
    genus ((Gamma0 2).map sl2zToPSL2R).CompactifiedQuotient = 0 := by
  have h2 : Fintype.card {x : ZMod 2 // x ^ 2 + 1 = 0} = 1 := by decide
  have h3 : Fintype.card {x : ZMod 2 // x ^ 2 - x + 1 = 0} = 0 := by decide
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add_of_prime 2 Nat.prime_two
  rw [h2, h3] at h
  omega

/-- **`X₀(4)` has genus `0`**: `d = 6`, `ε₂ = ε₃ = 0` and `ε∞ = 3`, so `g = 1 + 1/2 - 3/2`. -/
theorem genus_compactifiedQuotient_Gamma0_four :
    genus ((Gamma0 4).map sl2zToPSL2R).CompactifiedQuotient = 0 := by
  have h2 : Nat.card {x : ZMod 4 // x ^ 2 + 1 = 0} = 0 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have h3 : Nat.card {x : ZMod 4 // x ^ 2 - x + 1 = 0} = 0 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hc : ∑ g ∈ Nat.divisors 4, Nat.totient (Nat.gcd g (4 / g)) = 3 := by decide
  have hi : (Gamma0 4).index = 6 := Gamma0_prime_power_index 2 Nat.prime_two 2 two_pos
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add 4
  rw [h2, h3, hc, hi] at h
  omega

/-- **The prime levels of genus zero.** For a prime `p`, the curve `X₀(p)` has genus `0` exactly
when `p` is `2`, `3`, `5`, `7` or `13`. At a prime level `ε₂ = 1 + χ₄(p)` and `ε₃ = 1 + (p | 3)`
are at most `2`, so genus `0` forces `p + 1 = 3 ε₂ + 4 ε₃ ≤ 14`, and `X₀(11)` has genus `1`. -/
theorem genus_compactifiedQuotient_Gamma0_eq_zero_iff_of_prime (hp : N.Prime) :
    genus ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient = 0 ↔
      N = 2 ∨ N = 3 ∨ N = 5 ∨ N = 7 ∨ N = 13 := by
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add_of_prime N hp
  -- at a prime level `ε₂ = 1 + χ₄(N)` and `ε₃ = 1 + (N | 3)`
  have hdvd {q : ℕ} (hq : q.Prime) : ¬ q ^ 2 ∣ N := fun hq2 ↦ by
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).1 ((dvd_pow_self q two_ne_zero).trans hq2)
    have := Nat.le_of_dvd hp.pos hq2
    nlinarith [hp.two_le]
  have h2 := ZMod.natCard_sq_add_one_eq_zero N
  have h3 := ZMod.natCard_sq_sub_self_add_one_eq_zero N
  simp only [show ¬ 4 ∣ N from hdvd Nat.prime_two, show ¬ 9 ∣ N from hdvd Nat.prime_three,
    ↓reduceIte, hp.primeFactors, Finset.prod_singleton, Nat.card_eq_fintype_card] at h2 h3
  have hχ₄ := ZMod.χ₄_nat_eq_if_mod_four N
  have hχ₃ : legendreSym 3 N = 0 ∨ legendreSym 3 N = 1 ∨ legendreSym 3 N = -1 :=
    quadraticChar_isQuadratic (ZMod 3) (N : ℤ)
  constructor
  · intro hg
    have h11 : N ≠ 11 := by
      rintro rfl
      rw [genus_compactifiedQuotient_Gamma0_eleven] at hg
      exact one_ne_zero hg
    -- each of `ε₂` and `ε₃` is at most `2`, so `N + 1 = 3 ε₂ + 4 ε₃ ≤ 14`
    have hle : N ≤ 13 := by split_ifs at hχ₄ <;> omega
    revert hp h11
    clear h hg h2 h3 hdvd hχ₄ hχ₃
    interval_cases N <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · omega
    · omega
    · omega
    · omega
    -- at `13 ≡ 1 (mod 12)` both `-1` and `-3` are squares, so `12 g + 6 + 8 = 14`
    · rw [legendreSym.mod] at h3
      norm_num [legendreSym.at_one] at h2 h3 hχ₄
      omega

/-- **`X₁(13)` has genus `2`**: `[SL(2, ℤ) : Γ₁(13)] = 168`, there are `12` cusps and no elliptic
points, so `g = 1 + 7 - 6`. Using the index `168` in place of the degree `84` would give `9`. -/
theorem genus_compactifiedQuotient_Gamma1_thirteen :
    genus ((Gamma1 13).map sl2zToPSL2R).CompactifiedQuotient = 2 := by
  have h := twenty_four_mul_genus_compactifiedQuotient_Gamma1_add_of_prime 13 (by decide)
    (by norm_num)
  omega

/-- **The degree of `X₁(13) → X(1)` is not the index.** `[SL(2, ℤ) : Γ₁(13)] = 168`, but
`-1 ∉ Γ₁(13)`, so the degree is the projective index `[SL(2, ℤ) : ±Γ₁(13)] = 84`, and with no
elliptic points and `12` cusps the genus is `1 + 7 - 6 = 2`. Putting the index `168` in place of
the degree in the genus formula gives `1 + 14 - 6 = 9` instead. -/
example : (Gamma1 13).index = 168 ∧ (Gamma1 13).withCenter.index = 84 ∧
    (1 + (Gamma1 13).index / 12 -
      Nat.card {q : orbitRel.Quotient ((Gamma1 13).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2} / 4 -
      Nat.card {q : orbitRel.Quotient ((Gamma1 13).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 3} / 3 -
      Nat.card ((Gamma1 13).map sl2zToPSL2R).CuspOrbit / 2 : ℚ) = 9 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hneg : (-1 : SL(2, ℤ)) ∉ Gamma1 13 := neg_one_notMem_Gamma1 (by norm_num)
  have hindex : (Gamma1 13).index = 168 := Gamma1_prime_index 13 Fact.out
  have hdeg := Matrix.SpecialLinearGroup.index_eq_two_mul_index_withCenter_of_neg_one_notMem hneg
  refine ⟨hindex, by omega, ?_⟩
  rw [hindex, card_orderTwoElliptic_Gamma1, card_orderThreeElliptic_Gamma1,
    card_cuspOrbit_Gamma1_of_prime (by norm_num)]
  norm_num

/-- **`X(3)` has genus `0`**: its four cusps have width `3`, so `12 g + 24 = 12 + 12`. -/
theorem genus_compactifiedQuotient_Gamma_three :
    genus ((Gamma 3).map sl2zToPSL2R).CompactifiedQuotient = 0 := by
  have h := twelve_mul_genus_compactifiedQuotient_Gamma_add 3 (by norm_num)
  rw [card_cuspOrbit_Gamma_three] at h
  omega

end CongruenceSubgroup
