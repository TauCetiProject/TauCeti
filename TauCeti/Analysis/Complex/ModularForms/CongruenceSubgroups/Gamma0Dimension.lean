/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
public import TauCeti.NumberTheory.ModularForms.Newforms.Dimension
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.Parity

/-!
# The dimensions of `S_k(Γ₀(N))` and of its newspace in closed form

The invariants of the modular curve `X₀(N)` have closed forms in `N`: the index
`[SL(2, ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1/p)`, the numbers `ε₂ = ∏_{p ∣ N} (1 + χ₄(p))` (or `0`
if `4 ∣ N`) and `ε₃ = ∏_{p ∣ N} (1 + (p | 3))` (or `0` if `9 ∣ N`) of elliptic points of orders
`2` and `3`, and the number `ε∞ = ∑_{d ∣ N} φ(gcd(d, N / d))` of cusps (Diamond–Shurman,
§§3.7–3.9). This file names these closed forms, the genus
`g = 1 + d / 12 - ε₂ / 4 - ε₃ / 3 - ε∞ / 2` they give, and the dimension of `S_k(Γ₀(N))` given by
Riemann–Roch, and proves that they are the actual invariants and dimensions:

* `CongruenceSubgroup.gamma0Genus_eq_genus`: the genus of `X₀(N)` is `gamma0Genus N`;
* `CongruenceSubgroup.finrank_cuspForm_eq_gamma0CuspDim`: in every integral weight `k`,
  `dim S_k(Γ₀(N)) = gamma0CuspDim k N`, which is `g` at `k = 2`,
  `(k - 1)(g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2 - 1) ε∞` at even `k ≥ 4` and `0` otherwise
  (in odd weight since `-1 ∈ Γ₀(N)`, and in weight `k ≤ 0`).

Together with the Möbius inversion of the old/new decomposition
(`TauCeti.natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors`), this gives the
dimension of the trivial-nebentypus newspace as an explicit function of the level:
`dim S_k(N, 1)ⁿᵉʷ = ∑_{M ∣ N} (μ * μ)(N / M) · gamma0CuspDim k M`, and in weight two
`g⁺(N) = ∑_{M ∣ N} (μ * μ)(N / M) · gamma0Genus M`.

## Main definitions

* `CongruenceSubgroup.gamma0EllipticTwo`, `CongruenceSubgroup.gamma0EllipticThree`,
  `CongruenceSubgroup.gamma0Cusps`: the closed forms of `ε₂`, `ε₃` and `ε∞` for `Γ₀(N)`.
* `CongruenceSubgroup.gamma0Genus`: the closed form of the genus of `X₀(N)`.
* `CongruenceSubgroup.gamma0CuspDim`: the closed form of `dim S_k(Γ₀(N))`.

## Main results

* `CongruenceSubgroup.gamma0EllipticTwo_eq_card`, `CongruenceSubgroup.gamma0EllipticThree_eq_card`,
  `CongruenceSubgroup.gamma0Cusps_eq_card`: the closed forms count the elliptic points and the
  cusps.
* `CongruenceSubgroup.gamma0Genus_eq_genus`: the genus of `X₀(N)` in closed form.
* `CongruenceSubgroup.finrank_cuspForm_eq_gamma0CuspDim`: `dim S_k(Γ₀(N))` in closed form, in
  every weight.
* `TauCeti.natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_gamma0CuspDim`: the
  dimension of the trivial-nebentypus newspace in closed form, in every weight.
* `TauCeti.newDimension_eq_sum_gamma0Genus`: `g⁺(N) = ∑_{M ∣ N} (μ * μ)(N / M) · gamma0Genus M`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorems 3.1.1, 3.5.1 and 5.8.3, and §§3.7–3.9.
* Greg Martin, *Dimensions of the spaces of cusp forms and newforms on `Γ₀(N)` and `Γ₁(N)`*,
  J. Number Theory 112 (2005), 298–331.
-/

public section

open MulAction UpperHalfPlane TauCeti TauCeti.RiemannSurface Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace CongruenceSubgroup

/-- The closed form of the number `ε₂` of elliptic points of order two of `Γ₀(N)`: `0` if
`4 ∣ N`, and `∏_{p ∣ N} (1 + χ₄(p))` otherwise (`CongruenceSubgroup.gamma0EllipticTwo_eq_card`). -/
def gamma0EllipticTwo (N : ℕ) : ℚ :=
  if 4 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + ZMod.χ₄ p : ℚ)

/-- The closed form of the number `ε₃` of elliptic points of order three of `Γ₀(N)`: `0` if
`9 ∣ N`, and `∏_{p ∣ N} (1 + (p | 3))` otherwise
(`CongruenceSubgroup.gamma0EllipticThree_eq_card`). -/
def gamma0EllipticThree (N : ℕ) : ℚ :=
  if 9 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + legendreSym 3 p : ℚ)

/-- The closed form `∑_{d ∣ N} φ(gcd(d, N / d))` of the number `ε∞` of cusps of `Γ₀(N)`
(`CongruenceSubgroup.gamma0Cusps_eq_card`). -/
def gamma0Cusps (N : ℕ) : ℚ :=
  ∑ d ∈ N.divisors, ((d.gcd (N / d)).totient : ℚ)

/-- The closed form of the genus of `X₀(N)`, `1 + d / 12 - ε₂ / 4 - ε₃ / 3 - ε∞ / 2` with
`d = N ∏_{p ∣ N} (1 + 1/p)` the index of `Γ₀(N)` (`CongruenceSubgroup.gamma0Genus_eq_genus`). -/
def gamma0Genus (N : ℕ) : ℚ :=
  1 + N * (∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹)) / 12 - gamma0EllipticTwo N / 4 -
    gamma0EllipticThree N / 3 - gamma0Cusps N / 2

/-- The closed form of `dim S_k(Γ₀(N))` (`CongruenceSubgroup.finrank_cuspForm_eq_gamma0CuspDim`):
the genus `g` of `X₀(N)` in weight `2`, `(k - 1)(g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2 - 1) ε∞`
in even weight `k ≥ 4`, and `0` in every other weight. -/
def gamma0CuspDim (k : ℤ) (N : ℕ) : ℚ :=
  if k = 2 then gamma0Genus N
  else if 4 ≤ k ∧ Even k then
    (k - 1) * (gamma0Genus N - 1) + (k / 4 : ℤ) * gamma0EllipticTwo N +
      (k / 3 : ℤ) * gamma0EllipticThree N + (k / 2 - 1 : ℤ) * gamma0Cusps N
  else 0

@[simp]
theorem gamma0CuspDim_two (N : ℕ) : gamma0CuspDim 2 N = gamma0Genus N := by
  simp [gamma0CuspDim]

variable (N : ℕ)

theorem gamma0EllipticTwo_eq_card :
    gamma0EllipticTwo N = Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} := by
  rw [← Int.cast_natCast (R := ℚ), card_orderTwoElliptic_Gamma0_eq_prod, gamma0EllipticTwo]
  split_ifs <;> push_cast <;> rfl

theorem gamma0EllipticThree_eq_card :
    gamma0EllipticThree N = Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} := by
  rw [← Int.cast_natCast (R := ℚ), card_orderThreeElliptic_Gamma0_eq_prod, gamma0EllipticThree]
  split_ifs <;> push_cast <;> rfl

variable [NeZero N]

theorem gamma0Cusps_eq_card : gamma0Cusps N = Nat.card ((Gamma0 N).map sl2zToPSL2R).CuspOrbit := by
  simp [gamma0Cusps, card_cuspOrbit_Gamma0]

/-- **The genus of `X₀(N)` in closed form**: `g = 1 + d / 12 - ε₂ / 4 - ε₃ / 3 - ε∞ / 2` with
`d = N ∏_{p ∣ N} (1 + 1/p)`, `ε₂ = ∏_{p ∣ N} (1 + χ₄(p))` (or `0` if `4 ∣ N`),
`ε₃ = ∏_{p ∣ N} (1 + (p | 3))` (or `0` if `9 ∣ N`) and `ε∞ = ∑_{d ∣ N} φ(gcd(d, N / d))`. -/
theorem gamma0Genus_eq_genus :
    gamma0Genus N = genus ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient := by
  rw [(Gamma0 N).genus_compactifiedQuotient_map_sl2zToPSL2R_eq, Gamma0_withCenter,
    Gamma0_index_eq_mul_prod_one_add_inv, gamma0Genus, gamma0EllipticTwo_eq_card,
    gamma0EllipticThree_eq_card, gamma0Cusps_eq_card]

/-- **The dimension of `S_k(Γ₀(N))` in closed form**, in every integral weight `k`: the genus of
`X₀(N)` in weight `2`, `(k - 1)(g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2 - 1) ε∞` in even weight
`k ≥ 4`, and `0` otherwise. -/
theorem finrank_cuspForm_eq_gamma0CuspDim (k : ℤ) :
    (Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) : ℚ) = gamma0CuspDim k N := by
  by_cases h2 : k = 2
  · subst h2
    rw [gamma0CuspDim_two, gamma0Genus_eq_genus]
    exact_mod_cast (Gamma0 N).finrank_cuspForm_map_mapGL_two
  by_cases hk : 4 ≤ k ∧ Even k
  · have h := congrArg (Int.cast : ℤ → ℚ) ((Gamma0 N).finrank_cuspForm_map_mapGL hk.2 hk.1)
    rw [gamma0CuspDim, ite_eq_right h2, ite_eq_left hk, gamma0Genus_eq_genus,
      gamma0EllipticTwo_eq_card, gamma0EllipticThree_eq_card, gamma0Cusps_eq_card]
    push_cast at h ⊢
    linear_combination h
  rw [gamma0CuspDim, ite_eq_right h2, ite_eq_right hk, Nat.cast_eq_zero]
  rcases Int.even_or_odd k with he | ho
  · have h4 : ¬4 ≤ k := fun h ↦ hk ⟨h, he⟩
    obtain ⟨j, rfl⟩ := he
    exact CuspForm.finrank_eq_zero_of_weight_nonpos (by omega)
  · exact CuspForm.finrank_eq_zero_of_neg_one_mem
      (Subgroup.mem_map.mpr ⟨-1, neg_one_mem_Gamma0, mapGL_neg_one⟩) ho

end CongruenceSubgroup

namespace TauCeti

open ArithmeticFunction CongruenceSubgroup
open scoped ArithmeticFunction.Moebius

variable {N : ℕ} [NeZero N]

/-- **The dimension of the trivial-nebentypus newspace in closed form**, in every integral weight
`k`: `dim S_k(N, 1)ⁿᵉʷ = ∑_{M ∣ N} (μ * μ)(N / M) · gamma0CuspDim k M`. -/
theorem natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_gamma0CuspDim (k : ℤ) :
    (Module.finrank ℂ ↥(cuspFormsNew N k ⊓ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) : ℚ) =
      ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0CuspDim k M := by
  have h := congrArg (Int.cast : ℤ → ℚ)
    (natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_divisors (N := N) k)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have : NeZero M := ⟨(Nat.pos_of_mem_divisors hM).ne'⟩
  rw [finrank_cuspForm_eq_gamma0CuspDim]

variable (N) in
/-- **The weight-two newspace dimension in closed form**:
`g⁺(N) = ∑_{M ∣ N} (μ * μ)(N / M) · gamma0Genus M`, a sum of genera of the curves `X₀(M)`. -/
theorem newDimension_eq_sum_gamma0Genus :
    (newDimension N : ℚ) = ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma0Genus M := by
  simp [newDimension_def,
    natCast_finrank_cuspFormsNew_inf_cuspFormCharSpace_one_eq_sum_gamma0CuspDim]

end TauCeti
