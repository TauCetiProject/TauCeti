/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.AutomorphyDivisor
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Existence
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero

/-!
# Checks for the even-weight automorphy divisor at level one

The level-one modular curve `X(1)` has genus `0`, one elliptic point of each order `2` and `3`, and
one cusp. The weight-`k` divisor of the automorphy sheaf of `SL(2, ℤ)` therefore has degree
`k (0 - 1) + ⌊k / 4⌋ + ⌊k / 3⌋ + k / 2` for even `k`
(`Subgroup.degree_automorphyDivisor_map_sl2zToPSL2R`).

* `automorphySections_two_eq_bot`: in weight `2` the degree is `-2 + 0 + 0 + 1 = -1`, so there are
  no modular forms of weight `2` and level one, although meromorphic forms of weight `2` exist,
  such as the coefficient `f` of `π^* ω = f dτ`. Without the floors the degree would be
  `-2 + 1 / 2 + 2 / 3 + 1 = 1 / 6`.
* `automorphySections_three_eq_bot`: in weight `3` the element `-I ∈ SL(2, ℤ)` acts by the
  scalar `(-1) ^ 3 = -1`, so every section vanishes.
* `finrank_automorphySections_four`: in weight `4`, where `-I` acts by `+1`, the degree is
  `-4 + 1 + 1 + 2 = 0` and Riemann–Roch on the genus-`0` curve gives a line of forms (classically
  the line spanned by the Eisenstein series `E₄`, which is not shown here).

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §3.5.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup TauCeti TauCeti.RiemannSurface
  Subgroup.CompactifiedQuotient
open TauCeti.AlgebraicGeometry (WeilDivisor)
open scoped MatrixGroups

namespace TauCeti.Examples.AutomorphyDivisor

/-- `Γ₀(1)` is all of `SL(2, ℤ)`. -/
theorem gamma0_one_eq_top : Gamma0 1 = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ Gamma0_mem.mpr (Subsingleton.elim _ _)

/-- `X(1)` has one elliptic point of order `2`, the orbit of `i`. -/
theorem card_cardStabilizerOnOrbit_eq_two :
    Nat.card {q : orbitRel.Quotient ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = 1 := by
  have h := card_orderTwoElliptic_Gamma0 1
  rw [gamma0_one_eq_top, Nat.card_eq_fintype_card (α := {x : ZMod 1 // x ^ 2 + 1 = 0})] at h
  exact h.trans (by decide)

/-- `X(1)` has one elliptic point of order `3`, the orbit of `ρ`. -/
theorem card_cardStabilizerOnOrbit_eq_three :
    Nat.card {q : orbitRel.Quotient ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = 1 := by
  have h := card_orderThreeElliptic_Gamma0 1
  rw [gamma0_one_eq_top, Nat.card_eq_fintype_card (α := {x : ZMod 1 // x ^ 2 - x + 1 = 0})] at h
  exact h.trans (by decide)

/-- `X(1)` has one cusp. -/
theorem card_cuspOrbit : Nat.card ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CuspOrbit = 1 := by
  have h := card_cuspOrbit_Gamma0 1
  rw [gamma0_one_eq_top] at h
  exact h.trans (by decide)

/-- `X(1)` has genus `0`: `12 g + 3 + 4 + 6 = 12 + 1`. -/
theorem genus_compactifiedQuotient :
    genus ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CompactifiedQuotient = 0 := by
  have h := (⊤ : Subgroup SL(2, ℤ)).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [card_cardStabilizerOnOrbit_eq_two, card_cardStabilizerOnOrbit_eq_three, card_cuspOrbit,
    Subgroup.withCenter_def, top_sup_eq, Subgroup.index_top] at h
  omega

/-- The degree of the weight-`2 n` divisor of `X(1)`: `-2 n + ⌊n / 2⌋ + ⌊2 n / 3⌋ + n`. -/
theorem degree_automorphyDivisor
    {ω : OneForm ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CompactifiedQuotient}
    (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤) (n : ℕ) :
    WeilDivisor.degree (automorphyDivisor ω n) =
      -2 * n + (2 * n / 4 : ℕ) + (2 * n / 3 : ℕ) + n := by
  rw [Subgroup.degree_automorphyDivisor_map_sl2zToPSL2R ⊤ hω hω₀, genus_compactifiedQuotient,
    card_cardStabilizerOnOrbit_eq_two, card_cardStabilizerOnOrbit_eq_three, card_cuspOrbit]
  push_cast
  ring

/-- The lift of `SL(2, ℤ)` to `SL(2, ℝ)` has image the level-one group in `PSL(2, ℝ)`. -/
theorem map_mk'_map_top :
    ((⊤ : Subgroup SL(2, ℤ)).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))).map
        (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) =
      (⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R :=
  (⊤ : Subgroup SL(2, ℤ)).map_mk'_map_specialLinearGroupMap

/-- **There are no modular forms of weight `2` and level one**: the weight-`2` divisor of `X(1)`
has degree `-1`. -/
theorem automorphySections_two_eq_bot :
    automorphySections
        ((⊤ : Subgroup SL(2, ℤ)).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) 2
        (Set.univ : Set ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CompactifiedQuotient) = ⊥ := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor
    (X := ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CompactifiedQuotient)
  obtain ⟨ω, hω, hω₀, -⟩ := hK.exists_divisor_eq
  have hdeg : WeilDivisor.degree (automorphyDivisor ω 1) < 0 := by
    rw [degree_automorphyDivisor hω hω₀]
    norm_num
  have : Subsingleton (divisorSections (automorphyDivisor ω 1) ⊤) :=
    ⟨fun f g ↦ (divisorSections.eq_zero_of_degree_neg hdeg f).trans
      (divisorSections.eq_zero_of_degree_neg hdeg g).symm⟩
  have :=
    (automorphySectionsEquivDivisorSections ω map_mk'_map_top hω hω₀ (n := 1)).toEquiv.subsingleton
  rw [show (2 : ℤ) = 2 * ((1 : ℕ) : ℤ) by norm_num]
  exact Submodule.eq_bot_of_subsingleton

/-- **In weight `3` the element `-I` forces every section to vanish.** -/
theorem automorphySections_three_eq_bot :
    automorphySections
        ((⊤ : Subgroup SL(2, ℤ)).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) 3
        (Set.univ : Set ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CompactifiedQuotient) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hF ↦ (mem_automorphySections_iff.mp hF).eq_zero_of_neg_one_mem
    (Subgroup.mem_map.mpr ⟨-1, Subgroup.mem_top _, by ext i j; simp⟩) (by decide)

/-- **In weight `4` the forms of level one form a line**: the weight-`4` divisor of `X(1)` has
degree `0`, and Riemann–Roch on the genus-`0` curve gives `0 + 1 - 0 = 1`. -/
theorem finrank_automorphySections_four :
    Module.finrank ℂ (automorphySections
        ((⊤ : Subgroup SL(2, ℤ)).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) 4
        (Set.univ : Set ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CompactifiedQuotient)) = 1 := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor
    (X := ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CompactifiedQuotient)
  obtain ⟨ω, hω, hω₀, -⟩ := hK.exists_divisor_eq
  have hdeg : WeilDivisor.degree (automorphyDivisor ω 2) = 0 := by
    rw [degree_automorphyDivisor hω hω₀]
    norm_num
  have hg : analyticGenus ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CompactifiedQuotient = 0 := by
    rw [analyticGenus_eq_genus, genus_compactifiedQuotient]
  have hRR := finrank_divisorSheaf_of_degree_gt (D := automorphyDivisor ω 2)
    (by rw [hdeg, hg]; norm_num)
  rw [hdeg, hg, (divisorSheafSectionsEquiv _ ⊤).finrank_eq] at hRR
  rw [show (4 : ℤ) = 2 * ((2 : ℕ) : ℤ) by norm_num,
    (automorphySectionsEquivDivisorSections ω map_mk'_map_top hω hω₀).finrank_eq]
  omega

end TauCeti.Examples.AutomorphyDivisor
