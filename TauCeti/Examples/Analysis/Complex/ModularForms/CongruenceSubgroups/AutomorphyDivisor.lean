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
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Checks for the even-weight automorphy divisor at level one

The level-one modular curve `X(1)` has genus `0`, one elliptic point of each order `2` and `3`, and
one cusp. The weight-`k` divisor of the automorphy sheaf of `SL(2, ℤ)` therefore has degree
`k (0 - 1) + ⌊k / 4⌋ + ⌊k / 3⌋ + k / 2` for even `k`
(`Subgroup.degree_automorphyDivisor_map_sl2zToPSL2R`).

* `automorphySections_two_eq_bot`: in weight `2` the degree is `-2 + 0 + 0 + 1 = -1`, so there are
  no modular forms of weight `2` and level one. Without the floors the degree would be
  `-2 + 1 / 2 + 2 / 3 + 1 = 1 / 6`.
* `exists_meromorphic_weight_two`: weight-`2` automorphic functions of level one that are
  meromorphic on `ℍ` and not identically zero do exist, such as the coefficient `f` of
  `π^* ω = f dτ` for a meromorphic `1`-form `ω` on `X(1)`. No condition at the cusp is asserted;
  the vanishing above concerns forms holomorphic on `ℍ` and at the cusp.
* `automorphySections_three_eq_bot`: in weight `3` the element `-I ∈ SL(2, ℤ)` acts by the
  scalar `(-1) ^ 3 = -1`, so every section vanishes.
* `finrank_automorphySections_four`: in weight `4`, where `-I` acts by `+1`, the degree is
  `-4 + 1 + 1 + 2 = 0` and Riemann–Roch on the genus-`0` curve gives a line of forms.
* Mathlib's modular forms of weight `4` and level one, also a line
  (`ModularForm.levelOne_weight_four_rank_one`), are spanned by the Eisenstein series `E₄`
  (`ModularForm.span_singleton_E₄_eq_top`). Identifying them with the sections above is not
  shown here.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §3.5.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup TauCeti TauCeti.RiemannSurface
  Subgroup.CompactifiedQuotient
open TauCeti.AlgebraicGeometry (WeilDivisor)
open scoped MatrixGroups

namespace TauCeti.Examples.AutomorphyDivisor

/-- `X(1)` has one elliptic point of order `2`, the orbit of `i`. -/
theorem card_cardStabilizerOnOrbit_eq_two :
    Nat.card {q : orbitRel.Quotient ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = 1 := by
  have h := card_orderTwoElliptic_Gamma0 1
  rw [Gamma0_one_top, Nat.card_eq_fintype_card (α := {x : ZMod 1 // x ^ 2 + 1 = 0})] at h
  exact h.trans (by decide)

/-- `X(1)` has one elliptic point of order `3`, the orbit of `ρ`. -/
theorem card_cardStabilizerOnOrbit_eq_three :
    Nat.card {q : orbitRel.Quotient ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = 1 := by
  have h := card_orderThreeElliptic_Gamma0 1
  rw [Gamma0_one_top, Nat.card_eq_fintype_card (α := {x : ZMod 1 // x ^ 2 - x + 1 = 0})] at h
  exact h.trans (by decide)

/-- `X(1)` has one cusp. -/
theorem card_cuspOrbit : Nat.card ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CuspOrbit = 1 := by
  have h := card_cuspOrbit_Gamma0 1
  rw [Gamma0_one_top] at h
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
  norm_num only at this
  exact Submodule.eq_bot_of_subsingleton

/-- **Weight-`2` automorphic functions of level one that are meromorphic on `ℍ` exist**: for a
meromorphic `1`-form `ω` on `X(1)` that is not identically zero, the coefficient `f` of the
pullback `π^* ω = f dτ` satisfies the weight-`2` transformation law of the automorphy sections, is
meromorphic on `ℍ`, and is not identically zero near any point of `ℍ`. No condition at the cusp
is asserted. The forms of weight `2` that are holomorphic on `ℍ` and at the cusp vanish
(`automorphySections_two_eq_bot`). -/
theorem exists_meromorphic_weight_two :
    ∃ f : ℍ → ℂ,
      (∀ g ∈ (⊤ : Subgroup SL(2, ℤ)).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)),
        ∀ τ : ℍ, f (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ 2 * f τ) ∧
      ∀ τ : ℍ, RiemannSurface.MeromorphicAt f τ ∧ RiemannSurface.meromorphicOrderAt f τ ≠ ⊤ := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor
    (X := ((⊤ : Subgroup SL(2, ℤ)).map sl2zToPSL2R).CompactifiedQuotient)
  obtain ⟨ω, hω, hω₀, -⟩ := hK.exists_divisor_eq
  refine ⟨pullbackCoeff ω, fun g hg τ ↦ pullbackCoeff_smul ω ?_ τ, fun τ ↦
    ⟨meromorphicAt_pullbackCoeff ω (hω _), meromorphicOrderAt_pullbackCoeff_ne_top ω hω hω₀ τ⟩⟩
  rw [← map_mk'_map_top]
  exact Subgroup.mem_map_of_mem _ hg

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
  -- at `n = 2` the weight `2 * 2` of the equivalence is `4` by computation; `norm_num` cannot
  -- rewrite it inside `finrank`, whose module structure depends on the weight
  refine LinearEquiv.finrank_eq
    (automorphySectionsEquivDivisorSections ω map_mk'_map_top hω hω₀ (n := 2)) |>.trans ?_
  omega

-- In weight `4`, Mathlib's modular forms of level one are the line spanned by `E₄`.
example : ℂ ∙ ModularForm.E₄ = ⊤ :=
  ModularForm.span_singleton_E₄_eq_top

end TauCeti.Examples.AutomorphyDivisor
