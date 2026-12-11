/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.Examples.Analysis.Complex.ModularForms.CongruenceSubgroups.AutomorphyDivisor
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

/-!
# Checks for the dimension formulas

The formulas `dim M_k = (k - 1) (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2) ε∞` for even
`k ≥ 2`, `dim S_k = (k - 1) (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2 - 1) ε∞` for even `k ≥ 4`
and `dim S_2 = g` (`Subgroup.finrank_modularForm_map_mapGL`, `Subgroup.finrank_cuspForm_map_mapGL`
and `Subgroup.finrank_cuspForm_map_mapGL_two`), evaluated on the invariants of particular modular
curves.

* `finrank_modularForm_Gamma0_eleven_two`, `finrank_cuspForm_Gamma0_eleven_two`: `X₀(11)` has
  genus `1`, no elliptic points and two cusps, so `dim M₂(Γ₀(11)) = 0 + 2 = 2` and
  `dim S₂(Γ₀(11)) = 1`.
* `finrank_cuspForm_Gamma0_twentyThree_two`: `X₀(23)` has genus `2`, so `dim S₂(Γ₀(23)) = 2`.
* `finrank_cuspForm_Gamma0_twentyTwo_two`: `X₀(22)` has genus `2`, so `dim S₂(Γ₀(22)) = 2`.
* `finrank_cuspForm_Gamma0_two_two`: `X₀(2)` has genus `0`, so `dim S₂(Γ₀(2)) = 0`.
* `finrank_cuspForm_Gamma1_thirteen_two`, `finrank_cuspForm_Gamma0_thirteen_two`: `X₁(13)` has
  genus `2` but `X₀(13)` has genus `0`, so `dim S₂(Γ₁(13)) = 2` while `dim S₂(Γ₀(13)) = 0`.
* `finrank_cuspForm_Gamma1_eleven_two`, `finrank_cuspForm_Gamma1_twentyTwo_two`: `X₁(11)` has
  genus `1` and `X₁(22)` has genus `6`, so `dim S₂(Γ₁(11)) = 1` and `dim S₂(Γ₁(22)) = 6`, while
  `dim S₂(Γ₀(22)) = 2`.
* `finrank_modularForm_levelOne_twelve`, `finrank_cuspForm_levelOne_twelve`: at level one,
  `dim M₁₂ = -11 + 3 + 4 + 6 = 2` and `dim S₁₂ = -11 + 3 + 4 + 5 = 1`. Mathlib obtains these
  values from the discriminant (`ModularForm.dimension_level_one`,
  `CuspForm.rank_eq_one_of_weight_eq_twelve`); here they come from the general formula.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorem 3.5.1 and §3.9.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup TauCeti TauCeti.RiemannSurface
open scoped MatrixGroups

namespace TauCeti.Examples.Dimension

/-! ### Weight `2` on `Γ₀(N)` and `Γ₁(N)` -/

/-- **`dim M₂(Γ₀(11)) = 2`**: `X₀(11)` has genus `1`, no elliptic points and two cusps. -/
theorem finrank_modularForm_Gamma0_eleven_two :
    Module.finrank ℂ (ModularForm (Gamma0 11) 2) = 2 := by
  have h2 : Fintype.card {x : ZMod 11 // x ^ 2 + 1 = 0} = 0 := by decide
  have h3 : Fintype.card {x : ZMod 11 // x ^ 2 - x + 1 = 0} = 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := (Gamma0 11).finrank_modularForm_map_mapGL even_two le_rfl
  rw [genus_compactifiedQuotient_Gamma0_eleven, card_orderTwoElliptic_Gamma0,
    card_orderThreeElliptic_Gamma0, card_cuspOrbit_Gamma0_of_prime, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, h2, h3] at h
  omega

/-- **`dim S₂(Γ₀(11)) = 1`**, the genus of `X₀(11)`. -/
theorem finrank_cuspForm_Gamma0_eleven_two :
    Module.finrank ℂ (CuspForm (Gamma0 11) 2) = 1 := by
  rw [Subgroup.finrank_cuspForm_map_mapGL_two, genus_compactifiedQuotient_Gamma0_eleven]

/-- `X₀(23)` has genus `2`: `d = 24`, `ε₂ = ε₃ = 0` and `ε∞ = 2`, so `g = 1 + 2 - 1`. -/
theorem genus_compactifiedQuotient_Gamma0_twentyThree :
    genus ((Gamma0 23).map sl2zToPSL2R).CompactifiedQuotient = 2 := by
  have h2 : Fintype.card {x : ZMod 23 // x ^ 2 + 1 = 0} = 0 := by decide
  have h3 : Fintype.card {x : ZMod 23 // x ^ 2 - x + 1 = 0} = 0 := by decide
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add 23
  rw [← card_cuspOrbit_Gamma0, card_cuspOrbit_Gamma0_of_prime, Gamma0_prime_index 23 Fact.out,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h2, h3] at h
  omega

/-- **`dim S₂(Γ₀(23)) = 2`**, the genus of `X₀(23)`. -/
theorem finrank_cuspForm_Gamma0_twentyThree_two :
    Module.finrank ℂ (CuspForm (Gamma0 23) 2) = 2 := by
  rw [Subgroup.finrank_cuspForm_map_mapGL_two, genus_compactifiedQuotient_Gamma0_twentyThree]

/-- `X₀(22)` has genus `2`: `d = 3 · 12 = 36`, `ε₂ = ε₃ = 0` and `ε∞ = 4`, so `g = 1 + 3 - 2`. -/
theorem genus_compactifiedQuotient_Gamma0_twentyTwo :
    genus ((Gamma0 22).map sl2zToPSL2R).CompactifiedQuotient = 2 := by
  have h2 : Fintype.card {x : ZMod 22 // x ^ 2 + 1 = 0} = 0 := by decide
  have h3 : Fintype.card {x : ZMod 22 // x ^ 2 - x + 1 = 0} = 0 := by decide
  have hc : ∑ g ∈ Nat.divisors 22, Nat.totient (Nat.gcd g (22 / g)) = 4 := by decide
  have h22 : (22 : ℕ) = 2 * 11 := by norm_num
  have hd : (Gamma0 22).index = 36 := by
    rw [h22, Gamma0_index_mul_of_coprime (by decide), Gamma0_prime_index 2 Nat.prime_two,
      Gamma0_prime_index 11 (by decide)]
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add 22
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h2, h3, hc, hd] at h
  omega

/-- **`dim S₂(Γ₀(22)) = 2`**, the genus of `X₀(22)`. -/
theorem finrank_cuspForm_Gamma0_twentyTwo_two :
    Module.finrank ℂ (CuspForm (Gamma0 22) 2) = 2 := by
  rw [Subgroup.finrank_cuspForm_map_mapGL_two, genus_compactifiedQuotient_Gamma0_twentyTwo]

/-- `X₀(2)` has genus `0`: `d = 3`, `ε₂ = 1`, `ε₃ = 0` and `ε∞ = 2`, so
`g = 1 + 1 / 4 - 1 / 4 - 1`. -/
theorem genus_compactifiedQuotient_Gamma0_two :
    genus ((Gamma0 2).map sl2zToPSL2R).CompactifiedQuotient = 0 := by
  have h2 : Fintype.card {x : ZMod 2 // x ^ 2 + 1 = 0} = 1 := by decide
  have h3 : Fintype.card {x : ZMod 2 // x ^ 2 - x + 1 = 0} = 0 := by decide
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add 2
  rw [← card_cuspOrbit_Gamma0, card_cuspOrbit_Gamma0_of_prime, Gamma0_prime_index 2 Fact.out,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h2, h3] at h
  omega

/-- **`dim S₂(Γ₀(2)) = 0`**, the genus of `X₀(2)`. -/
theorem finrank_cuspForm_Gamma0_two_two : Module.finrank ℂ (CuspForm (Gamma0 2) 2) = 0 := by
  rw [Subgroup.finrank_cuspForm_map_mapGL_two, genus_compactifiedQuotient_Gamma0_two]

/-- `X₀(13)` has genus `0`: `d = 14`, `ε₂ = ε₃ = 2` and `ε∞ = 2`, so
`g = 1 + 7 / 6 - 1 / 2 - 2 / 3 - 1`. -/
theorem genus_compactifiedQuotient_Gamma0_thirteen :
    genus ((Gamma0 13).map sl2zToPSL2R).CompactifiedQuotient = 0 := by
  have h2 : Fintype.card {x : ZMod 13 // x ^ 2 + 1 = 0} = 2 := by decide
  have h3 : Fintype.card {x : ZMod 13 // x ^ 2 - x + 1 = 0} = 2 := by decide
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := twelve_mul_genus_compactifiedQuotient_Gamma0_add 13
  rw [← card_cuspOrbit_Gamma0, card_cuspOrbit_Gamma0_of_prime, Gamma0_prime_index 13 Fact.out,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h2, h3] at h
  omega

/-- **`dim S₂(Γ₀(13)) = 0`**, the genus of `X₀(13)`, unlike `dim S₂(Γ₁(13)) = 2`. -/
theorem finrank_cuspForm_Gamma0_thirteen_two : Module.finrank ℂ (CuspForm (Gamma0 13) 2) = 0 := by
  rw [Subgroup.finrank_cuspForm_map_mapGL_two, genus_compactifiedQuotient_Gamma0_thirteen]

/-- **`dim S₂(Γ₁(13)) = 2`**, the genus of `X₁(13)`. -/
theorem finrank_cuspForm_Gamma1_thirteen_two : Module.finrank ℂ (CuspForm (Gamma1 13) 2) = 2 := by
  rw [Subgroup.finrank_cuspForm_map_mapGL_two, genus_compactifiedQuotient_Gamma1_thirteen]

/-- `X₁(11)` has genus `1`: `[SL(2, ℤ) : Γ₁(11)] = 10 · 12 = 120`, there are `10` cusps and no
elliptic points, so `g = 1 + 5 - 5`. -/
theorem genus_compactifiedQuotient_Gamma1_eleven :
    genus ((Gamma1 11).map sl2zToPSL2R).CompactifiedQuotient = 1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := twenty_four_mul_genus_compactifiedQuotient_Gamma1_add 11 (by norm_num)
  rw [card_cuspOrbit_Gamma1_of_prime (by norm_num), Gamma1_index, Nat.card_eq_fintype_card,
    ZMod.card_units, Gamma0_prime_index 11 Fact.out] at h
  omega

/-- **`dim S₂(Γ₁(11)) = 1`**, the genus of `X₁(11)`, the same as `dim S₂(Γ₀(11))`. -/
theorem finrank_cuspForm_Gamma1_eleven_two : Module.finrank ℂ (CuspForm (Gamma1 11) 2) = 1 := by
  rw [Subgroup.finrank_cuspForm_map_mapGL_two, genus_compactifiedQuotient_Gamma1_eleven]

/-- `X₁(22)` has genus `6`: `[SL(2, ℤ) : Γ₁(22)] = φ(22) · 36 = 360`, there are no elliptic points,
and `2 ε∞ = ∑_{g ∣ 22} φ(g) φ(22 / g) = 40`, so `g = 1 + 15 - 10`. -/
theorem genus_compactifiedQuotient_Gamma1_twentyTwo :
    genus ((Gamma1 22).map sl2zToPSL2R).CompactifiedQuotient = 6 := by
  have hc : 2 * Nat.card ((Gamma1 22).map sl2zToPSL2R).CuspOrbit = 40 :=
    (card_cuspOrbit_Gamma1 22 (by norm_num) (by norm_num)).trans (by decide)
  have hu : Nat.card (ZMod 22)ˣ = 10 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  have hd : (Gamma0 22).index = 36 := by
    rw [show (22 : ℕ) = 2 * 11 by norm_num, Gamma0_index_mul_of_coprime (by decide),
      Gamma0_prime_index 2 Nat.prime_two, Gamma0_prime_index 11 (by decide)]
  have h := twenty_four_mul_genus_compactifiedQuotient_Gamma1_add 22 (by norm_num)
  rw [Gamma1_index, hu, hd] at h
  omega

/-- **`dim S₂(Γ₁(22)) = 6`**, the genus of `X₁(22)`, against `dim S₂(Γ₀(22)) = 2`. -/
theorem finrank_cuspForm_Gamma1_twentyTwo_two :
    Module.finrank ℂ (CuspForm (Gamma1 22) 2) = 6 := by
  rw [Subgroup.finrank_cuspForm_map_mapGL_two, genus_compactifiedQuotient_Gamma1_twentyTwo]

/-! ### Weight `12` at level one -/

/-- `𝒮ℒ` is the image in `GL(2, ℝ)` of `⊤ ≤ SL(2, ℤ)`, so its spaces of modular forms and of cusp
forms have the dimensions of those of that image. -/
private theorem finrank_levelOne_eq_map_top (k : ℤ) :
    Module.finrank ℂ (ModularForm 𝒮ℒ k) =
        Module.finrank ℂ (ModularForm (⊤ : Subgroup SL(2, ℤ)) k) ∧
      Module.finrank ℂ (CuspForm 𝒮ℒ k) = Module.finrank ℂ (CuspForm (⊤ : Subgroup SL(2, ℤ)) k) := by
  have key : ∀ (𝒢 : Subgroup (GL (Fin 2) ℝ)) [𝒢.HasDetOne], 𝒢 = (⊤ : Subgroup SL(2, ℤ)) →
      Module.finrank ℂ (ModularForm 𝒢 k) =
          Module.finrank ℂ (ModularForm (⊤ : Subgroup SL(2, ℤ)) k) ∧
        Module.finrank ℂ (CuspForm 𝒢 k) =
          Module.finrank ℂ (CuspForm (⊤ : Subgroup SL(2, ℤ)) k) := by
    rintro 𝒢 _ rfl
    exact ⟨rfl, rfl⟩
  exact key _ (MonoidHom.range_eq_map _)

/-- **`dim M₁₂(SL(2, ℤ)) = 2`**: `-11 + 3 + 4 + 6`, for `X(1)` of genus `0` with one elliptic
point of each order and one cusp. -/
theorem finrank_modularForm_levelOne_twelve : Module.finrank ℂ (ModularForm 𝒮ℒ 12) = 2 := by
  have h := (⊤ : Subgroup SL(2, ℤ)).finrank_modularForm_map_mapGL (k := 12) ⟨6, by norm_num⟩
    (by norm_num)
  rw [AutomorphyDivisor.genus_compactifiedQuotient,
    AutomorphyDivisor.card_cardStabilizerOnOrbit_eq_two,
    AutomorphyDivisor.card_cardStabilizerOnOrbit_eq_three, AutomorphyDivisor.card_cuspOrbit] at h
  norm_num at h
  rw [(finrank_levelOne_eq_map_top 12).1]
  exact_mod_cast h

/-- **`dim S₁₂(SL(2, ℤ)) = 1`**: `-11 + 3 + 4 + 5`. -/
theorem finrank_cuspForm_levelOne_twelve : Module.finrank ℂ (CuspForm 𝒮ℒ 12) = 1 := by
  have h := (⊤ : Subgroup SL(2, ℤ)).finrank_cuspForm_map_mapGL (k := 12) ⟨6, by norm_num⟩
    (by norm_num)
  rw [AutomorphyDivisor.genus_compactifiedQuotient,
    AutomorphyDivisor.card_cardStabilizerOnOrbit_eq_two,
    AutomorphyDivisor.card_cardStabilizerOnOrbit_eq_three, AutomorphyDivisor.card_cuspOrbit] at h
  norm_num at h
  rw [(finrank_levelOne_eq_map_top 12).2]
  exact_mod_cast h

end TauCeti.Examples.Dimension
