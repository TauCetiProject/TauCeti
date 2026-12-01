/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.HeckeSum
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Normal

/-!
# The Hecke-sum direction for an unramified character of `F^×`

Let `G = ℚ_p^×`, `U = ℤ_p^×` (the units `U(ℚ_p, 0)` of valuation one) and `χ : G → ℚ^×` the
unramified character `μ_2 : x ↦ 2^{v(x)}`, with `χ(p) = 2`, acting on the line `V = ℚ`. Every
vector is `U`-invariant. Since `G` is commutative, `U` is normal and the double coset `U p U` is
the single coset `p U`, and:

* the right operator of `[U p U]` on the invariant line is multiplication by `χ(p)⁻¹ = 1/2`
  (`coe_rightAction_unramifiedCharacter`);
* the Hecke sum of `q_v : δ_x ↦ χ(x)⁻¹ v` over the double coset of `p`, evaluated at `δ_1`, is
  `v / 2` (`heckeSum_heckeTestMap_unramifiedCharacter`);
* the Hecke sum over the same double coset applied to the line of `χ` itself, with `q = id`, is
  multiplication by `χ(p) = 2` (`heckeSum_id_unramifiedCharacter`), the opposite convention.

The first two are instances of the normal-level results `coe_rightAction_indicator_orbit` and
`heckeSum_mk_heckeTestMap_single_one_of_normal`, and the third of the single-right-coset
evaluation `HeckeCoset.heckeSum_mk_eq_comp_of_mem_normalizer`. On the valuation quotient `ℤ`, with
trivial level and the character `n ↦ 2^n`, `q_v(δ_ϖ) = v / 2` at the generator `ϖ`
(`heckeTestMap_zpowersHom_single_ofAdd_one`).
-/

public section

noncomputable section

open MulAction Representation

namespace TauCeti.HeckeAlgebraLevel.UnramifiedCheck

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- The unramified character `μ_2` sends the uniformizer `p` to `2`. -/
theorem coe_unramifiedCharacter_padicPrimeUnit :
    (unramifiedCharacter ℚ_[p] (Units.mk0 (2 : ℚ) two_ne_zero) (padicPrimeUnit p) : ℚ) = 2 := by
  rw [unramifiedCharacter_apply_of_isUniformizer _ (isUniformizer_padicPrimeUnit p), Units.val_mk0]

/-- **The right operator of `[U p U]` is `1/2`** on the invariant line of the unramified
character with `χ(p) = 2`. -/
theorem coe_rightAction_unramifiedCharacter (v : ℚ) :
    (rightAction (ofLinearCharacter
      (unramifiedCharacter ℚ_[p] (Units.mk0 (2 : ℚ) two_ne_zero) : ℚ_[p]ˣ →* ℚˣ))
      (MulOpposite.op ⟨_, PermutationHecke.indicator_orbit_mem
        (((1 : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ unitFiltration ℚ_[p] 0),
          ((padicPrimeUnit p : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ unitFiltration ℚ_[p] 0))⟩)
      ⟨v, mem_invariants_ofLinearCharacter _
        (unitFiltration_zero_le_ker_unramifiedCharacter ℚ_[p] _) v⟩ : ℚ) = v / 2 := by
  rw [coe_rightAction_indicator_orbit, ofLinearCharacter_apply]
  simp [inv_mul_eq_div]

/-- **The Hecke sum of `q_v` over `U p U` at `δ_1` is `v / 2`.** -/
theorem heckeSum_heckeTestMap_unramifiedCharacter (v : ℚ) :
    HeckeCoset.heckeSum (HeckeCoset.mk (unitFiltration ℚ_[p] 0) (unitFiltration ℚ_[p] 0)
        (⟨padicPrimeUnit p, Submonoid.mem_top _⟩ : (⊤ : Submonoid ℚ_[p]ˣ)))
        ((leftRegular ℚ ℚ_[p]ˣ).comp (⊤ : Submonoid ℚ_[p]ˣ).subtype) (Submonoid.mem_top _) le_top
        (heckeTestMap (ofLinearCharacter
          (unramifiedCharacter ℚ_[p] (Units.mk0 (2 : ℚ) two_ne_zero) : ℚ_[p]ˣ →* ℚˣ)) v)
        (MonoidAlgebra.single 1 1) = v / 2 :=
  (heckeSum_mk_heckeTestMap_single_one_of_normal _ _ ⟨v, mem_invariants_ofLinearCharacter _
    (unitFiltration_zero_le_ker_unramifiedCharacter ℚ_[p] _) v⟩).trans <| by
      rw [ofLinearCharacter_apply]
      simp [inv_mul_eq_div]

/-- **The Hecke sum of the identity on the line of `χ` is multiplication by `χ(p) = 2`.**
The Hecke sum of the identity over the double coset `U p U = pU`, on the line of the unramified
character with `χ(p) = 2`, is multiplication by `χ(p) = 2`, not by `χ(p)⁻¹`. -/
theorem heckeSum_id_unramifiedCharacter (v : ℚ) :
    HeckeCoset.heckeSum (HeckeCoset.mk (unitFiltration ℚ_[p] 0) (unitFiltration ℚ_[p] 0)
        (⟨padicPrimeUnit p, Submonoid.mem_top _⟩ : (⊤ : Submonoid ℚ_[p]ˣ)))
        ((ofLinearCharacter
          (unramifiedCharacter ℚ_[p] (Units.mk0 (2 : ℚ) two_ne_zero) : ℚ_[p]ˣ →* ℚˣ)).comp
          (⊤ : Submonoid ℚ_[p]ˣ).subtype) (Submonoid.mem_top _) le_top LinearMap.id v =
      2 * v := by
  rw [HeckeCoset.heckeSum_mk_eq_comp_of_mem_normalizer _ _ _ (Submonoid.mem_top _)
    (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) _ fun γ hγ ↦ ?_]
  · simp
  · rw [LinearMap.id_comp]
    exact (ofLinearCharacter_apply_eq_one_iff _).2
      (unitFiltration_zero_le_ker_unramifiedCharacter ℚ_[p] _ hγ)

end Padic

section ValuationQuotient

/-- **`q_v(δ_ϖ) = v / 2` on the valuation quotient.** For the character `n ↦ 2^n` of `ℤ`, with
trivial level, `q_v` sends the point mass at the generator `ϖ = 1` to `v / 2`. -/
theorem heckeTestMap_zpowersHom_single_ofAdd_one (v : ℚ) :
    heckeTestMap (ofLinearCharacter (zpowersHom ℚˣ (Units.mk0 (2 : ℚ) two_ne_zero))) v
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1) = v / 2 := by
  rw [heckeTestMap_single, one_smul, ofLinearCharacter_apply]
  simp [inv_mul_eq_div]

end ValuationQuotient

end TauCeti.HeckeAlgebraLevel.UnramifiedCheck
