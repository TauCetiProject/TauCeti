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
vector is `U`-invariant. Since `G` is commutative, the double coset `U p U` is the single coset
`p U`, and:

* the right operator of `[U p U]` on the invariant line is multiplication by `χ(p)⁻¹ = 1/2`
  (`rightAction_unramifiedCharacter`);
* the Hecke sum of `q_v : δ_x ↦ χ(x)⁻¹ v` over the double coset of `p`, evaluated at `δ_1`, is
  `v / 2` (`heckeSum_heckeTestMap_unramifiedCharacter`).

Both hold for any commutative group, subgroup `U` and character trivial on `U`
(`rightAction_of_le_ker`, `heckeSum_heckeTestMap_of_le_ker`). On the valuation quotient `ℤ`, with
trivial level and the character `n ↦ 2^n`, `q_v(δ_ϖ) = v / 2` at the generator `ϖ`
(`heckeTestMap_zpowersHom_single_ofAdd_one`).
-/

public section

noncomputable section

open MulAction Representation

namespace TauCeti.HeckeAlgebraLevel.UnramifiedCheck

section General

variable {G : Type*} [CommGroup G] {U : Subgroup G} (χ : G →* ℚˣ) (hχ : U ≤ χ.ker)

include hχ in
/-- Every vector of the line is invariant under a subgroup in the kernel of `χ`. -/
theorem mem_invariants_ofLinearCharacter (v : ℚ) :
    v ∈ invariants ((ofLinearCharacter χ).comp U.subtype) := fun u ↦ by
  simp [show χ u = 1 from hχ u.property]

include hχ in
/-- **The right operator of `[UgU]` is `χ(g)⁻¹`** on the line, for `χ` trivial on `U`. -/
theorem rightAction_of_le_ker (g : G) (v : ℚ) :
    (rightAction (ofLinearCharacter χ) (MulOpposite.op ⟨_, PermutationHecke.indicator_orbit_mem
      (((1 : G) : G ⧸ U), (g : G ⧸ U))⟩) ⟨v, mem_invariants_ofLinearCharacter χ hχ v⟩ : ℚ) =
      (χ g : ℚ)⁻¹ * v := by
  rw [coe_rightAction_indicator_orbit, ofLinearCharacter_apply, map_inv, Units.val_inv_eq_inv_val]

/-- For a commutative group the decomposition quotients of `U` are trivial, hence finite. -/
instance instFiniteDecompQuotient (g : G) : Finite (DoubleCoset.DecompQuotient U U g) := by
  unfold DoubleCoset.DecompQuotient
  rw [(inferInstance : U.Normal).conjAct, Subgroup.subgroupOf_self]
  infer_instance

include hχ in
/-- **The Hecke sum of `q_v` is `χ(g)⁻¹ v`.** For the double coset `D = U g U`, the Hecke sum of
`q_v : δ_x ↦ χ(x)⁻¹ v` over the right cosets of `D`, evaluated at `δ_1`, is `χ(g)⁻¹ v`. -/
theorem heckeSum_heckeTestMap_of_le_ker (g : G) (v : ℚ) :
    HeckeCoset.heckeSum (HeckeCoset.mk U U (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid G)))
        ((leftRegular ℚ G).comp (⊤ : Submonoid G).subtype) (Submonoid.mem_top _) le_top
        (heckeTestMap (ofLinearCharacter χ) v) (MonoidAlgebra.single 1 1) =
      (χ g : ℚ)⁻¹ * v := by
  set D := HeckeCoset.mk U U (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid G))
  have h := heckeSum_heckeTestMap_single_one (ofLinearCharacter χ) D
    ⟨v, mem_invariants_ofLinearCharacter χ hχ v⟩
  rw [rightAction_of_le_ker χ hχ] at h
  refine h.trans ?_
  -- The chosen representative of `D` lies in `U g U`, where `χ` is `χ(g)`.
  have hmem : ((Quotient.out D : (⊤ : Submonoid G)) : G) ∈ DoubleCoset.doubleCoset g U U := by
    rw [← HeckeCoset.rep_def]
    simpa [D] using HeckeCoset.rep_mem D
  obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.1 hmem
  rw [hab, map_mul, map_mul, show χ a = 1 from hχ ha, show χ b = 1 from hχ hb, one_mul, mul_one]

end General

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- The unramified character `μ_2 : x ↦ 2^{v(x)}` of `ℚ_p^×` is trivial on `ℤ_p^×`, the units
`U(ℚ_p, 0)` of valuation one. -/
theorem unitFiltration_zero_le_ker :
    unitFiltration ℚ_[p] 0 ≤
      (unramifiedCharacter ℚ_[p] (Units.mk0 (2 : ℚ) two_ne_zero) : ℚ_[p]ˣ →* ℚˣ).ker :=
  fun u hu ↦ unramifiedCharacter_apply_of_valuation_eq_one _ ((mem_unitFiltration_zero u).1 hu)

/-- The unramified character `μ_2` sends the uniformizer `p` to `2`. -/
theorem coe_unramifiedCharacter_padicPrimeUnit :
    (unramifiedCharacter ℚ_[p] (Units.mk0 (2 : ℚ) two_ne_zero) (padicPrimeUnit p) : ℚ) = 2 := by
  rw [unramifiedCharacter_apply_of_isUniformizer _ (isUniformizer_padicPrimeUnit p), Units.val_mk0]

/-- **The right operator of `[U p U]` is `1/2`** on the invariant line of the unramified
character with `χ(p) = 2`. -/
theorem rightAction_unramifiedCharacter (v : ℚ) :
    (rightAction (ofLinearCharacter
      (unramifiedCharacter ℚ_[p] (Units.mk0 (2 : ℚ) two_ne_zero) : ℚ_[p]ˣ →* ℚˣ))
      (MulOpposite.op ⟨_, PermutationHecke.indicator_orbit_mem
        (((1 : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ unitFiltration ℚ_[p] 0),
          ((padicPrimeUnit p : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ unitFiltration ℚ_[p] 0))⟩)
      ⟨v, mem_invariants_ofLinearCharacter _ (unitFiltration_zero_le_ker p) v⟩ : ℚ) = v / 2 := by
  rw [rightAction_of_le_ker _ (unitFiltration_zero_le_ker p), MonoidHom.coe_ofClass,
    coe_unramifiedCharacter_padicPrimeUnit, inv_mul_eq_div]

/-- **The Hecke sum of `q_v` over `U p U` at `δ_1` is `v / 2`.** -/
theorem heckeSum_heckeTestMap_unramifiedCharacter (v : ℚ) :
    HeckeCoset.heckeSum (HeckeCoset.mk (unitFiltration ℚ_[p] 0) (unitFiltration ℚ_[p] 0)
        (⟨padicPrimeUnit p, Submonoid.mem_top _⟩ : (⊤ : Submonoid ℚ_[p]ˣ)))
        ((leftRegular ℚ ℚ_[p]ˣ).comp (⊤ : Submonoid ℚ_[p]ˣ).subtype) (Submonoid.mem_top _) le_top
        (heckeTestMap (ofLinearCharacter
          (unramifiedCharacter ℚ_[p] (Units.mk0 (2 : ℚ) two_ne_zero) : ℚ_[p]ˣ →* ℚˣ)) v)
        (MonoidAlgebra.single 1 1) = v / 2 := by
  rw [heckeSum_heckeTestMap_of_le_ker _ (unitFiltration_zero_le_ker p), MonoidHom.coe_ofClass,
    coe_unramifiedCharacter_padicPrimeUnit, inv_mul_eq_div]

end Padic

section ValuationQuotient

/-- **`q_v(δ_ϖ) = v / 2` on the valuation quotient.** For the character `n ↦ 2^n` of `ℤ`, with
trivial level, `q_v` sends the point mass at the generator `ϖ = 1` to `v / 2`. -/
theorem heckeTestMap_zpowersHom_single_ofAdd_one (v : ℚ) :
    heckeTestMap (ofLinearCharacter (zpowersHom ℚˣ (Units.mk0 (2 : ℚ) two_ne_zero))) v
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1) = v / 2 := by
  rw [heckeTestMap_single, one_smul, ofLinearCharacter_apply, map_inv, zpowersHom_apply,
    toAdd_ofAdd, zpow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_div]

end ValuationQuotient

end TauCeti.HeckeAlgebraLevel.UnramifiedCheck
