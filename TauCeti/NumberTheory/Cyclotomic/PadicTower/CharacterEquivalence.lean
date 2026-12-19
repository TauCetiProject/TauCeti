/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity

/-!
# The cyclotomic tower character over the p-adic rationals

If an extension of the p-adic rationals contains primitive roots of unity of every
p-power order, its cyclotomic tower character is a continuous group equivalence
with the p-adic units. A chosen principal unit of exact depth then parameterizes
the subgroup of that depth by the additive p-adic integers.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
  [∀ n, HasEnoughRootsOfUnity L (p ^ n)]

local notation "F" => cyclotomicTower p ℚ_[p] L

/-- Over the p-adic rationals the full cyclotomic tower has Galois group
topologically isomorphic to the group of p-adic units. -/
noncomputable def cyclotomicTowerCharacterEquivRatPadic : (F ≃ₐ[ℚ_[p]] F) ≃ₜ* ℤ_[p]ˣ :=
  ContinuousMulEquiv.ofBijectiveOfCompact
    (cyclotomicTowerCharacter p ℚ_[p] L)
    (continuous_cyclotomicTowerCharacter p ℚ_[p] L)
    ⟨cyclotomicTowerCharacter_injective p ℚ_[p] L, by
      rw [← MonoidHom.range_eq_top, range_cyclotomicTowerCharacter, MonoidHom.range_eq_top]
      exact surjective_localCyclotomicCharacter_ratPadic p⟩

@[simp]
theorem cyclotomicTowerCharacterEquivRatPadic_apply (σ : F ≃ₐ[ℚ_[p]] F) :
    cyclotomicTowerCharacterEquivRatPadic p L σ = cyclotomicTowerCharacter p ℚ_[p] L σ := by
  unfold cyclotomicTowerCharacterEquivRatPadic
  exact congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) σ

/-- A chosen principal unit of exact depth gives a continuous embedding of the additive
p-adic integers into the Galois group of the full cyclotomic tower. -/
noncomputable def cyclotomicTowerPrincipalParameterization {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    Multiplicative ℤ_[p] →ₜ* (F ≃ₐ[ℚ_[p]] F) :=
  (cyclotomicTowerCharacterEquivRatPadic p L).symm.toContinuousMonoidHom.comp
    ((⟨(unitsPrincipal p f).subtype, continuous_subtypeVal⟩ :
        unitsPrincipal p f →ₜ* ℤ_[p]ˣ).comp
      (principalUnitsEquiv hf hf₂ hw hw').toContinuousMonoidHom)

/-- The parameterized automorphism has the prescribed principal-unit character. -/
theorem cyclotomicTowerPrincipalParameterization_character {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) (z : Multiplicative ℤ_[p]) :
    cyclotomicTowerCharacter p ℚ_[p] L
      (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw' z) =
      (principalUnitsEquiv hf hf₂ hw hw' z : ℤ_[p]ˣ) := by
  rw [← cyclotomicTowerCharacterEquivRatPadic_apply]
  change (cyclotomicTowerCharacterEquivRatPadic p L)
    ((cyclotomicTowerCharacterEquivRatPadic p L).symm _) = _
  exact (cyclotomicTowerCharacterEquivRatPadic p L).apply_symm_apply _

/-- The principal-unit parameterization is injective. -/
theorem cyclotomicTowerPrincipalParameterization_injective {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    Function.Injective (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw') := by
  intro x y h
  apply (principalUnitsEquiv hf hf₂ hw hw').injective
  apply Subtype.ext
  rw [← cyclotomicTowerPrincipalParameterization_character p L hf hf₂ hw hw',
    ← cyclotomicTowerPrincipalParameterization_character p L hf hf₂ hw hw', h]

/-- The parameterization has precisely the Galois subgroup whose character has principal
depth at least f as its image. -/
theorem cyclotomicTowerPrincipalParameterization_range {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw').toMonoidHom.range =
      (unitsPrincipal p f).comap (cyclotomicTowerCharacter p ℚ_[p] L) := by
  ext σ
  constructor
  · rintro ⟨z, rfl⟩
    change cyclotomicTowerCharacter p ℚ_[p] L
      (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw' z) ∈ unitsPrincipal p f
    rw [cyclotomicTowerPrincipalParameterization_character]
    exact (principalUnitsEquiv hf hf₂ hw hw' z).property
  · intro hs
    let u : unitsPrincipal p f := ⟨cyclotomicTowerCharacter p ℚ_[p] L σ, hs⟩
    refine ⟨(principalUnitsEquiv hf hf₂ hw hw').symm u, ?_⟩
    apply cyclotomicTowerCharacter_injective p ℚ_[p] L
    change cyclotomicTowerCharacter p ℚ_[p] L
      (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw'
        ((principalUnitsEquiv hf hf₂ hw hw').symm u)) =
          cyclotomicTowerCharacter p ℚ_[p] L σ
    rw [cyclotomicTowerPrincipalParameterization_character,
      ContinuousMulEquiv.apply_symm_apply]

/-- At the additive generator one, the parameterized Galois element has character w. -/
theorem cyclotomicTowerPrincipalParameterization_character_one {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    cyclotomicTowerCharacter p ℚ_[p] L
      (cyclotomicTowerPrincipalParameterization p L hf hf₂ hw hw'
        (Multiplicative.ofAdd 1)) = w := by
  rw [cyclotomicTowerPrincipalParameterization_character, principalUnitsEquiv_ofAdd_one]

end TauCeti
