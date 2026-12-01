/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.ModP
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter.Padic.Abelianization
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter.Weil
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Padic
public import TauCeti.NumberTheory.Padics.UnitsCharacter.Coefficients
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Colmez's `ℚ_pˣ` Weil formula and Galois extensions

Over `ℚ_[p]`, Colmez's explicit reciprocity formula gives
`δ.toWeilCharacter w = δ(p) ^ (-deg w) * δ(χ_cyc(w))`
(`ContinuousMonoidHom.padic_toWeilCharacter_apply`). For a commutative topological group `G` with
continuous multiplication and `[T1Space G]`, a continuous character `δ : ℚ_[p]ˣ →ₜ* G` extends
continuously to `G_{ℚ_p} →ₜ* G` if and only if `n ↦ δ(p) ^ n` extends to a continuous
homomorphism `ℤ̂ →ₜ* G` (`ContinuousMonoidHom.exists_galoisCharacter_iff_exists_zHat`). In
particular, an extension exists when `G` is profinite (`ContinuousMonoidHom.padicGaloisCharacter`
from `GaloisCharacter.Padic.Abelianization`, restricting on `W_{ℚ_p}` via
`ContinuousMonoidHom.padicGaloisCharacter_weilToAbsolute`, covering e.g. `ℤ_[p]ˣ`, `𝒪[L]ˣ`,
`(ZMod p)ˣ`) or when `δ(p)` has finite order
(`ContinuousMonoidHom.toGaloisCharacterOfFinOrderAtPrime` from
`GaloisCharacter.Padic.Abelianization`); the unitary specialization over a nonarchimedean local
field `L` is in `TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter.Padic.Unitary`.

Under this dictionary, `x ↦ x |x|_p` corresponds to `continuousLocalCyclotomicCharacter p ℚ_[p]`
(`TauCeti.continuousLocalCyclotomicCharacter_weilToAbsolute_eq_toWeilCharacter_padicUnitPart` and
`ContinuousMonoidHom.padicGaloisCharacter_padicUnitPart`), and `ω` corresponds to
`modPLocalCyclotomicCharacter p ℚ_[p]`
(`TauCeti.padicGaloisCharacter_padicModPCyclotomicCharacter`).

## Main results

* `ContinuousMonoidHom.padic_toWeilCharacter_apply`: Colmez's formula on `W_{ℚ_p}`.
* `ContinuousMonoidHom.toGaloisCharacterOfZHat_weilToAbsolute_iff`,
  `ContinuousMonoidHom.toGaloisCharacterOfZHat_weilToAbsolute`: Weil compatibility for
  `ContinuousMonoidHom.toGaloisCharacterOfZHat`.
* `ContinuousMonoidHom.exists_galoisCharacter_iff_exists_zHat`,
  `ContinuousMonoidHom.exists_galoisCharacter_iff_exists_zHat_ofInt`: exact extension criteria.
* `ContinuousMonoidHom.toGaloisCharacterOfFinOrderAtPrime_weilToAbsolute`,
  `ContinuousMonoidHom.padicGaloisCharacter_weilToAbsolute`: Weil compatibility for the
  finite-order and profinite constructors.
* `TauCeti.continuousLocalCyclotomicCharacter_weilToAbsolute_eq_toWeilCharacter_padicUnitPart`,
  `TauCeti.padicGaloisCharacter_padicModPCyclotomicCharacter`: canonical cyclotomic checks.

## References

* P. Colmez, *Représentations de GL₂(ℚ_p) et (φ, Γ)-modules*, Astérisque 330 (2010),
  Introduction §1.
* P. Colmez, *Représentations triangulines de dimension 2*, Astérisque 319 (2008), §0.1.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4.
-/

public section

noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

namespace ContinuousMonoidHom

open TauCeti TauCeti.ClassFieldTheory

section WeilFormula

/-- **Colmez's formula on the local Weil group.** For every `w ∈ W_{ℚ_p}`,
`δ.toWeilCharacter w = δ(p) ^ (-deg w) * δ(χ_cyc(w))`. -/
theorem padic_toWeilCharacter_apply {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (δ : ℚ_[p]ˣ →ₜ* G) (w : WeilGroup ℚ_[p]) :
    δ.toWeilCharacter w =
      δ (padicPrimeUnit p) ^ (-(weilDegree ℚ_[p] w).toAdd) *
        δ (padicIntUnitsInclusion p
          (localCyclotomicCharacter p ℚ_[p] (weilToAbsolute ℚ_[p] w))) := by
  rw [toWeilCharacter_apply, localWeilGeometricArtinEquiv_symm_padic_mk, map_mul, map_zpow]

end WeilFormula

section GaloisExtension

variable {p : ℕ} [Fact p.Prime]

section CommGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [ContinuousMul G]

/-- **Exact compatibility condition for `toGaloisCharacterOfZHat`.** `δ.toGaloisCharacterOfZHat φ`
restricts on `W_{ℚ_p}` to `δ.toWeilCharacter` if and only if `φ zHat.gen = δ(p)`. -/
theorem toGaloisCharacterOfZHat_weilToAbsolute_iff (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G) :
    (∀ w : WeilGroup ℚ_[p],
        δ.toGaloisCharacterOfZHat φ (weilToAbsolute ℚ_[p] w) = δ.toWeilCharacter w) ↔
      φ zHat.gen = δ (padicPrimeUnit p) := by
  simp_rw [← δ.padicGaloisCharacterOfZHat_mk φ]
  rw [weilToAbsolute_eq_iff_geometricArtinMap_eq]
  refine ⟨fun h ↦ ?_, fun hφ x ↦ δ.padicGaloisCharacterOfZHat_geometricArtinMap_of_eq φ hφ x⟩
  have hp := h (padicPrimeUnit p)
  rw [padicGaloisCharacterOfZHat_geometricArtinMap] at hp
  simpa using hp

/-- If `φ zHat.gen = δ(p)`, then `δ.toGaloisCharacterOfZHat φ` restricts on `W_{ℚ_p}` to
`δ.toWeilCharacter`. -/
theorem toGaloisCharacterOfZHat_weilToAbsolute (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G)
    (hφ : φ zHat.gen = δ (padicPrimeUnit p)) (w : WeilGroup ℚ_[p]) :
    δ.toGaloisCharacterOfZHat φ (weilToAbsolute ℚ_[p] w) = δ.toWeilCharacter w :=
  (δ.toGaloisCharacterOfZHat_weilToAbsolute_iff φ).mpr hφ w

/-- **Exact extension criterion to `G_{ℚ_p}`.** For a commutative `T1` topological group `G` with
continuous multiplication, a continuous character `δ : ℚ_[p]ˣ →ₜ* G` extends continuously to
`G_{ℚ_p} →ₜ* G` if and only if there is a continuous homomorphism `φ : ℤ̂ →ₜ* G` with
`φ zHat.gen = δ(p)`. -/
theorem exists_galoisCharacter_iff_exists_zHat [T1Space G] (δ : ℚ_[p]ˣ →ₜ* G) :
    (∃ χ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* G,
      ∀ w : WeilGroup ℚ_[p], χ (weilToAbsolute ℚ_[p] w) = δ.toWeilCharacter w) ↔
      ∃ φ : zHat.{0} →ₜ* G, φ zHat.gen = δ (padicPrimeUnit p) := by
  constructor
  · rintro ⟨χ, hχ⟩
    let φ : zHat.{0} →ₜ* G :=
      ((TopologicalAbelianization.lift χ).comp
        ((padicAbsoluteGaloisGroupAbelianizationEquiv p).symm :
          zHat.{0} × ℤ_[p]ˣ →ₜ* Field.absoluteGaloisGroupAbelianization ℚ_[p])).comp
        ((ContinuousMulEquiv.inv zHat.{0} : zHat.{0} →ₜ* zHat.{0}).prod 1)
    have hφ (z : zHat.{0}) :
        φ z = TopologicalAbelianization.lift χ
          ((padicAbsoluteGaloisGroupAbelianizationEquiv p).symm (z⁻¹, 1)) := by
      simp [φ]
    have hgen : (padicAbsoluteGaloisGroupAbelianizationEquiv p).symm (zHat.gen⁻¹, 1) =
        geometricArtinMap ℚ_[p] (padicPrimeUnit p) := by
      simpa using
        padicAbsoluteGaloisGroupAbelianizationEquiv_symm_zpow_neg_padicUnitPart p
          (padicPrimeUnit p)
    refine ⟨φ, ?_⟩
    rw [hφ, hgen, lift_geometricArtinMap_eq_of_weilToAbsolute hχ]
  · rintro ⟨φ, hφ⟩
    exact ⟨δ.toGaloisCharacterOfZHat φ, δ.toGaloisCharacterOfZHat_weilToAbsolute φ hφ⟩

/-- Equivalent form of the extension criterion in terms of the dense subgroup `ℤ → ℤ̂`: for a
commutative `T1` topological group `G` with continuous multiplication, `δ` extends to `G_{ℚ_p}` if
and only if `n ↦ δ(p) ^ n` extends continuously along `zHat.ofInt`. -/
theorem exists_galoisCharacter_iff_exists_zHat_ofInt [T1Space G] (δ : ℚ_[p]ˣ →ₜ* G) :
    (∃ χ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* G,
      ∀ w : WeilGroup ℚ_[p], χ (weilToAbsolute ℚ_[p] w) = δ.toWeilCharacter w) ↔
      ∃ φ : zHat.{0} →ₜ* G, ∀ n : ℤ,
        φ (zHat.ofInt (.ofAdd n)) = δ (padicPrimeUnit p) ^ n := by
  rw [δ.exists_galoisCharacter_iff_exists_zHat]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun n ↦ by rw [zHat.ofInt_ofAdd, map_zpow, hφ]⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ, by simpa using hφ 1⟩⟩

/-- `toGaloisCharacterOfFinOrderAtPrime` restricts on `W_{ℚ_p}` to `δ.toWeilCharacter`. -/
theorem toGaloisCharacterOfFinOrderAtPrime_weilToAbsolute (δ : ℚ_[p]ˣ →ₜ* G)
    (hfin : IsOfFinOrder (δ (padicPrimeUnit p))) (w : WeilGroup ℚ_[p]) :
    δ.toGaloisCharacterOfFinOrderAtPrime hfin (weilToAbsolute ℚ_[p] w) = δ.toWeilCharacter w := by
  rw [toGaloisCharacterOfFinOrderAtPrime_eq_toGaloisCharacterOfZHat]
  exact δ.toGaloisCharacterOfZHat_weilToAbsolute _ (zHat.liftOfFinOrder_gen hfin) w

end CommGroup

section Profinite

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A]

/-- For a profinite commutative topological group `A`, `padicGaloisCharacter δ` restricts on
`W_{ℚ_p}` (via `G_{ℚ_p}^{ab}`) to `δ.toWeilCharacter`. -/
theorem padicGaloisCharacter_weilToAbsolute (δ : ℚ_[p]ˣ →ₜ* A) (w : WeilGroup ℚ_[p]) :
    padicGaloisCharacter δ
        (weilToAbsolute ℚ_[p] w : Field.absoluteGaloisGroupAbelianization ℚ_[p]) =
      δ.toWeilCharacter w := by
  have h :
      padicGaloisCharacter δ
          (weilToAbsolute ℚ_[p] w : Field.absoluteGaloisGroupAbelianization ℚ_[p]) =
        δ.toGaloisCharacterOfZHat (zHat.lift (δ (padicPrimeUnit p))) (weilToAbsolute ℚ_[p] w) := by
    rw [padicGaloisCharacter_eq_padicGaloisCharacterOfZHat, padicGaloisCharacterOfZHat_mk]
  exact h.trans (δ.toGaloisCharacterOfZHat_weilToAbsolute _ (zHat.lift_gen _) w)

end Profinite

end GaloisExtension

end ContinuousMonoidHom

namespace TauCeti

open TauCeti.ClassFieldTheory

/-! ### Canonical character identifications -/

section CanonicalChecks

variable (p : ℕ) [Fact p.Prime]

/-- **Cyclotomic character check.** Under Colmez's normalization, the unitary character
`x ↦ x |x|_p` (`TauCeti.padicUnitPart p`) corresponds on `W_{ℚ_p}` to the `p`-adic cyclotomic
character. -/
theorem continuousLocalCyclotomicCharacter_weilToAbsolute_eq_toWeilCharacter_padicUnitPart
    (w : WeilGroup ℚ_[p]) :
    continuousLocalCyclotomicCharacter p ℚ_[p] (weilToAbsolute ℚ_[p] w) =
      (padicUnitPart p).toWeilCharacter w := by
  rw [continuousLocalCyclotomicCharacter_apply, ← abelianizedLocalCyclotomicCharacter_mk,
    ← ContinuousMonoidHom.padicGaloisCharacter_padicUnitPart p,
    ContinuousMonoidHom.padicGaloisCharacter_weilToAbsolute]

/-- **Mod-`p` cyclotomic character check.** Under Colmez's normalization, `ω` corresponds on
`W_{ℚ_p}` to `modPLocalCyclotomicCharacter p ℚ_[p]`. -/
theorem modPLocalCyclotomicCharacter_weilToAbsolute_eq_toWeilCharacter_padicModPCyclotomicCharacter
    (w : WeilGroup ℚ_[p]) :
    modPLocalCyclotomicCharacter p ℚ_[p] (weilToAbsolute ℚ_[p] w) =
      (padicModPCyclotomicCharacter p).toWeilCharacter w := by
  have h := congrArg PadicInt.unitsToZMod
    (continuousLocalCyclotomicCharacter_weilToAbsolute_eq_toWeilCharacter_padicUnitPart p w)
  simpa [modPLocalCyclotomicCharacter_eq, padicModPCyclotomicCharacter_eq,
    ContinuousMonoidHom.toWeilCharacter_apply] using h

/-- The unique continuous Galois extension of `padicModPCyclotomicCharacter p` (`ω`) is
`modPLocalCyclotomicCharacter p ℚ_[p]`. -/
theorem padicGaloisCharacter_padicModPCyclotomicCharacter :
    (ContinuousMonoidHom.padicGaloisCharacter (padicModPCyclotomicCharacter p)).comp
        (Subgroup.quotientMkContinuousMonoidHom
          (commutator (Field.absoluteGaloisGroup ℚ_[p])).topologicalClosure) =
      modPLocalCyclotomicCharacter p ℚ_[p] :=
  galoisCharacter_eq_of_weilToAbsolute_eq fun w ↦ by
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      Subgroup.quotientMkContinuousMonoidHom_apply,
      ContinuousMonoidHom.padicGaloisCharacter_weilToAbsolute,
      modPLocalCyclotomicCharacter_weilToAbsolute_eq_toWeilCharacter_padicModPCyclotomicCharacter]

end CanonicalChecks

end TauCeti
