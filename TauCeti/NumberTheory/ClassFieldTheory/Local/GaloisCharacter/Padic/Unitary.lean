/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter.Padic.Abelianization
public import TauCeti.NumberTheory.LocalField.UnitFiltration.ZHat
public import TauCeti.NumberTheory.Padics.UnitsCharacter.Unitary

/-!
# Unitary `ℚ_pˣ`-characters as `Lˣ`-valued Galois characters

For any nonarchimedean local field `L`, a unitary continuous character `δ : ℚ_[p]ˣ →ₜ* Lˣ` extends
continuously to `G_{ℚ_p} →ₜ* Lˣ` via `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary`,
lifting `δ(p)` into the profinite depth-zero unit group `U(L, 0)`.

Conversely, every continuous Galois character `χ : G_{ℚ_p} →ₜ* Lˣ` pulls back along
`geometricArtinMap ℚ_[p]` to `χ.ofGaloisCharacter : ℚ_[p]ˣ →ₜ* Lˣ`
(`ContinuousMonoidHom.ofGaloisCharacter`), which is automatically unitary because `G_{ℚ_p}^{ab}`
is compact (`TauCeti.PadicUnitsCharacter.isUnitary_ofGaloisCharacter`). The two operations are
mutually inverse (`TauCeti.PadicUnitsCharacter.ofGaloisCharacter_toGaloisCharacterOfUnitary` and
`TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_ofGaloisCharacter`).

## Main definitions

* `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary`: continuous Galois extension of a
  unitary character `δ : ℚ_[p]ˣ →ₜ* Lˣ`.

## Main results

* `TauCeti.PadicUnitsCharacter.isUnitary_ofGaloisCharacter`: the geometric Artin pullback
  `χ.ofGaloisCharacter` of any continuous Galois character `χ : G_{ℚ_p} →ₜ* Lˣ` is unitary.
* `TauCeti.PadicUnitsCharacter.ofGaloisCharacter_toGaloisCharacterOfUnitary` and
  `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_ofGaloisCharacter`: round-trip laws
  between `toGaloisCharacterOfUnitary` and `ContinuousMonoidHom.ofGaloisCharacter`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  Introduction §1.
* P. Colmez, *Représentations triangulines de dimension 2*, Astérisque 319 (2008), §0.1.
-/

public section

noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

open TauCeti.ClassFieldTheory

section UnitaryExtension

variable {p : ℕ} [Fact p.Prime]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- Continuous Galois extension of a unitary character `δ : ℚ_[p]ˣ →ₜ* Lˣ` into a nonarchimedean
local field `L`, built via `zHatLiftUnitFiltration` into the profinite unit group `U(L, 0)`. -/
def PadicUnitsCharacter.toGaloisCharacterOfUnitary (δ : PadicUnitsCharacter p L)
    (hδ : δ.IsUnitary) : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ :=
  δ.toGaloisCharacterOfZHat (zHatLiftUnitFiltration (δ (padicPrimeUnit p))
    ((PadicUnitsCharacter.isUnitary_iff_valuation_padicPrimeUnit_eq_one δ).mp hδ))

/-- `δ.toGaloisCharacterOfUnitary hδ` is `δ.toGaloisCharacterOfZHat` specialized at
`zHatLiftUnitFiltration`. -/
theorem PadicUnitsCharacter.toGaloisCharacterOfUnitary_eq_toGaloisCharacterOfZHat
    (δ : PadicUnitsCharacter p L) (hδ : δ.IsUnitary) :
    δ.toGaloisCharacterOfUnitary hδ =
      δ.toGaloisCharacterOfZHat (zHatLiftUnitFiltration (δ (padicPrimeUnit p))
        ((PadicUnitsCharacter.isUnitary_iff_valuation_padicPrimeUnit_eq_one δ).mp hδ)) :=
  (rfl)

/-- Evaluating `δ.toGaloisCharacterOfUnitary hδ` on a lift of `geometricArtinMap ℚ_[p] x` gives
`δ x`. -/
theorem PadicUnitsCharacter.toGaloisCharacterOfUnitary_geometricArtinMap
    (δ : PadicUnitsCharacter p L) (hδ : δ.IsUnitary) (x : ℚ_[p]ˣ)
    (σ : Field.absoluteGaloisGroup ℚ_[p])
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]) = geometricArtinMap ℚ_[p] x) :
    δ.toGaloisCharacterOfUnitary hδ σ = δ x := by
  rw [PadicUnitsCharacter.toGaloisCharacterOfUnitary,
    ← ContinuousMonoidHom.padicGaloisCharacterOfZHat_mk, hσ]
  exact δ.padicGaloisCharacterOfZHat_geometricArtinMap_of_eq _ (zHatLiftUnitFiltration_gen _ _) x

/-- The character `χ.ofGaloisCharacter` of `ℚ_[p]ˣ` attached to any continuous Galois character
`χ : G_{ℚ_p} →ₜ* Lˣ` is unitary. -/
theorem PadicUnitsCharacter.isUnitary_ofGaloisCharacter
    (χ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) :
    PadicUnitsCharacter.IsUnitary (χ.ofGaloisCharacter : PadicUnitsCharacter p L) :=
  (PadicUnitsCharacter.isUnitary_iff_forall_valuation_eq_one _).mpr fun x ↦ by
    rw [ContinuousMonoidHom.ofGaloisCharacter_apply]
    exact (TopologicalAbelianization.lift χ).valuation_apply_eq_one (geometricArtinMap ℚ_[p] x)

/-- Pulling `δ.toGaloisCharacterOfUnitary hδ` back along `geometricArtinMap ℚ_[p]` recovers `δ`. -/
@[simp]
theorem PadicUnitsCharacter.ofGaloisCharacter_toGaloisCharacterOfUnitary
    (δ : PadicUnitsCharacter p L) (hδ : δ.IsUnitary) :
    (δ.toGaloisCharacterOfUnitary hδ).ofGaloisCharacter = δ := by
  ext1 x
  rw [ContinuousMonoidHom.ofGaloisCharacter_apply, PadicUnitsCharacter.toGaloisCharacterOfUnitary,
    ContinuousMonoidHom.lift_toGaloisCharacterOfZHat]
  exact δ.padicGaloisCharacterOfZHat_geometricArtinMap_of_eq _ (zHatLiftUnitFiltration_gen _ _) x

/-- Extending `χ.ofGaloisCharacter` via `toGaloisCharacterOfUnitary` recovers `χ`. -/
@[simp]
theorem PadicUnitsCharacter.toGaloisCharacterOfUnitary_ofGaloisCharacter
    (χ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ) :
    PadicUnitsCharacter.toGaloisCharacterOfUnitary (χ.ofGaloisCharacter)
      (PadicUnitsCharacter.isUnitary_ofGaloisCharacter χ) = χ := by
  have hval : valuation L (χ.ofGaloisCharacter (padicPrimeUnit p) : L) = 1 :=
    (PadicUnitsCharacter.isUnitary_iff_forall_valuation_eq_one _).mp
      (PadicUnitsCharacter.isUnitary_ofGaloisCharacter χ) (padicPrimeUnit p)
  have hab :
      ContinuousMonoidHom.padicGaloisCharacterOfZHat χ.ofGaloisCharacter
          (zHatLiftUnitFiltration _ hval) =
        TopologicalAbelianization.lift χ :=
    continuousMonoidHom_ext_geometricArtinMap fun x ↦ by
      rw [ContinuousMonoidHom.padicGaloisCharacterOfZHat_geometricArtinMap_of_eq _ _
        (zHatLiftUnitFiltration_gen _ hval), ContinuousMonoidHom.ofGaloisCharacter_apply]
  ext1 σ
  rw [PadicUnitsCharacter.toGaloisCharacterOfUnitary,
    ← ContinuousMonoidHom.padicGaloisCharacterOfZHat_mk, hab, TopologicalAbelianization.lift_mk]

end UnitaryExtension

end TauCeti
