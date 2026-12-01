/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter.Padic.Abelianization
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter.Weil
public import TauCeti.NumberTheory.LocalField.UnitFiltration.ZHat
public import TauCeti.NumberTheory.Padics.UnitsCharacter.Unitary

/-!
# Unitary `ℚ_pˣ`-characters as `Lˣ`-valued Galois characters

For any nonarchimedean local field `L`, a unitary continuous character `δ : ℚ_[p]ˣ →ₜ* Lˣ` extends
continuously to `G_{ℚ_p} →ₜ* Lˣ` via `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary`,
lifting `δ(p)` into the profinite depth-zero unit group `U(L, 0)` and restricting on `W_{ℚ_p}`
to `δ.toWeilCharacter` (`TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_weilToAbsolute`).

Conversely, every continuous Galois character `χ : G_{ℚ_p} →ₜ* Lˣ` pulls back along
`geometricArtinMap ℚ_[p]` to `χ.ofGaloisCharacter : ℚ_[p]ˣ →ₜ* Lˣ`
(`ContinuousMonoidHom.ofGaloisCharacter`), which is automatically unitary because `G_{ℚ_p}^{ab}`
is compact (`TauCeti.PadicUnitsCharacter.isUnitary_ofGaloisCharacter`). The two operations are
mutually inverse (`TauCeti.PadicUnitsCharacter.ofGaloisCharacter_toGaloisCharacterOfUnitary` and
`TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_ofGaloisCharacter`) and respect trivial,
product, and inverse characters (`TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_one`,
`TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_mul`,
`TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_inv`). Thus a character
`δ : ℚ_[p]ˣ →ₜ* Lˣ` extends continuously to `G_{ℚ_p}` if and only if it is unitary
(`TauCeti.PadicUnitsCharacter.exists_galoisCharacter_iff_isUnitary`); in particular,
`x ↦ algebraMap ℚ_[p] L x` admits no continuous Galois extension
(`TauCeti.not_exists_galoisCharacter_padicAlgebraMapCharacter`).

## Main definitions

* `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary`: continuous Galois extension of a
  unitary character `δ : ℚ_[p]ˣ →ₜ* Lˣ`.

## Main results

* `TauCeti.PadicUnitsCharacter.isUnitary_ofGaloisCharacter`: the geometric Artin pullback
  `χ.ofGaloisCharacter` of any continuous Galois character `χ : G_{ℚ_p} →ₜ* Lˣ` is unitary.
* `TauCeti.PadicUnitsCharacter.ofGaloisCharacter_toGaloisCharacterOfUnitary` and
  `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_ofGaloisCharacter`: round-trip laws
  between `toGaloisCharacterOfUnitary` and `ContinuousMonoidHom.ofGaloisCharacter`.
* `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_one`,
  `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_mul`,
  `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_inv`: compatibility of
  `toGaloisCharacterOfUnitary` with trivial, product, and inverse characters.
* `TauCeti.PadicUnitsCharacter.toGaloisCharacterOfUnitary_weilToAbsolute`: Weil compatibility for
  `toGaloisCharacterOfUnitary`.
* `TauCeti.PadicUnitsCharacter.exists_galoisCharacter_iff_isUnitary`: exact unitary criterion over
  a nonarchimedean local field `L`.
* `TauCeti.not_exists_galoisCharacter_padicAlgebraMapCharacter`: `x ↦ algebraMap ℚ_[p] L x` admits
  no continuous Galois extension.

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

/-- `toGaloisCharacterOfUnitary` sends the trivial character to `1`. -/
@[simp]
theorem PadicUnitsCharacter.toGaloisCharacterOfUnitary_one
    (h : (1 : PadicUnitsCharacter p L).IsUnitary) :
    PadicUnitsCharacter.toGaloisCharacterOfUnitary (1 : PadicUnitsCharacter p L) h = 1 := by
  rw [← PadicUnitsCharacter.toGaloisCharacterOfUnitary_ofGaloisCharacter
    (1 : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ)]
  simp only [ContinuousMonoidHom.ofGaloisCharacter_one]

/-- `toGaloisCharacterOfUnitary` sends products to products. -/
@[simp]
theorem PadicUnitsCharacter.toGaloisCharacterOfUnitary_mul
    {δ₁ δ₂ : PadicUnitsCharacter p L} (h₁ : δ₁.IsUnitary) (h₂ : δ₂.IsUnitary) :
    (δ₁ * δ₂).toGaloisCharacterOfUnitary (PadicUnitsCharacter.isUnitary_mul h₁ h₂) =
      δ₁.toGaloisCharacterOfUnitary h₁ * δ₂.toGaloisCharacterOfUnitary h₂ := by
  rw [← PadicUnitsCharacter.toGaloisCharacterOfUnitary_ofGaloisCharacter
    (δ₁.toGaloisCharacterOfUnitary h₁ * δ₂.toGaloisCharacterOfUnitary h₂)]
  simp only [ContinuousMonoidHom.ofGaloisCharacter_mul,
    PadicUnitsCharacter.ofGaloisCharacter_toGaloisCharacterOfUnitary]

/-- `toGaloisCharacterOfUnitary` sends inverses to inverses. -/
@[simp]
theorem PadicUnitsCharacter.toGaloisCharacterOfUnitary_inv
    {δ : PadicUnitsCharacter p L} (h : δ⁻¹.IsUnitary) :
    δ⁻¹.toGaloisCharacterOfUnitary h =
      (δ.toGaloisCharacterOfUnitary ((PadicUnitsCharacter.isUnitary_inv_iff δ).mp h))⁻¹ := by
  rw [← PadicUnitsCharacter.toGaloisCharacterOfUnitary_ofGaloisCharacter
    (δ.toGaloisCharacterOfUnitary ((PadicUnitsCharacter.isUnitary_inv_iff δ).mp h))⁻¹]
  simp only [ContinuousMonoidHom.ofGaloisCharacter_inv,
    PadicUnitsCharacter.ofGaloisCharacter_toGaloisCharacterOfUnitary]

/-- `toGaloisCharacterOfUnitary` restricts on `W_{ℚ_p}` to `δ.toWeilCharacter`. -/
theorem PadicUnitsCharacter.toGaloisCharacterOfUnitary_weilToAbsolute
    (δ : PadicUnitsCharacter p L) (hδ : δ.IsUnitary) (w : WeilGroup ℚ_[p]) :
    δ.toGaloisCharacterOfUnitary hδ (weilToAbsolute ℚ_[p] w) = δ.toWeilCharacter w := by
  rw [← ContinuousMonoidHom.toWeilCharacter_ofGaloisCharacter,
    δ.ofGaloisCharacter_toGaloisCharacterOfUnitary hδ]

/-- **Exact unitary criterion for Galois extension over a local field.** For any nonarchimedean
local field `L`, a continuous character `δ : ℚ_[p]ˣ →ₜ* Lˣ` extends continuously to
`G_{ℚ_p} →ₜ* Lˣ` if and only if `δ` is unitary (`v_L(δ(p)) = 1`). -/
theorem PadicUnitsCharacter.exists_galoisCharacter_iff_isUnitary (δ : PadicUnitsCharacter p L) :
    (∃ χ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ,
      ∀ w : WeilGroup ℚ_[p], χ (weilToAbsolute ℚ_[p] w) = δ.toWeilCharacter w) ↔ δ.IsUnitary := by
  refine ⟨fun ⟨χ, hχ⟩ ↦ ?_,
    fun hδ ↦ ⟨δ.toGaloisCharacterOfUnitary hδ, δ.toGaloisCharacterOfUnitary_weilToAbsolute hδ⟩⟩
  have heq : χ.ofGaloisCharacter = δ :=
    ContinuousMonoidHom.ext fun x ↦ by
      rw [ContinuousMonoidHom.ofGaloisCharacter_apply]
      exact weilToAbsolute_eq_iff_lift_geometricArtinMap_eq.mp hχ x
  exact heq ▸ PadicUnitsCharacter.isUnitary_ofGaloisCharacter χ

/-- **Non-extendability of `x ↦ algebraMap ℚ_[p] L x`.** For any nonarchimedean local field `L`
with a continuous `ℚ_[p]`-algebra structure (including `ℚ_[p]` itself and its finite extensions),
the character `x ↦ algebraMap ℚ_[p] L x` does not extend continuously from `W_{ℚ_p}` to
`G_{ℚ_p}`. -/
theorem not_exists_galoisCharacter_padicAlgebraMapCharacter (p : ℕ) [Fact p.Prime] (L : Type*)
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] (h : Continuous (algebraMap ℚ_[p] L)) :
    ¬ ∃ χ : Field.absoluteGaloisGroup ℚ_[p] →ₜ* Lˣ,
      ∀ w : WeilGroup ℚ_[p],
        χ (weilToAbsolute ℚ_[p] w) = (padicAlgebraMapCharacter p L h).toWeilCharacter w := by
  rw [PadicUnitsCharacter.exists_galoisCharacter_iff_isUnitary]
  exact not_isUnitary_padicAlgebraMapCharacter p L h

end UnitaryExtension

end TauCeti
