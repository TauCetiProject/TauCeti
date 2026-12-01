/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.UnitFiltration
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Canonical splitting of `ℚ_pˣ`

Every `x ∈ ℚ_pˣ` is uniquely `x = p ^ v_p(x) * u` with `u ∈ ℤ_pˣ`. The unit part `u = x |x|`,
where `|x| = p ^ (-v_p(x))` is the normalized absolute value, is the continuous character
`TauCeti.padicUnitPart p : ℚ_[p]ˣ →ₜ* ℤ_[p]ˣ` sending `p` to `1` and restricting to the identity
on `ℤ_[p]ˣ` via `TauCeti.padicIntUnitsInclusion p : ℤ_[p]ˣ →ₜ* ℚ_[p]ˣ`.

Using the canonical uniformizer `p` (`TauCeti.padicPrimeUnit p`), the multiplicative group
`ℚ_[p]ˣ` splits topologically as `Multiplicative ℤ × ℤ_[p]ˣ` via
`x ↦ (v_p(x), x · p^{-v_p(x)})` (`TauCeti.padicUnitsEquivIntProd p`), with inverse
`(n, u) ↦ p ^ n * u`. This specializes the local-field splitting `TauCeti.unitsEquivIntProd`
and identifies `unitFiltration ℚ_[p] 0` with `ℤ_[p]ˣ` via
`TauCeti.unitFiltrationZeroPadicEquiv p`.

## Main definitions

* `TauCeti.padicUnitPart p`: the character `x ↦ x |x|` of `ℚ_pˣ` with values in `ℤ_pˣ`.
* `TauCeti.padicUnitsEquivIntProd`: the canonical splitting
  `ℚ_[p]ˣ ≃ₜ* Multiplicative ℤ × ℤ_[p]ˣ`, specializing `TauCeti.unitsEquivIntProd`.

## Main results

* `TauCeti.padicUnitPart_apply_of_eq`: if `x = p ^ k u` with `u ∈ ℤ_pˣ`, then `x |x| = u`.
* `TauCeti.padicUnitPart_comp_padicIntUnitsInclusion`: `padicUnitPart p` composed with
  `padicIntUnitsInclusion p` is the identity on `ℤ_[p]ˣ`.
* `TauCeti.coe_eq_zpow_valuation_mul_padicUnitPart`,
  `TauCeti.eq_padicPrimeUnit_zpow_mul_padicUnitPart`: `x = p ^ v(x) · x |x|`.
* `TauCeti.padicUnits_hom_ext`: a homomorphism out of `ℚ_pˣ` is determined by its value at `p`
  and its restriction to `ℤ_pˣ`.
* `TauCeti.padicUnitsEquivIntProd_apply_snd`: the `ℤ_[p]ˣ`-component of `padicUnitsEquivIntProd p`
  is `TauCeti.padicUnitPart p`.
* `TauCeti.padicUnitsEquivIntProd_eq_of_decomposition`: if `x = p ^ k * w` with `w ∈ ℤ_[p]ˣ`, then
  `padicUnitsEquivIntProd p x = (.ofAdd k, w)`.
-/

public section

noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

section Splitting

variable {p : ℕ} [Fact p.Prime]

variable (p)

/-- **The canonical splitting `ℚ_[p]ˣ ≃ₜ* Multiplicative ℤ × ℤ_[p]ˣ`.** It specializes
`TauCeti.unitsEquivIntProd` at `p`, sending `x` to `(v_p(x), x · p^{-v_p(x)})`, with inverse
`(n, u) ↦ p ^ n * u`. -/
def padicUnitsEquivIntProd : ℚ_[p]ˣ ≃ₜ* Multiplicative ℤ × ℤ_[p]ˣ :=
  (unitsEquivIntProd ℚ_[p] (padicPrimeUnit p) (normalizedValuation_padicPrimeUnit p)).trans
    ((ContinuousMulEquiv.refl (Multiplicative ℤ)).prodCongr (unitFiltrationZeroPadicEquiv p))

/-- The `ℤ`-component of `padicUnitsEquivIntProd p` is the `p`-adic valuation. -/
@[simp]
theorem padicUnitsEquivIntProd_apply_fst (x : ℚ_[p]ˣ) :
    (padicUnitsEquivIntProd p x).1 = .ofAdd (x : ℚ_[p]).valuation :=
  Multiplicative.toAdd.injective <| by
    rw [padicUnitsEquivIntProd, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.prodCongr_apply]
    simp

/-- The inverse of `padicUnitsEquivIntProd p` sends `(n, u)` to `p ^ n * u`. -/
@[simp]
theorem padicUnitsEquivIntProd_symm_apply (z : Multiplicative ℤ × ℤ_[p]ˣ) :
    (padicUnitsEquivIntProd p).symm z =
      padicPrimeUnit p ^ z.1.toAdd * padicIntUnitsInclusion p z.2 := by
  rw [padicUnitsEquivIntProd, ContinuousMulEquiv.symm_trans_apply,
    ContinuousMulEquiv.prodCongr_symm, ContinuousMulEquiv.prodCongr_apply]
  simp

/-- If `x : ℚ_[p]ˣ` factors as `p ^ k * w` with `w ∈ ℤ_[p]ˣ`, then
`padicUnitsEquivIntProd p x = (.ofAdd k, w)`. -/
theorem padicUnitsEquivIntProd_eq_of_decomposition (x : ℚ_[p]ˣ) (k : ℤ) (w : ℤ_[p]ˣ)
    (hx : (x : ℚ_[p]) = (p : ℚ_[p]) ^ k * ((w : ℤ_[p]) : ℚ_[p])) :
    padicUnitsEquivIntProd p x = (.ofAdd k, w) := by
  rw [← (padicUnitsEquivIntProd p).apply_symm_apply (.ofAdd k, w)]
  congr 1
  apply Units.ext
  simpa [padicUnitsEquivIntProd_symm_apply] using hx

/-- `padicUnitsEquivIntProd p` sends `p` to `(.ofAdd 1, 1)`. -/
@[simp]
theorem padicUnitsEquivIntProd_padicPrimeUnit :
    padicUnitsEquivIntProd p (padicPrimeUnit p) = (.ofAdd 1, 1) := by
  rw [← (padicUnitsEquivIntProd p).apply_symm_apply (.ofAdd 1, 1)]
  simp

/-- `padicUnitsEquivIntProd p` sends a unit `u ∈ ℤ_[p]ˣ` to `(1, u)`. -/
@[simp]
theorem padicUnitsEquivIntProd_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    padicUnitsEquivIntProd p (padicIntUnitsInclusion p u) = (1, u) := by
  rw [← (padicUnitsEquivIntProd p).apply_symm_apply (1, u)]
  simp

end Splitting

section UnitPart

variable (p : ℕ) [Fact p.Prime]

/-- **Colmez's character `x|x|`**: the unit part `x |x| = x p ^ (-v(x))` of `x ∈ ℚ_pˣ`, as a
continuous character `ℚ_pˣ → ℤ_pˣ`. It sends `p` to `1` and is the identity on `ℤ_pˣ`
(`TauCeti.padicUnitPart_apply_of_eq`). -/
def padicUnitPart : ℚ_[p]ˣ →ₜ* ℤ_[p]ˣ :=
  (ContinuousMonoidHom.snd (Multiplicative ℤ) ℤ_[p]ˣ).comp
    (padicUnitsEquivIntProd p : ℚ_[p]ˣ →ₜ* Multiplicative ℤ × ℤ_[p]ˣ)

variable {p}

/-- The `ℤ_[p]ˣ`-component of `padicUnitsEquivIntProd p` is `TauCeti.padicUnitPart p`. -/
@[simp]
theorem padicUnitsEquivIntProd_apply_snd (x : ℚ_[p]ˣ) :
    (padicUnitsEquivIntProd p x).2 = padicUnitPart p x :=
  (rfl)

/-- The unit part of `x` is `x p ^ (-v(x))`. -/
@[simp]
theorem coe_padicUnitPart_apply (x : ℚ_[p]ˣ) :
    ((padicUnitPart p x : ℤ_[p]) : ℚ_[p]) = x * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation) := by
  rw [← padicUnitsEquivIntProd_apply_snd, padicUnitsEquivIntProd, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.prodCongr_apply, coe_unitFiltrationZeroPadicEquiv_apply,
    coe_unitsEquivIntProd_apply_snd]
  simp

/-- On nonzero `p`-adic numbers, the unit part `TauCeti.padicUnitPart` is the total unit part
`Padic.unitPart`. -/
theorem coe_padicUnitPart_eq_unitPart (x : ℚ_[p]ˣ) :
    ((padicUnitPart p x : ℤ_[p]ˣ) : ℤ_[p]) = Padic.unitPart (x : ℚ_[p]) :=
  PadicInt.ext ((coe_padicUnitPart_apply x).trans (Padic.coe_unitPart _).symm)

/-- **Every nonzero `p`-adic number is `p ^ v(x)` times its unit part.** -/
theorem coe_eq_zpow_valuation_mul_padicUnitPart (x : ℚ_[p]ˣ) :
    (x : ℚ_[p]) = (p : ℚ_[p]) ^ (x : ℚ_[p]).valuation * (padicUnitPart p x : ℤ_[p]) := by
  rw [coe_padicUnitPart_apply, ← Padic.coe_unitPart]
  exact Padic.eq_zpow_valuation_mul_unitPart _

variable (p) in
/-- Every `x : ℚ_[p]ˣ` factors as `p ^ v_p(x) * u` with `u = padicUnitPart p x`. -/
theorem eq_padicPrimeUnit_zpow_mul_padicUnitPart (x : ℚ_[p]ˣ) :
    x = padicPrimeUnit p ^ (x : ℚ_[p]).valuation *
      padicIntUnitsInclusion p (padicUnitPart p x) :=
  Units.ext <| by simpa using coe_eq_zpow_valuation_mul_padicUnitPart x

/-- **The unit part of `p ^ k u` is `u`.** In particular `x|x|` sends `p` to `1` and is the
identity on `ℤ_pˣ`. -/
theorem padicUnitPart_apply_of_eq {x : ℚ_[p]ˣ} {k : ℤ} {u : ℤ_[p]ˣ}
    (hx : (x : ℚ_[p]) = (p : ℚ_[p]) ^ k * (u : ℤ_[p])) : padicUnitPart p x = u :=
  (padicUnitsEquivIntProd_apply_snd x).symm.trans <|
    congrArg Prod.snd (padicUnitsEquivIntProd_eq_of_decomposition p x k u hx)

/-- `x|x|` sends `p` to `1`. -/
@[simp]
theorem padicUnitPart_padicPrimeUnit : padicUnitPart p (padicPrimeUnit p) = 1 :=
  (padicUnitsEquivIntProd_apply_snd (padicPrimeUnit p)).symm.trans
    (congrArg Prod.snd (padicUnitsEquivIntProd_padicPrimeUnit p))

/-- `x|x|` is the identity on `ℤ_pˣ`. -/
@[simp]
theorem padicUnitPart_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    padicUnitPart p (padicIntUnitsInclusion p u) = u :=
  (padicUnitsEquivIntProd_apply_snd (padicIntUnitsInclusion p u)).symm.trans
    (congrArg Prod.snd (padicUnitsEquivIntProd_padicIntUnitsInclusion p u))

variable (p) in
/-- `x|x| ∘ incl` is the identity on `ℤ_pˣ`. -/
@[simp]
theorem padicUnitPart_comp_padicIntUnitsInclusion :
    (padicUnitPart p).comp (padicIntUnitsInclusion p) = ContinuousMonoidHom.id ℤ_[p]ˣ :=
  ContinuousMonoidHom.ext padicUnitPart_padicIntUnitsInclusion

variable (p) in
/-- The unit part of `p ^ n * u` (`n : ℤ`, `u ∈ ℤ_pˣ`) is `u`. -/
theorem padicUnitPart_padicPrimeUnit_zpow_mul (n : ℤ) (u : ℤ_[p]ˣ) :
    padicUnitPart p (padicPrimeUnit p ^ n * padicIntUnitsInclusion p u) = u := by
  simp

/-- **Homomorphisms out of `ℚ_pˣ`.** A homomorphism from `ℚ_pˣ` to a monoid is determined by its
value at `p` and its restriction to `ℤ_pˣ`. -/
theorem padicUnits_hom_ext {M : Type*} [Monoid M] {f g : ℚ_[p]ˣ →* M}
    (hp : f (padicPrimeUnit p) = g (padicPrimeUnit p))
    (hu : ∀ u : ℤ_[p]ˣ, f (padicIntUnitsInclusion p u) = g (padicIntUnitsInclusion p u)) :
    f = g := by
  -- Pass to the units of `M`, where integer powers make sense.
  suffices f.toHomUnits = g.toHomUnits from
    MonoidHom.ext fun x ↦ congrArg Units.val (DFunLike.congr_fun this x)
  ext1 x
  rw [eq_padicPrimeUnit_zpow_mul_padicUnitPart p x, map_mul, map_mul, map_zpow, map_zpow]
  exact congr_arg₂ (· ^ _ * ·) (Units.ext hp) (Units.ext (hu _))

end UnitPart

end TauCeti
