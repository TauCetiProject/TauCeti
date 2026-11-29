/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import TauCeti.NumberTheory.Padics.PadicIntegers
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
`TauCeti.unitFiltrationZeroEquivIntegerUnits`.

## Main definitions

* `TauCeti.padicIntUnitsInclusion p`: the inclusion `ℤ_pˣ → ℚ_pˣ` as a continuous homomorphism.
* `TauCeti.padicUnitPart p`: the character `x ↦ x |x|` of `ℚ_pˣ` with values in `ℤ_pˣ`.
* `TauCeti.unitFiltrationZeroPadicEquiv`: the topological group isomorphism
  `unitFiltration ℚ_[p] 0 ≃ₜ* ℤ_[p]ˣ`, specializing `TauCeti.unitFiltrationZeroEquivIntegerUnits`.
* `TauCeti.padicUnitsEquivIntProd`: the canonical splitting
  `ℚ_[p]ˣ ≃ₜ* Multiplicative ℤ × ℤ_[p]ˣ`, specializing `TauCeti.unitsEquivIntProd`.

## Main results

* `TauCeti.normalizedValuation_padicIntUnitsInclusion`,
  `TauCeti.padicIntUnitsInclusion_mem_unitFiltration_zero`,
  `TauCeti.padicIntUnitsInclusion_injective`, `TauCeti.range_padicIntUnitsInclusion`,
  `TauCeti.mem_unitFiltration_zero_iff_exists_padicIntUnitsInclusion`: properties of `ℤ_pˣ → ℚ_pˣ`.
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

variable (p : ℕ) [Fact p.Prime]

/-- The inclusion `ℤ_pˣ → ℚ_pˣ` of the units of the `p`-adic integers, as a continuous
homomorphism. -/
def padicIntUnitsInclusion : ℤ_[p]ˣ →ₜ* ℚ_[p]ˣ :=
  ⟨Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom,
    Continuous.units_map _ continuous_subtypeVal⟩

variable {p}

/-- The inclusion `ℤ_pˣ → ℚ_pˣ` is the identity on underlying `p`-adic numbers. -/
@[simp]
theorem coe_padicIntUnitsInclusion_apply (u : ℤ_[p]ˣ) :
    ((padicIntUnitsInclusion p u : ℚ_[p]ˣ) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) :=
  (rfl)

/-- Every unit of `ℤ_[p]` has normalized valuation `1` in `ℚ_[p]`. -/
@[simp]
theorem normalizedValuation_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    normalizedValuation ℚ_[p] (padicIntUnitsInclusion p u) = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [_root_.Padic.toAdd_normalizedValuation_eq_zero_of_coe_eq
      (coe_padicIntUnitsInclusion_apply u), toAdd_one]

/-- Every unit of `ℤ_[p]` lies in the depth-zero unit filtration `U(ℚ_[p], 0)`. -/
theorem padicIntUnitsInclusion_mem_unitFiltration_zero (u : ℤ_[p]ˣ) :
    padicIntUnitsInclusion p u ∈ unitFiltration ℚ_[p] 0 := by
  rw [← ker_normalizedValuation, MonoidHom.mem_ker, normalizedValuation_padicIntUnitsInclusion]

variable (p) in
/-- The inclusion `ℤ_pˣ → ℚ_pˣ` is injective. -/
theorem padicIntUnitsInclusion_injective : Function.Injective (padicIntUnitsInclusion p) :=
  fun _ _ h ↦ Units.ext <| PadicInt.ext <| by
    simpa [coe_padicIntUnitsInclusion_apply] using congrArg Units.val h

/-- Two units of `ℤ_[p]` have the same image in `ℚ_[p]ˣ` exactly when they are equal. -/
@[simp]
theorem padicIntUnitsInclusion_inj {u v : ℤ_[p]ˣ} :
    padicIntUnitsInclusion p u = padicIntUnitsInclusion p v ↔ u = v :=
  (padicIntUnitsInclusion_injective p).eq_iff

variable (p)

/-- Underlying algebraic isomorphism `U(ℚ_[p], 0) ≃* ℤ_[p]ˣ`. -/
private def unitFiltrationZeroPadicMulEquiv : unitFiltration ℚ_[p] 0 ≃* ℤ_[p]ˣ :=
  (unitFiltrationZeroEquivIntegerUnits (K := ℚ_[p])).trans
    (Units.mapEquiv (_root_.Padic.integerRingEquiv p).toMulEquiv)

private theorem unitFiltrationZeroPadicMulEquiv_symm_apply (u : ℤ_[p]ˣ) :
    (unitFiltrationZeroPadicMulEquiv p).symm u =
      ⟨padicIntUnitsInclusion p u, padicIntUnitsInclusion_mem_unitFiltration_zero u⟩ :=
  Subtype.ext <| Units.ext <| by
    rw [unitFiltrationZeroPadicMulEquiv, MulEquiv.symm_trans_apply, Units.mapEquiv_symm,
      coe_unitFiltrationZeroEquivIntegerUnits_symm, Units.coe_mapEquiv,
      coe_padicIntUnitsInclusion_apply]
    exact _root_.Padic.coe_integerRingEquiv_symm_apply p (u : ℤ_[p])

/-- The depth-zero unit filtration `U(ℚ_[p], 0)` is topologically isomorphic to `ℤ_[p]ˣ`,
specializing and refining `TauCeti.unitFiltrationZeroEquivIntegerUnits` along
`Padic.integerRingEquiv`. -/
def unitFiltrationZeroPadicEquiv : unitFiltration ℚ_[p] 0 ≃ₜ* ℤ_[p]ˣ :=
  let e := unitFiltrationZeroPadicMulEquiv p
  have hinv : Continuous e.symm :=
    ((padicIntUnitsInclusion p).continuous.subtype_mk _).congr fun u ↦
      (unitFiltrationZeroPadicMulEquiv_symm_apply p u).symm
  ContinuousMulEquiv.mk e (hinv.continuous_symm_of_equiv_compact_to_t2 (f := e.symm.toEquiv)) hinv

/-- `unitFiltrationZeroPadicEquiv p` preserves the underlying `p`-adic number. -/
@[simp]
theorem coe_unitFiltrationZeroPadicEquiv_apply (u : unitFiltration ℚ_[p] 0) :
    ((unitFiltrationZeroPadicEquiv p u : ℤ_[p]) : ℚ_[p]) = ((u : ℚ_[p]ˣ) : ℚ_[p]) := by
  change (((unitFiltrationZeroPadicMulEquiv p u : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = _
  rw [unitFiltrationZeroPadicMulEquiv, MulEquiv.trans_apply, Units.coe_mapEquiv]
  exact (_root_.Padic.coe_integerRingEquiv_apply p _).trans
    (coe_unitFiltrationZeroEquivIntegerUnits u)

/-- The inverse of `unitFiltrationZeroPadicEquiv p` is `padicIntUnitsInclusion p` into
`U(ℚ_[p], 0)`. -/
@[simp]
theorem coe_unitFiltrationZeroPadicEquiv_symm_apply (u : ℤ_[p]ˣ) :
    ((unitFiltrationZeroPadicEquiv p).symm u : ℚ_[p]ˣ) = padicIntUnitsInclusion p u :=
  congrArg Subtype.val (unitFiltrationZeroPadicMulEquiv_symm_apply p u)

/-- The range of `padicIntUnitsInclusion p` is the depth-zero unit filtration `U(ℚ_[p], 0)`. -/
theorem range_padicIntUnitsInclusion :
    (padicIntUnitsInclusion p : ℤ_[p]ˣ →* ℚ_[p]ˣ).range = unitFiltration ℚ_[p] 0 := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨unitFiltrationZeroPadicEquiv p ⟨x, hx⟩, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    exact padicIntUnitsInclusion_mem_unitFiltration_zero u
  · have h := congrArg Subtype.val
      ((unitFiltrationZeroPadicEquiv p).symm_apply_apply ⟨x, hx⟩)
    rwa [coe_unitFiltrationZeroPadicEquiv_symm_apply] at h

variable {p} in
/-- An element of `ℚ_[p]ˣ` lies in the depth-zero unit filtration `U(ℚ_[p], 0)` exactly when it
lies in the image of `padicIntUnitsInclusion p`. -/
theorem mem_unitFiltration_zero_iff_exists_padicIntUnitsInclusion {x : ℚ_[p]ˣ} :
    x ∈ unitFiltration ℚ_[p] 0 ↔ ∃ u : ℤ_[p]ˣ, padicIntUnitsInclusion p u = x := by
  rw [← range_padicIntUnitsInclusion p, MonoidHom.mem_range]
  rfl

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
    (hx : (x : ℚ_[p]) = (p : ℚ_[p]) ^ k * (u : ℤ_[p])) : padicUnitPart p x = u := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hv : (x : ℚ_[p]).valuation = k := _root_.Padic.valuation_eq_of_coe_eq_zpow_mul hx
  refine Units.ext <| PadicInt.ext ?_
  rw [coe_padicUnitPart_apply, hv, hx, zpow_neg]
  field_simp

/-- `x|x|` sends `p` to `1`. -/
@[simp]
theorem padicUnitPart_padicPrimeUnit : padicUnitPart p (padicPrimeUnit p) = 1 :=
  padicUnitPart_apply_of_eq (k := 1) (by simp)

/-- `x|x|` is the identity on `ℤ_pˣ`. -/
@[simp]
theorem padicUnitPart_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    padicUnitPart p (padicIntUnitsInclusion p u) = u :=
  padicUnitPart_apply_of_eq (k := 0) (by simp)

variable (p) in
/-- `x|x| ∘ incl` is the identity on `ℤ_pˣ`. -/
@[simp]
theorem padicUnitPart_comp_padicIntUnitsInclusion :
    (padicUnitPart p).comp (padicIntUnitsInclusion p) = ContinuousMonoidHom.id ℤ_[p]ˣ :=
  ContinuousMonoidHom.ext padicUnitPart_padicIntUnitsInclusion

/-- The `p`-adic valuation of `(p : ℚ_[p]) ^ n * u` (`n : ℤ`, `u ∈ ℤ_pˣ`) is `n`. -/
@[simp]
theorem valuation_p_zpow_mul_units (n : ℤ) (u : ℤ_[p]ˣ) :
    ((p : ℚ_[p]) ^ n * ((u : ℤ_[p]) : ℚ_[p])).valuation = n :=
  (_root_.Padic.valuation_p_zpow_mul (p := p) n (PadicInt.coe_ne_zero.2 u.ne_zero)).trans <| by
    rw [PadicInt.valuation_coe, PadicInt.valuation_eq_zero_of_isUnit u.isUnit, Nat.cast_zero,
      add_zero]

variable (p) in
/-- The `p`-adic valuation of `p ^ n * u` (`n : ℤ`, `u ∈ ℤ_pˣ`) is `n`. -/
theorem valuation_padicPrimeUnit_zpow_mul (n : ℤ) (u : ℤ_[p]ˣ) :
    ((padicPrimeUnit p ^ n * padicIntUnitsInclusion p u : ℚ_[p]ˣ) : ℚ_[p]).valuation = n := by
  simp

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

section SplittingLemmas

variable (p : ℕ) [Fact p.Prime]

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

/-- `padicUnitsEquivIntProd p` sends a unit `u ∈ ℤ_[p]ˣ` to `(.ofAdd 0, u)`. -/
@[simp]
theorem padicUnitsEquivIntProd_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    padicUnitsEquivIntProd p (padicIntUnitsInclusion p u) = (1, u) := by
  rw [← (padicUnitsEquivIntProd p).apply_symm_apply (1, u)]
  simp

end SplittingLemmas

end TauCeti
