/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsDecomposition.PrincipalPartPow
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.UnitLog
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits

/-!
# The arithmetic coordinate on p-adic units

Put `q = p` at odd primes and `q = 4` at two. The arithmetic generator is `γ = 1 + q`.
It topologically generates `1 + qℤ_p`, so its image determines every continuous homomorphism
from `ℤ_pˣ` to a torsion-free Hausdorff monoid.

The additive coordinate of `γ` in `padicIntUnitsEquivZModUnitsProd` is the unit `log γ / q`.
Dividing the additive coordinate by this unit gives `arithmeticAngularCoordinate`,
the unique continuous homomorphism to the additive group of `ℤ_p` taking `γ` to one.
It sends `u` to `log u / log γ` and has kernel the torsion subgroup. Its inverse on `1 + qℤ_p`
is the binomial character `s ↦ γ ^ s`, the principal factor of `arithmeticUnitsEquiv`'s inverse.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  Remark 3.47, p. 135, for the choice of generator at odd primes. At two we use the
  same change of generator on `1 + 4ℤ₂`.
-/

public section

open Multiplicative NormedSpace

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- The arithmetic generator `1 + p` at odd primes and `5` at two. -/
noncomputable def arithmeticGenerator : ℤ_[p]ˣ :=
  unitsPrincipalMk (padicUnitsDepth_pos p).ne' (v := 1 + (p : ℤ_[p]) ^ padicUnitsDepth p)
    (by rw [add_sub_cancel_left])

@[simp] theorem coe_arithmeticGenerator :
    (arithmeticGenerator p : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ padicUnitsDepth p := by
  rw [arithmeticGenerator, coe_unitsPrincipalMk]

@[simp↓] theorem arithmeticGenerator_mem_unitsPrincipal :
    arithmeticGenerator p ∈ unitsPrincipal p (padicUnitsDepth p) := by
  rw [mem_unitsPrincipal_iff, coe_arithmeticGenerator, add_sub_cancel_left]

/-- The unit logarithm of the arithmetic generator is given by the series at `1 + q`. -/
theorem padicUnitLog_arithmeticGenerator :
    padicUnitLog p (arithmeticGenerator p) = log (1 + (p : ℚ_[p]) ^ padicUnitsDepth p) := by
  simp [padicUnitLog_eq_log (arithmeticGenerator_mem_unitsPrincipal p)]

/-- The logarithm of `γ` has the same norm as `γ - 1 = q`. -/
theorem norm_padicUnitLog_arithmeticGenerator :
    ‖padicUnitLog p (arithmeticGenerator p)‖ = ‖(p : ℚ_[p]) ^ padicUnitsDepth p‖ := by
  rw [norm_padicUnitLog_of_mem (arithmeticGenerator_mem_unitsPrincipal p),
    coe_arithmeticGenerator, add_sub_cancel_left, PadicInt.norm_def, PadicInt.coe_pow,
    PadicInt.coe_natCast]

/-- The logarithm used as the denominator of the arithmetic coordinate is nonzero. -/
theorem padicUnitLog_arithmeticGenerator_ne_zero :
    padicUnitLog p (arithmeticGenerator p) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_padicUnitLog_arithmeticGenerator, norm_ne_zero_iff]
  exact pow_padicUnitsDepth_ne_zero

/-- The coordinate of the arithmetic generator in the exponential chart is a unit. -/
private theorem isUnit_toAdd_padicIntUnitsEquivZModUnitsProd_arithmeticGenerator_snd :
    IsUnit (padicIntUnitsEquivZModUnitsProd p (arithmeticGenerator p)).2.toAdd := by
  have h := norm_padicUnitLog_arithmeticGenerator p
  rw [padicUnitLog_eq_mul_padicIntUnitsEquivZModUnitsProd_snd, norm_mul] at h
  rw [PadicInt.isUnit_iff, PadicInt.norm_def]
  exact (mul_eq_left₀ (norm_ne_zero_iff.mpr pow_padicUnitsDepth_ne_zero)).mp h

/-- The exponent `log γ / q` relating the generators `exp q` and `γ`. -/
noncomputable def arithmeticGeneratorExponent : ℤ_[p]ˣ :=
  (isUnit_toAdd_padicIntUnitsEquivZModUnitsProd_arithmeticGenerator_snd p).unit

/-- The change-of-generator exponent is the additive coordinate of `γ` in
`padicIntUnitsEquivZModUnitsProd`, the chart normalized at `exp q`. -/
theorem coe_arithmeticGeneratorExponent :
    (arithmeticGeneratorExponent p : ℤ_[p]) =
      (padicIntUnitsEquivZModUnitsProd p (arithmeticGenerator p)).2.toAdd := by
  rw [arithmeticGeneratorExponent, IsUnit.unit_spec]

/-- In the field, the change-of-generator exponent is `log γ / q`. -/
theorem coe_coe_arithmeticGeneratorExponent :
    ((arithmeticGeneratorExponent p : ℤ_[p]) : ℚ_[p]) =
      padicUnitLog p (arithmeticGenerator p) / (p : ℚ_[p]) ^ padicUnitsDepth p := by
  rw [coe_arithmeticGeneratorExponent, padicUnitLog_eq_mul_padicIntUnitsEquivZModUnitsProd_snd,
    mul_div_cancel_left₀ _ pow_padicUnitsDepth_ne_zero]

/-- The inverse exponential chart at the change-of-generator exponent recovers `γ`. -/
@[simp] theorem coe_unitsPrincipalLogEquiv_symm_arithmeticGeneratorExponent :
    ((unitsPrincipalLogEquiv p).symm (ofAdd (arithmeticGeneratorExponent p : ℤ_[p])) :
      ℤ_[p]ˣ) = arithmeticGenerator p := by
  have h := padicUnitsPrincipalPartPow_one_apply_of_mem (arithmeticGenerator_mem_unitsPrincipal p)
  rwa [padicUnitsPrincipalPartPow_apply, one_mul, ← coe_arithmeticGeneratorExponent] at h

/-- The powers of `γ = 1 + q` are dense in `1 + qℤ_p` inside the full unit group. -/
theorem topologicalClosure_zpowers_arithmeticGenerator :
    (Subgroup.zpowers (arithmeticGenerator p)).topologicalClosure =
      unitsPrincipal p (padicUnitsDepth p) := by
  simpa only [coe_unitsPrincipalLogEquiv_symm_arithmeticGeneratorExponent] using
    topologicalClosure_zpowers_unitsPrincipalLogEquiv_symm (arithmeticGeneratorExponent p)

/-- As an element of the principal unit subgroup, `γ = 1 + q` topologically generates it. -/
theorem topologicallyGenerates_arithmeticGenerator :
    (Subgroup.closure ({⟨arithmeticGenerator p, arithmeticGenerator_mem_unitsPrincipal p⟩} :
      Set (unitsPrincipal p (padicUnitsDepth p)))).topologicalClosure = ⊤ := by
  apply topologicalClosure_closure_singleton_unitsPrincipal_eq_top (padicUnitsDepth_pos p)
    two_le_padicUnitsDepth
  simpa only [coe_unitsPrincipalLogEquiv_symm_arithmeticGeneratorExponent] using
    unitsPrincipalLogEquiv_symm_notMem_unitsPrincipal_succ (arithmeticGeneratorExponent p)

/-- The topological isomorphism `ℤ_pˣ ≃ₜ* (ℤ/qℤ)ˣ × ℤ_p` sending `u` to `(u mod q, log u / log γ)`
with `γ = 1 + q`. It is `padicIntUnitsEquivZModUnitsProd` with the second coordinate rescaled so
that `γ` goes to `(1, 1)`. -/
noncomputable def arithmeticUnitsEquiv :
    ℤ_[p]ˣ ≃ₜ* (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p] :=
  (padicIntUnitsEquivZModUnitsProd p).trans ((ContinuousMulEquiv.refl _).prodCongr
    (ContinuousAddEquiv.mulLeft (arithmeticGeneratorExponent p)⁻¹).toMultiplicative)

/-- The continuous homomorphism `u ↦ log u / log γ` from `ℤ_pˣ` to the additive group of `ℤ_p`,
normalized to take the value `1` at `γ = 1 + q`. -/
noncomputable def arithmeticAngularCoordinate : ℤ_[p]ˣ →ₜ* Multiplicative ℤ_[p] :=
  (ContinuousMonoidHom.snd _ _).comp (arithmeticUnitsEquiv p).toContinuousMonoidHom

variable {p}

/-- Change of generator from `exp q` to `γ` multiplies the coordinate by `q / log γ`. -/
theorem arithmeticAngularCoordinate_apply (u : ℤ_[p]ˣ) :
    arithmeticAngularCoordinate p u = ofAdd (((arithmeticGeneratorExponent p)⁻¹ : ℤ_[p]ˣ) *
      (padicIntUnitsEquivZModUnitsProd p u).2.toAdd) := by
  simp [arithmeticAngularCoordinate, arithmeticUnitsEquiv]

/-- The arithmetic chart pairs reduction modulo `q` with the normalized coordinate. -/
theorem arithmeticUnitsEquiv_apply (u : ℤ_[p]ˣ) :
    arithmeticUnitsEquiv p u =
      (PadicInt.unitsToZModPow (padicUnitsDepth p) u, arithmeticAngularCoordinate p u) := by
  simp [arithmeticUnitsEquiv, arithmeticAngularCoordinate_apply]

@[simp] theorem arithmeticUnitsEquiv_apply_fst (u : ℤ_[p]ˣ) :
    (arithmeticUnitsEquiv p u).1 = PadicInt.unitsToZModPow (padicUnitsDepth p) u := by
  rw [arithmeticUnitsEquiv_apply]

@[simp] theorem arithmeticUnitsEquiv_apply_snd (u : ℤ_[p]ˣ) :
    (arithmeticUnitsEquiv p u).2 = arithmeticAngularCoordinate p u := by
  rw [arithmeticUnitsEquiv_apply]

@[simp] theorem arithmeticAngularCoordinate_arithmeticGenerator :
    arithmeticAngularCoordinate p (arithmeticGenerator p) = ofAdd 1 := by
  rw [arithmeticAngularCoordinate_apply, ← coe_arithmeticGeneratorExponent, Units.inv_mul]

@[simp]
theorem arithmeticAngularCoordinate_padicUnitsSection (δ : (ZMod (p ^ padicUnitsDepth p))ˣ) :
    arithmeticAngularCoordinate p (padicUnitsSection p δ) = 1 := by
  simp [arithmeticAngularCoordinate_apply]

/-- The change of scale as a quotient of field elements. -/
theorem coe_coe_inv_arithmeticGeneratorExponent :
    (((arithmeticGeneratorExponent p)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) =
      (p : ℚ_[p]) ^ padicUnitsDepth p / padicUnitLog p (arithmeticGenerator p) := by
  rw [← PadicInt.Coe.ringHom_apply, map_units_inv, PadicInt.Coe.ringHom_apply,
    coe_coe_arithmeticGeneratorExponent, inv_div]

/-- The arithmetic coordinate is the ratio of the unit logarithms of `u` and `γ`. -/
theorem coe_toAdd_arithmeticAngularCoordinate (u : ℤ_[p]ˣ) :
    ((arithmeticAngularCoordinate p u).toAdd : ℚ_[p]) =
      padicUnitLog p u / padicUnitLog p (arithmeticGenerator p) := by
  rw [arithmeticAngularCoordinate_apply, toAdd_ofAdd, PadicInt.coe_mul,
    coe_coe_inv_arithmeticGeneratorExponent]
  rw [← mul_div_right_comm, ← padicUnitLog_eq_mul_padicIntUnitsEquivZModUnitsProd_snd]

/-- The arithmetic coordinate vanishes exactly on torsion. -/
@[simp]
theorem arithmeticAngularCoordinate_eq_one_iff {u : ℤ_[p]ˣ} :
    arithmeticAngularCoordinate p u = 1 ↔ IsOfFinOrder u := by
  rw [← toAdd_eq_zero, ← PadicInt.coe_eq_zero, coe_toAdd_arithmeticAngularCoordinate]
  rw [div_eq_zero_iff, or_iff_left (padicUnitLog_arithmeticGenerator_ne_zero p),
    padicUnitLog_eq_zero_iff]

@[simp] theorem arithmeticAngularCoordinate_neg_one : arithmeticAngularCoordinate p (-1) = 1 := by
  rw [arithmeticAngularCoordinate_eq_one_iff, ← padicUnitLog_eq_zero_iff, padicUnitLog_neg_one]

/-- In the arithmetic chart, raising a principal part to `s` scales its coordinate by `s`. -/
@[simp]
theorem arithmeticAngularCoordinate_padicUnitsPrincipalPartPow (s : ℤ_[p]) (u : ℤ_[p]ˣ) :
    arithmeticAngularCoordinate p (padicUnitsPrincipalPartPow p s u) =
      ofAdd (s * (arithmeticAngularCoordinate p u).toAdd) := by
  simp only [arithmeticAngularCoordinate_apply,
    padicIntUnitsEquivZModUnitsProd_padicUnitsPrincipalPartPow, toAdd_ofAdd, mul_left_comm]

/-- The arithmetic chart sends `γ` to the additive generator in the principal factor. -/
@[simp]
theorem arithmeticUnitsEquiv_arithmeticGenerator :
    arithmeticUnitsEquiv p (arithmeticGenerator p) = (1, ofAdd 1) := by
  rw [arithmeticUnitsEquiv_apply, arithmeticAngularCoordinate_arithmeticGenerator,
    unitsToZModPow_eq_one_iff.mpr (arithmeticGenerator_mem_unitsPrincipal p)]

/-- The finite section embeds as the first factor of the arithmetic chart. -/
@[simp]
theorem arithmeticUnitsEquiv_padicUnitsSection (δ : (ZMod (p ^ padicUnitsDepth p))ˣ) :
    arithmeticUnitsEquiv p (padicUnitsSection p δ) = (δ, 1) := by
  simp [arithmeticUnitsEquiv_apply]

/-- A principal power has trivial finite part and its coordinate scales by the exponent. -/
@[simp]
theorem arithmeticUnitsEquiv_padicUnitsPrincipalPartPow (s : ℤ_[p]) (u : ℤ_[p]ˣ) :
    arithmeticUnitsEquiv p (padicUnitsPrincipalPartPow p s u) =
      (1, ofAdd (s * (arithmeticAngularCoordinate p u).toAdd)) := by
  rw [arithmeticUnitsEquiv_apply, arithmeticAngularCoordinate_padicUnitsPrincipalPartPow,
    unitsToZModPow_eq_one_iff.mpr (padicUnitsPrincipalPartPow_mem_unitsPrincipal s u)]

/-- The inverse chart sends `(δ, s)` to the finite section at `δ` times `γ ^ s`. -/
@[simp]
theorem arithmeticUnitsEquiv_symm_apply
    (y : (ZMod (p ^ padicUnitsDepth p))ˣ × Multiplicative ℤ_[p]) :
    (arithmeticUnitsEquiv p).symm y = padicUnitsSection p y.1 *
      padicUnitsPrincipalPartPow p y.2.toAdd (arithmeticGenerator p) := by
  apply (arithmeticUnitsEquiv p).injective
  simp

/-- Raising the arithmetic generator to the coordinate of `u` recovers its principal part. -/
@[simp] theorem padicUnitsPrincipalPartPow_arithmeticAngularCoordinate (u : ℤ_[p]ˣ) :
    padicUnitsPrincipalPartPow p (arithmeticAngularCoordinate p u).toAdd (arithmeticGenerator p) =
      padicUnitsPrincipalPartPow p 1 u := by
  have h := (arithmeticUnitsEquiv p).symm_apply_apply u
  simp only [arithmeticUnitsEquiv_symm_apply, arithmeticUnitsEquiv_apply,
    ← padicUnitsTeichmullerPart_apply] at h
  exact mul_left_cancel
    (h.trans (padicUnitsTeichmullerPart_mul_padicUnitsPrincipalPartPow_one u).symm)

/-- The binomial character `s ↦ (1 + q) ^ s` gives the principal factor of the inverse chart. -/
theorem addChar_of_value_at_one_eq_padicUnitsPrincipalPartPow_arithmeticGenerator (s : ℤ_[p]) :
    PadicInt.addChar_of_value_at_one ((p : ℚ_[p]) ^ padicUnitsDepth p)
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          ((norm_p_pow_lt_amiceRadius_zero one_lt_sub_one_mul_padicUnitsDepth).trans
            (amiceRadius_lt_one 0))) s =
      ((padicUnitsPrincipalPartPow p s (arithmeticGenerator p) : ℤ_[p]) : ℚ_[p]) := by
  simpa only [coe_arithmeticGenerator, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_pow,
    PadicInt.coe_natCast, add_sub_cancel_left] using
    addChar_of_value_at_one_eq_padicUnitsPrincipalPartPow_of_mem
      (arithmeticGenerator_mem_unitsPrincipal p) s

/-- Continuous homomorphisms from the units to a torsion-free Hausdorff monoid are
determined by their value at `γ = 1 + q`. -/
@[ext]
theorem continuousMonoidHom_ext_arithmeticGenerator {A : Type*} [Monoid A]
    [IsMulTorsionFree A] [TopologicalSpace A] [T2Space A] {f g : ℤ_[p]ˣ →ₜ* A}
    (h : f (arithmeticGenerator p) = g (arithmeticGenerator p)) : f = g :=
  continuousMonoidHom_ext_units_padicInt_of_unitsPrincipal_le
    (topologicalClosure_zpowers_arithmeticGenerator p).ge h

/-- A continuous additive coordinate sending `γ` to one is `arithmeticAngularCoordinate`. -/
theorem _root_.ContinuousMonoidHom.eq_arithmeticAngularCoordinate
    (f : ℤ_[p]ˣ →ₜ* Multiplicative ℤ_[p])
    (hf : f (arithmeticGenerator p) = ofAdd 1) : f = arithmeticAngularCoordinate p :=
  continuousMonoidHom_ext_arithmeticGenerator (by simpa using hf)

end TauCeti
