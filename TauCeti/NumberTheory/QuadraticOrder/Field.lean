/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li, The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
public import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonsquare quadratic orders

For a nonsquare integer `D ≡ 0, 1 mod 4`, the rational quadratic algebra is a number field.
The subalgebra `ℤ[(D + √D)/2]` constructed in `QuadraticOrder/Basic` is therefore an actual
`GlobalNumberFields.NumberFieldOrder`, of discriminant `D`.

Mathlib characterizes when the integral model
`QuadraticAlgebra ℤ ((D - D²) / 4) D` is the integral closure by the fundamentalness of its
discriminant. A rational change of generator transports that criterion to the concrete order.
Consequently this order is maximal — equivalently, the field discriminant of
`QuadraticAlgebra ℚ D 0` equals `D` (`QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr`) — exactly
when `D` is a fundamental discriminant.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7.
-/

public section

open QuadraticAlgebra

namespace TauCeti.QuadraticOrder

/-- The rational change of generator from the integral model's ambient quadratic algebra to the
square-root model, sending `ω` to `(D + √D) / 2`. -/
noncomputable def equivRationalModel (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    QuadraticAlgebra ℚ (((D - D ^ 2) / 4 : ℤ) : ℚ) (D : ℚ) ≃ₐ[ℚ]
      QuadraticAlgebra ℚ (D : ℚ) 0 :=
  QuadraticAlgebra.changeGeneratorEquiv (D : ℚ) 0 (Units.mk0 (1 / 2 : ℚ) (by norm_num))
    ((D : ℚ) / 2)
    (by
      have hd := parameter_discr D hD
      rw [QuadraticAlgebra.discr_def] at hd
      have hdQ : (D : ℚ) ^ 2 + 4 * (((D - D ^ 2) / 4 : ℤ) : ℚ) = D := by
        exact_mod_cast hd
      norm_num
      linarith)
    (by norm_num; ring)

/-- The rational model equivalence sends its generator to the half-integral generator. -/
@[simp] theorem equivRationalModel_omega (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    equivRationalModel D hD ω = generator D := by
  rw [equivRationalModel, QuadraticAlgebra.changeGeneratorEquiv_apply,
    QuadraticAlgebra.changeGenerator_omega]
  ext <;> simp [Algebra.smul_def]

/-- The inverse rational model equivalence sends the square-root generator to `2 * ω - D`. -/
@[simp] theorem equivRationalModel_symm_omega (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    (equivRationalModel D hD).symm (ω : QuadraticAlgebra ℚ (D : ℚ) 0) =
      (2 : ℚ) • (ω : QuadraticAlgebra ℚ (((D - D ^ 2) / 4 : ℤ) : ℚ) (D : ℚ)) -
        algebraMap ℚ (QuadraticAlgebra ℚ (((D - D ^ 2) / 4 : ℤ) : ℚ) (D : ℚ)) D := by
  apply (equivRationalModel D hD).injective
  rw [(equivRationalModel D hD).apply_symm_apply, map_sub, map_smul,
    equivRationalModel_omega]
  ext <;> simp [Algebra.smul_def]
  ring

/-- The rational model equivalence carries base change of the integral model to its existing
embedding in the square-root model. -/
@[simp] theorem equivRationalModel_algebraMap (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (x : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
    equivRationalModel D hD
        (algebraMap (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)
          (QuadraticAlgebra ℚ (((D - D ^ 2) / 4 : ℤ) : ℚ) (D : ℚ)) x) =
      lift D hD x := by
  rw [lift_apply]
  ext <;> simp [equivRationalModel, Algebra.smul_def]

/-- **The order `ℤ[(D + √D)/2]` is the ring of integers exactly when `D` is fundamental.** The
subalgebra `TauCeti.QuadraticOrder.toSubalgebra D` of the model `ℚ(√D)` is the integral closure
of `ℤ` if and only if `D` is a fundamental discriminant. -/
theorem toSubalgebra_eq_integralClosure_iff (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    toSubalgebra D hD = integralClosure ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) ↔
      Int.IsFundamentalDiscr D := by
  conv_rhs => rw [← parameter_discr D hD]
  rw [← QuadraticAlgebra.Int.isIntegralClosure_iff]
  let e := equivRationalModel D hD
  let eZ : QuadraticAlgebra ℚ (((D - D ^ 2) / 4 : ℤ) : ℚ) (D : ℚ) ≃ₐ[ℤ]
      QuadraticAlgebra ℚ (D : ℚ) 0 := e.restrictScalars ℤ
  constructor
  · intro h
    rw [isIntegralClosure_iff]
    intro x
    rw [← isIntegral_algHom_iff eZ.toAlgHom eZ.injective]
    constructor
    · intro hx
      have hmem : e x ∈ integralClosure ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) := hx
      rw [← h] at hmem
      obtain ⟨m, n, hmn⟩ := (mem_toSubalgebra_iff D hD (e x)).mp hmem
      let y : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D := ⟨m, n⟩
      have hy : lift D hD y = e x := (lift_apply D hD y).trans hmn.symm
      refine ⟨y, e.injective ?_⟩
      simpa only [e, equivRationalModel_algebraMap] using hy
    · rintro ⟨y, rfl⟩
      change IsIntegral ℤ (equivRationalModel D hD (algebraMap
        (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)
        (QuadraticAlgebra ℚ (((D - D ^ 2) / 4 : ℤ) : ℚ) (D : ℚ)) y))
      rw [equivRationalModel_algebraMap]
      have hmem : lift D hD y ∈ toSubalgebra D hD :=
        (mem_toSubalgebra_iff D hD _).mpr ⟨y.re, y.im, lift_apply D hD y⟩
      exact isIntegral D hD ⟨lift D hD y, hmem⟩
  · intro h
    let _ : IsIntegralClosure (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) ℤ
        (QuadraticAlgebra ℚ (((D - D ^ 2) / 4 : ℤ) : ℚ) (D : ℚ)) := h
    ext z
    constructor
    · intro hz
      exact isIntegral D hD ⟨z, hz⟩
    · intro hz
      have hx : IsIntegral ℤ (e.symm z) := hz.map eZ.symm
      obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff
        (A := QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)
        (B := QuadraticAlgebra ℚ (((D - D ^ 2) / 4 : ℤ) : ℚ) (D : ℚ))).mp hx
      have hlift : lift D hD y = z := by
        rw [← equivRationalModel_algebraMap, hy, e.apply_symm_apply]
      rw [mem_toSubalgebra_iff]
      exact ⟨y.re, y.im, hlift.symm.trans (lift_apply D hD y)⟩

/-- The integral quadratic order in the nonsquare number field. -/
noncomputable def numberFieldOrder (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] :
    GlobalNumberFields.NumberFieldOrder (QuadraticAlgebra ℚ (D : ℚ) 0) where
  toSubalgebra := toSubalgebra D hD
  finite := inferInstance
  spans := span_toSubalgebra_eq_top D hD

/-- The field order has the subalgebra constructed in the rational quadratic algebra. -/
@[simp] theorem numberFieldOrder_toSubalgebra (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] : (numberFieldOrder D hD).toSubalgebra = toSubalgebra D hD := (rfl)

/-- The discriminant of the field order is its defining integer. -/
@[simp] theorem numberFieldOrder_discr (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] : (numberFieldOrder D hD).discr = D := by
  rw [← (numberFieldOrder D hD).discr_eq_discr (basis D hD)]
  exact discr_basis D hD

/-- The quadratic field order is maximal exactly when its discriminant is fundamental. -/
@[simp] theorem numberFieldOrder_eq_maximal_iff (D : ℤ)
    (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    numberFieldOrder D hD =
      GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ (D : ℚ) 0) ↔
        Int.IsFundamentalDiscr D := by
  calc
    _ ↔ toSubalgebra D hD = integralClosure ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) :=
      ⟨fun h ↦ by simpa using congrArg GlobalNumberFields.NumberFieldOrder.toSubalgebra h,
        fun h ↦ GlobalNumberFields.NumberFieldOrder.ext (by simpa using h)⟩
    _ ↔ Int.IsFundamentalDiscr D := toSubalgebra_eq_integralClosure_iff D hD

/-- For a nonsquare integer `D`, the field discriminant of `QuadraticAlgebra ℚ D 0` equals `D` if
and only if `D` is a fundamental discriminant. -/
theorem _root_.QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr {D : ℤ} [Fact (¬ IsSquare D)] :
    NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D ↔ Int.IsFundamentalDiscr D := by
  constructor
  · intro h
    have hD : D % 4 = 0 ∨ D % 4 = 1 :=
      h ▸ TauCeti.NumberField.discr_emod_four_eq_zero_or_one (QuadraticAlgebra ℚ (D : ℚ) 0)
    exact (numberFieldOrder_eq_maximal_iff D hD).mp <|
      (numberFieldOrder D hD).discr_eq_discr_iff.mp ((numberFieldOrder_discr D hD).trans h.symm)
  · intro hfund
    have hD := hfund.emod_four_eq_zero_or_one
    exact ((numberFieldOrder D hD).discr_eq_discr_iff.mpr
      ((numberFieldOrder_eq_maximal_iff D hD).mpr hfund)).symm.trans (numberFieldOrder_discr D hD)

end TauCeti.QuadraticOrder
