/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.NumberTheory.Quaternion.Order.Hurwitz.Basic
public import TauCeti.NumberTheory.Quaternion.Order.Units
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.Algebra.Quaternion.SplittingCriterion
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Qify

/-!
# The unit group of the Hurwitz order

The unit group `O_Hˣ` of the Hurwitz order `O_H ⊂ ℍ[ℚ,-1,-1]` consists of the `24` quaternions

```text
± 1, ± i, ± j, ± k, (± 1 ± i ± j ± k) / 2,
```

the elements `⟨A/2, B/2, C/2, D/2⟩` with `A² + B² + C² + D² = 4`. Every unit has reduced norm `1`,
as the reduced norm of the definite algebra `ℍ[ℚ,-1,-1]` is positive.

Writing a Hurwitz quaternion as `⟨A/2, B/2, C/2, D/2⟩` with integers `A, B, C, D`, the assignment
`⟨A/2, B/2, C/2, D/2⟩ ↦ ⅟2 • ⟨A, B, C, D⟩` is a ring homomorphism `O_H →+* ℍ[R,-1,-1]` for every
commutative ring `R` in which `2` is invertible. It carries the reduced norm to the norm form, so
it maps `O_Hˣ` to the norm-one group `unitary ℍ[R,-1,-1]`. For `R = 𝔽₃` this reduction modulo `3`
is injective on units: a unit `γ ≡ 1` has doubled coordinates `A ≡ 2` and `B ≡ C ≡ D ≡ 0` modulo
`3`, and `A² + B² + C² + D² = 4` leaves only `γ = 1`. Both groups have `24` elements, so
`O_Hˣ ≃* unitary ℍ[𝔽₃,-1,-1]`. Since `-1 = 1² + 1²` in `𝔽₃`, the algebra `ℍ[𝔽₃,-1,-1]` is split,
and its norm-one group is `SL₂(𝔽₃)`; hence `O_Hˣ ≃* SL₂(𝔽₃)`.

## Main definitions

* `TauCeti.QuaternionAlgebra.hurwitzOrderHom R`: the ring homomorphism `O_H →+* ℍ[R,-1,-1]`,
  for `R` a commutative ring with `2` invertible.
* `TauCeti.QuaternionAlgebra.unitsHurwitzOrderHom R`: its restriction
  `O_Hˣ →* unitary ℍ[R,-1,-1]` to units.
* `TauCeti.QuaternionAlgebra.unitsHurwitzOrderMulEquiv`: reduction modulo `3`,
  `O_Hˣ ≃* unitary ℍ[ZMod 3,-1,-1]`.

## Main results

* `TauCeti.QuaternionAlgebra.normOne_hurwitzOrder`: `O_H¹ = O_Hˣ`.
* `TauCeti.QuaternionAlgebra.mem_units_hurwitzOrder_iff`: the units of `O_H` are the quaternions
  `⟨A/2, B/2, C/2, D/2⟩` with `A² + B² + C² + D² = 4`.
* `TauCeti.QuaternionAlgebra.card_units_hurwitzOrder`: `O_Hˣ` has `24` elements.
* `TauCeti.QuaternionAlgebra.normForm_hurwitzOrderHom`: `hurwitzOrderHom` carries the reduced norm
  of `O_H` to the norm form of `ℍ[R,-1,-1]`.
* `TauCeti.QuaternionAlgebra.nonempty_units_hurwitzOrder_mulEquiv_specialLinearGroup`:
  `O_Hˣ ≃* SL₂(𝔽₃)`.

## References

* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288 (2021), Section 11.2, in
  particular Lemma 11.2.1 and the sequence (11.2.3).
-/

public section

open TauCeti.IntegralOrder QuaternionAlgebra

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

/-- The reduced norm of `⟨A/2, B/2, C/2, D/2⟩` is `(A² + B² + C² + D²) / 4`. -/
private theorem normForm_mk_div_two (A B C D : ℤ) :
    normForm (-1 : ℚ) 0 (-1) (⟨A / 2, B / 2, C / 2, D / 2⟩ : ℍ[ℚ,-1,-1]) =
      ((A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 : ℤ) : ℚ) / 4 := by
  rw [normForm_apply_coordinates]
  push_cast
  ring

/-! ### The units of the Hurwitz order -/

/-- **Every unit of the Hurwitz order has reduced norm `1`:** `O_H¹ = O_Hˣ`, since the reduced
norm of the definite algebra `ℍ[ℚ,-1,-1]` is positive. -/
theorem normOne_hurwitzOrder : normOne hurwitzOrder = hurwitzOrder.toSubmonoid.units :=
  isOrder_hurwitzOrder.normOne_eq_units_of_nonneg fun x _ =>
    (posDef_normForm_of_neg (by norm_num) (by norm_num)).nonneg x

/-- A unit of `ℍ[ℚ,-1,-1]` is a unit of the Hurwitz order exactly when it lies in the Hurwitz
order and has reduced norm `1`. -/
theorem mem_units_hurwitzOrder_iff_normForm {γ : ℍ[ℚ,-1,-1]ˣ} :
    γ ∈ hurwitzOrder.toSubmonoid.units ↔
      (γ : ℍ[ℚ,-1,-1]) ∈ hurwitzOrder ∧ normForm (-1 : ℚ) 0 (-1) (γ : ℍ[ℚ,-1,-1]) = 1 := by
  rw [← normOne_hurwitzOrder, isOrder_hurwitzOrder.mem_normOne_iff]

/-- **The units of the Hurwitz order** are the quaternions `⟨A/2, B/2, C/2, D/2⟩` with
`A² + B² + C² + D² = 4`: the eight quaternions `± 1, ± i, ± j, ± k` and the sixteen quaternions
`(± 1 ± i ± j ± k) / 2`. -/
theorem mem_units_hurwitzOrder_iff {γ : ℍ[ℚ,-1,-1]ˣ} :
    γ ∈ hurwitzOrder.toSubmonoid.units ↔
      ∃ A B C D : ℤ, A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = 4 ∧
        (γ : ℍ[ℚ,-1,-1]) = ⟨A / 2, B / 2, C / 2, D / 2⟩ := by
  rw [mem_units_hurwitzOrder_iff_normForm]
  refine ⟨fun ⟨hγ, h₁⟩ => ?_, fun ⟨A, B, C, D, h, hγ⟩ => ?_⟩
  · obtain ⟨A, B, C, D, -, hγ'⟩ := mem_hurwitzOrder_iff_exists_div_two.1 hγ
    refine ⟨A, B, C, D, ?_, hγ'⟩
    rw [hγ', normForm_mk_div_two, div_eq_one_iff_eq four_ne_zero] at h₁
    exact_mod_cast h₁
  · rw [hγ, normForm_mk_div_two, h]
    exact ⟨mem_hurwitzOrder_iff_exists_div_two.2 ⟨A, B, C, D, by rw [h], rfl⟩, by norm_num⟩

/-- **The Hurwitz order has `24` units.** -/
theorem card_units_hurwitzOrder : Nat.card hurwitzOrder.toSubmonoid.units = 24 := by
  -- the doubled coordinates identify `O_Hˣ` with the integer points of the sphere of radius `2`
  let f : hurwitzOrder.toSubmonoid.units → ℤ × ℤ × ℤ × ℤ := fun γ =>
    let x : ℍ[ℚ,-1,-1] := (γ : ℍ[ℚ,-1,-1]ˣ)
    (⌊2 * x.re⌋, ⌊2 * x.imI⌋, ⌊2 * x.imJ⌋, ⌊2 * x.imK⌋)
  have hf {γ : hurwitzOrder.toSubmonoid.units} {A B C D : ℤ}
      (hγ : ((γ : ℍ[ℚ,-1,-1]ˣ) : ℍ[ℚ,-1,-1]) = ⟨A / 2, B / 2, C / 2, D / 2⟩) :
      f γ = (A, B, C, D) := by
    simp [f, hγ, mul_div_cancel₀]
  have hinj : Function.Injective f := by
    intro γ δ h
    obtain ⟨A, B, C, D, -, hγ⟩ := mem_units_hurwitzOrder_iff.1 γ.property
    obtain ⟨A', B', C', D', -, hδ⟩ := mem_units_hurwitzOrder_iff.1 δ.property
    rw [hf hγ, hf hδ] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact Subtype.ext (Units.ext (hγ.trans hδ.symm))
  have hrange : Set.range f =
      {v : ℤ × ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 = 4} := by
    ext ⟨A, B, C, D⟩
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨γ, hγf⟩
      obtain ⟨A', B', C', D', h, hγ⟩ := mem_units_hurwitzOrder_iff.1 γ.property
      rw [hf hγ] at hγf
      rw [← hγf]
      exact h
    · have h4 : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = 4 := h
      have hunit : IsUnit (⟨A / 2, B / 2, C / 2, D / 2⟩ : ℍ[ℚ,-1,-1]) := by
        rw [isUnit_iff_normForm_isUnit, normForm_mk_div_two, h4]
        norm_num
      exact ⟨⟨hunit.unit, mem_units_hurwitzOrder_iff.2 ⟨A, B, C, D, h, rfl⟩⟩, hf rfl⟩
  rw [← Nat.card_range_of_injective hinj, hrange, Set.coe_ofPred]
  -- count the integer points of the sphere inside the box `[-2, 2]⁴`
  have hT : {v : ℤ × ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 = 4} =
      ↑((Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2 ×ˢ
        Finset.Icc (-2 : ℤ) 2).filter
          fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 = 4) := by
    ext ⟨A, B, C, D⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun h => ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩, fun h => h.2⟩ <;>
      nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C, sq_nonneg D]
  rw [← Set.coe_ofPred, hT, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-! ### The homomorphism to `ℍ[R,-1,-1]` -/

section Hom

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The ring homomorphism from the Hurwitz order to `ℍ[R,-1,-1]`, for a commutative ring `R` in
which `2` is invertible: it sends `⟨A/2, B/2, C/2, D/2⟩` to `⅟2 • ⟨A, B, C, D⟩`
(`TauCeti.QuaternionAlgebra.hurwitzOrderHom_apply`). For `R = ZMod n` with `n` odd it is reduction
modulo `n`. -/
noncomputable def hurwitzOrderHom : hurwitzOrder →+* ℍ[R,-1,-1] where
  toFun x := ⟨⅟2 * (⌊2 * (x : ℍ[ℚ,-1,-1]).re⌋ : R), ⅟2 * (⌊2 * (x : ℍ[ℚ,-1,-1]).imI⌋ : R),
    ⅟2 * (⌊2 * (x : ℍ[ℚ,-1,-1]).imJ⌋ : R), ⅟2 * (⌊2 * (x : ℍ[ℚ,-1,-1]).imK⌋ : R)⟩
  map_one' := by
    ext <;> simp
  map_mul' x y := by
    obtain ⟨A, B, C, D, -, hx⟩ := mem_hurwitzOrder_iff_exists_div_two.1 x.property
    obtain ⟨A', B', C', D', -, hy⟩ := mem_hurwitzOrder_iff_exists_div_two.1 y.property
    obtain ⟨E, F, G, H, -, hxy⟩ := mem_hurwitzOrder_iff_exists_div_two.1 (x * y).property
    have h := hxy
    rw [Subalgebra.coe_mul, hx, hy] at h
    -- the doubled coordinates of `x * y` are integer polynomials in those of `x` and `y`
    have hE : 2 * E = A * A' - B * B' - C * C' - D * D' ∧
        2 * F = A * B' + B * A' + C * D' - D * C' ∧ 2 * G = A * C' - B * D' + C * A' + D * B' ∧
        2 * H = A * D' + B * C' - C * B' + D * A' := by
      have h₁ := congrArg QuaternionAlgebra.re h
      have h₂ := congrArg QuaternionAlgebra.imI h
      have h₃ := congrArg QuaternionAlgebra.imJ h
      have h₄ := congrArg QuaternionAlgebra.imK h
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul] at h₁ h₂ h₃ h₄
      refine ⟨?_, ?_, ?_, ?_⟩ <;> qify
      exacts [by linear_combination -4 * h₁, by linear_combination -4 * h₂,
        by linear_combination -4 * h₃, by linear_combination -4 * h₄]
    obtain ⟨hE, hF, hG, hH⟩ := hE
    apply_fun (Int.cast : ℤ → R) at hE hF hG hH
    push_cast at hE hF hG hH
    ext <;> simp [hx, hy, hxy, mul_div_cancel₀]
    · linear_combination (⅟2 * ⅟2 : R) * hE - (⅟2 * E : R) * invOf_mul_self (2 : R)
    · linear_combination (⅟2 * ⅟2 : R) * hF - (⅟2 * F : R) * invOf_mul_self (2 : R)
    · linear_combination (⅟2 * ⅟2 : R) * hG - (⅟2 * G : R) * invOf_mul_self (2 : R)
    · linear_combination (⅟2 * ⅟2 : R) * hH - (⅟2 * H : R) * invOf_mul_self (2 : R)
  map_zero' := by
    ext <;> simp
  map_add' x y := by
    obtain ⟨A, B, C, D, -, hx⟩ := mem_hurwitzOrder_iff_exists_div_two.1 x.property
    obtain ⟨A', B', C', D', -, hy⟩ := mem_hurwitzOrder_iff_exists_div_two.1 y.property
    have hxy : ((x + y : hurwitzOrder) : ℍ[ℚ,-1,-1]) =
        ⟨((A + A' : ℤ) : ℚ) / 2, ((B + B' : ℤ) : ℚ) / 2, ((C + C' : ℤ) : ℚ) / 2,
          ((D + D' : ℤ) : ℚ) / 2⟩ := by
      rw [Subalgebra.coe_add, hx, hy, mk_add_mk]
      ext <;> push_cast <;> ring
    ext <;> simp only [hx, hy, hxy, mul_div_cancel₀ _ (two_ne_zero (α := ℚ)), Int.floor_intCast] <;>
      simp <;> ring

/-- `hurwitzOrderHom` in doubled coordinates: it sends `⟨A/2, B/2, C/2, D/2⟩` to
`⟨⅟2 A, ⅟2 B, ⅟2 C, ⅟2 D⟩`. -/
theorem hurwitzOrderHom_apply {x : hurwitzOrder} {A B C D : ℤ}
    (hx : (x : ℍ[ℚ,-1,-1]) = ⟨A / 2, B / 2, C / 2, D / 2⟩) :
    hurwitzOrderHom R x = ⟨⅟2 * A, ⅟2 * B, ⅟2 * C, ⅟2 * D⟩ := by
  simp [hurwitzOrderHom, hx, mul_div_cancel₀]

/-- **`hurwitzOrderHom` carries the reduced norm to the norm form:** the norm form of the image of
`x ∈ O_H` in `ℍ[R,-1,-1]` is the image of the reduced norm `nrd x ∈ ℤ`. -/
theorem normForm_hurwitzOrderHom (x : hurwitzOrder) :
    normForm (-1 : R) 0 (-1) (hurwitzOrderHom R x) = isOrder_hurwitzOrder.reducedNorm x := by
  obtain ⟨A, B, C, D, -, hx⟩ := mem_hurwitzOrder_iff_exists_div_two.1 x.property
  have h := isOrder_hurwitzOrder.algebraMap_reducedNorm x
  rw [hx, normForm_mk_div_two, eq_intCast] at h
  have hn : ((A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 : ℤ) : R) =
      ((4 * isOrder_hurwitzOrder.reducedNorm x : ℤ) : R) :=
    congrArg Int.cast (Int.cast_injective (α := ℚ) (by push_cast at h ⊢; linear_combination -4 * h))
  push_cast at hn
  rw [hurwitzOrderHom_apply R hx, normForm_apply_coordinates]
  linear_combination (⅟2 * ⅟2 : R) * hn +
    ((⅟2 * 2 + 1) * isOrder_hurwitzOrder.reducedNorm x : R) * invOf_mul_self (2 : R)

/-- The units of the Hurwitz order have reduced norm `1`, as integers. -/
private theorem reducedNorm_units_hurwitzOrder (γ : hurwitzOrder.toSubmonoid.units) :
    isOrder_hurwitzOrder.reducedNorm ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩ = 1 := by
  have h := isOrder_hurwitzOrder.algebraMap_reducedNorm ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩
  rw [eq_intCast] at h
  exact_mod_cast h.trans (mem_units_hurwitzOrder_iff_normForm.1 γ.property).2

/-- The restriction of `hurwitzOrderHom` to units, `O_Hˣ →* unitary ℍ[R,-1,-1]`: the units of the
Hurwitz order have reduced norm `1`, so their images lie in the norm-one group. -/
noncomputable def unitsHurwitzOrderHom :
    hurwitzOrder.toSubmonoid.units →* unitary ℍ[R,-1,-1] where
  toFun γ := ⟨hurwitzOrderHom R ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩, by
    rw [mem_unitary_iff_normForm_eq_one, normForm_hurwitzOrderHom, reducedNorm_units_hurwitzOrder,
      Int.cast_one]⟩
  map_one' := Subtype.ext (map_one (hurwitzOrderHom R))
  map_mul' γ δ := Subtype.ext <|
    (congrArg (hurwitzOrderHom R) (Subtype.ext (by simp))).trans (map_mul _ _ _)

/-- `unitsHurwitzOrderHom` evaluates `hurwitzOrderHom`. -/
@[simp]
theorem coe_unitsHurwitzOrderHom_apply (γ : hurwitzOrder.toSubmonoid.units) :
    (unitsHurwitzOrderHom R γ : ℍ[R,-1,-1]) =
      hurwitzOrderHom R ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩ :=
  (rfl)

end Hom

/-! ### Reduction modulo `3` -/

section ZModThree

/-- `2` is invertible in `ZMod 3`, with inverse `2`. -/
private local instance invertibleTwoZModThree : Invertible (2 : ZMod 3) :=
  ⟨2, by decide, by decide⟩

/-- `ℍ[𝔽₃,-1,-1]` is split, as `-1 = 1² + 1²` in `𝔽₃`. -/
private theorem nonempty_algEquiv_matrix_zmod_three :
    Nonempty (ℍ[ZMod 3,-1,-1] ≃ₐ[ZMod 3] Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  simpa using (nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq (K := ZMod 3) (-1) (-1)).2
    ⟨1, 1, by decide⟩

/-- **Reduction modulo `3` is injective on `O_Hˣ`.** A unit `γ ≡ 1` has doubled coordinates
`A ≡ 2` and `B ≡ C ≡ D ≡ 0` modulo `3`, and `A² + B² + C² + D² = 4` then forces `γ = 1`. -/
private theorem unitsHurwitzOrderHom_zmod_three_injective :
    Function.Injective (unitsHurwitzOrderHom (ZMod 3)) := by
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  obtain ⟨A, B, C, D, hsum, hγA⟩ := mem_units_hurwitzOrder_iff.1 γ.property
  have h := congrArg (fun q : unitary ℍ[ZMod 3,-1,-1] => (q : ℍ[ZMod 3,-1,-1])) hγ
  simp only [coe_unitsHurwitzOrderHom_apply, OneMemClass.coe_one,
    hurwitzOrderHom_apply (ZMod 3) (x := ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩) hγA] at h
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h2 : (⅟2 : ZMod 3) = -1 := by decide
  -- read off the doubled coordinates modulo `3`
  have hA : (3 : ℤ) ∣ A - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 <| by
    have := congrArg QuaternionAlgebra.re h
    simp only [h2, QuaternionAlgebra.re_one] at this ⊢
    push_cast
    linear_combination -this - h3
  have hB : (3 : ℤ) ∣ B := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 <| by
    have := congrArg QuaternionAlgebra.imI h
    simp only [h2, QuaternionAlgebra.imI_one] at this
    linear_combination -this
  have hC : (3 : ℤ) ∣ C := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 <| by
    have := congrArg QuaternionAlgebra.imJ h
    simp only [h2, QuaternionAlgebra.imJ_one] at this
    linear_combination -this
  have hD : (3 : ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 <| by
    have := congrArg QuaternionAlgebra.imK h
    simp only [h2, QuaternionAlgebra.imK_one] at this
    linear_combination -this
  -- the only such point of the sphere `A² + B² + C² + D² = 4` is `(2, 0, 0, 0)`
  have hB₀ : B = 0 := by
    have : B ≤ 2 := by nlinarith [sq_nonneg A, sq_nonneg C, sq_nonneg D]
    have : -2 ≤ B := by nlinarith [sq_nonneg A, sq_nonneg C, sq_nonneg D]
    omega
  have hC₀ : C = 0 := by
    have : C ≤ 2 := by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg D]
    have : -2 ≤ C := by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg D]
    omega
  have hD₀ : D = 0 := by
    have : D ≤ 2 := by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C]
    have : -2 ≤ D := by nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C]
    omega
  subst hB₀ hC₀ hD₀
  have : A ≤ 2 := by nlinarith
  have : -2 ≤ A := by nlinarith
  obtain rfl | rfl : A = -1 ∨ A = 2 := by omega
  · norm_num at hsum
  · exact Subtype.ext (Units.ext (hγA.trans (by ext <;> norm_num)))

/-- **Reduction modulo `3` identifies `O_Hˣ` with the norm-one group of `ℍ[𝔽₃,-1,-1]`.** It is
injective, and both groups have `24` elements. -/
noncomputable def unitsHurwitzOrderMulEquiv :
    hurwitzOrder.toSubmonoid.units ≃* unitary ℍ[ZMod 3,-1,-1] :=
  MulEquiv.ofBijective (unitsHurwitzOrderHom (ZMod 3)) <| by
    obtain ⟨e⟩ := nonempty_algEquiv_matrix_zmod_three
    have hcard : Nat.card (unitary ℍ[ZMod 3,-1,-1]) = 24 := by
      rw [Nat.card_congr (unitaryEquivSpecialLinearOfAlgEquiv e).toEquiv, Matrix.card_SL_field]
      simp [Fin.prod_univ_two, ZMod.card]
    have : Finite (unitary ℍ[ZMod 3,-1,-1]) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
    exact unitsHurwitzOrderHom_zmod_three_injective.bijective_of_nat_card_le
      (by rw [hcard, card_units_hurwitzOrder])

/-- `unitsHurwitzOrderMulEquiv` in doubled coordinates: as `⅟2 = -1` in `𝔽₃`, it sends a unit
`⟨A/2, B/2, C/2, D/2⟩` to `⟨-A, -B, -C, -D⟩`. -/
theorem coe_unitsHurwitzOrderMulEquiv_apply {γ : hurwitzOrder.toSubmonoid.units} {A B C D : ℤ}
    (hγ : ((γ : ℍ[ℚ,-1,-1]ˣ) : ℍ[ℚ,-1,-1]) = ⟨A / 2, B / 2, C / 2, D / 2⟩) :
    (unitsHurwitzOrderMulEquiv γ : ℍ[ZMod 3,-1,-1]) = ⟨-A, -B, -C, -D⟩ := by
  have h2 : (⅟2 : ZMod 3) = -1 := by decide
  rw [unitsHurwitzOrderMulEquiv, MulEquiv.ofBijective_apply, coe_unitsHurwitzOrderHom_apply,
    hurwitzOrderHom_apply (ZMod 3) (x := ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩) hγ, h2]
  ext <;> simp

/-- **The unit group of the Hurwitz order is `SL₂(𝔽₃)`.** The algebra `ℍ[𝔽₃,-1,-1]` is split, as
`-1 = 1² + 1²` in `𝔽₃`, and a splitting identifies its norm-one group with `SL₂(𝔽₃)`; composing
with reduction modulo `3` gives `O_Hˣ ≃* SL₂(𝔽₃)`. -/
theorem nonempty_units_hurwitzOrder_mulEquiv_specialLinearGroup :
    Nonempty (hurwitzOrder.toSubmonoid.units ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  obtain ⟨e⟩ := nonempty_algEquiv_matrix_zmod_three
  exact ⟨unitsHurwitzOrderMulEquiv.trans (unitaryEquivSpecialLinearOfAlgEquiv e)⟩


end ZModThree

end TauCeti.QuaternionAlgebra
