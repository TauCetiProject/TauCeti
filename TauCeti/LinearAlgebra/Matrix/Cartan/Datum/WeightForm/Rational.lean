/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Denominator
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.WeightForm.Basic

/-!
# Weight forms from rational forms, with the least scale

The braiding of the representations of a quantum group is usually described by a symmetric form
`(-, -)` on `X_ℚ`, for the weight lattice `X`, which is invariant under the Weyl group and has
`(αᵢ, αᵢ) = 2dᵢ`. Such a form satisfies `(αᵢ, x) = dᵢ⟨x, hᵢ⟩`. If `L` is the least positive integer
such that `L(-, -)` takes integer values on `X`, then the braiding is defined over any field which
contains an `L`-th root of `q`. This file constructs the corresponding `CartanDatum.WeightForm`,
which consists of `L(-, -)` and `L`.

A form on `X_ℚ` is the same as a `ℤ`-bilinear map `X × X → ℚ`, and we use the latter.

If `X/ℤΦ` is not torsion, the datum does not determine the form, and `L` can depend on the choice.
For the datum of `GL₂`, with `X = ℤ²`, `α = (1, -1)` and `h = (1, -1)`, the form
`(μ₁ - μ₂)(ν₁ - ν₂)/2` and the trace form `μ₁ν₁ + μ₂ν₂` both have `(α, x) = ⟨x, h⟩`. The first has
`L = 2`, and the second has `L = 1`.

## Main definitions

* `TauCeti.CartanDatum.WeightForm.ofRational`: the weight form `(L b, L)`, where `L` is the least
  common denominator `LinearMap.ratFormDenominator b` of the values of `b`.
* `TauCeti.CartanDatum.rankOneWeightForm`: a weight form of a rank-one datum with coroot `h`, from
  the form `(μ, ν) = μ(h)ν(h)/2`.
* `TauCeti.CartanDatum.slTwoWeightForm`: its case for `SL₂`, from the form `(μ, ν) = μν/2`.

## Main results

* `TauCeti.CartanDatum.apply_root_of_reflection_invariant`: an invariant form with
  `b(αᵢ, αᵢ) = 2dᵢ` satisfies `b(αᵢ, x) = dᵢ⟨x, hᵢ⟩`.
* `TauCeti.CartanDatum.WeightForm.ofRational_scale_dvd`: the scale of `ofRational` divides the
  scale `N` of every weight form whose form is `N b`.
* `TauCeti.CartanDatum.slTwoWeightForm_scale`, `TauCeti.CartanDatum.slTwoWeightForm_form`:
  `slTwoWeightForm` has the scale `2` and the integer form `(μ, ν) ↦ μν`.
-/

public section

namespace TauCeti

namespace CartanDatum

open _root_.Module

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

/-- **An invariant form is determined on `ℤΦ × X`.** If a rational form `b` on `X` is invariant
under the simple reflections and `b(αᵢ, αᵢ) = 2dᵢ`, then `b(αᵢ, x) = dᵢ⟨x, hᵢ⟩`. -/
theorem apply_root_of_reflection_invariant {b : X →ₗ[ℤ] X →ₗ[ℤ] ℚ} {i : ι}
    (hinv : ∀ x y, b (D.reflection i x) (D.reflection i y) = b x y)
    (hdiag : b (D.root i) (D.root i) = 2 * D.symmetrizer i) (x : X) :
    b (D.root i) x = D.pairing x (D.simpleTorus i) := by
  have h := hinv (D.root i) x
  simp only [reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    D.pairing_root_coroot_self, hdiag, zsmul_eq_mul, Int.cast_ofNat] at h
  rw [simpleTorus_def, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  linarith

namespace WeightForm

variable (b : X →ₗ[ℤ] X →ₗ[ℤ] ℚ) (hpos : 0 < b.ratFormDenominator) (hsymm : ∀ x y, b x y = b y x)
  (hroot : ∀ i x, b (D.root i) x = D.pairing x (D.simpleTorus i))

private theorem num_cast (x y : X) : (((b.ratFormDenominator * b x y : ℚ).num : ℤ) : ℚ) =
    b.ratFormDenominator * b x y := by
  obtain ⟨z, hz⟩ := b.exists_int_eq_ratFormDenominator_mul x y
  rw [← hz, Rat.num_intCast]

/-- **The weight form of a rational form, with the least scale.** For a symmetric rational form `b`
on `X` with `b(αᵢ, x) = dᵢ⟨x, hᵢ⟩` whose values have a common denominator, this is the weight form
`L b` with scale `L`, for the least `L > 0` such that `L b` takes integer values. If `X` is finitely
generated, the values have a common denominator by `LinearMap.ratFormDenominator_pos`. -/
noncomputable def ofRational : D.WeightForm where
  form := LinearMap.mk₂ ℤ (fun x y => (b.ratFormDenominator * b x y : ℚ).num)
    (fun _ _ _ => by
      rw [← Int.cast_inj (α := ℚ), Int.cast_add, num_cast, num_cast, num_cast]
      simp [mul_add])
    (fun _ _ _ => by
      rw [← Int.cast_inj (α := ℚ), smul_eq_mul, Int.cast_mul, num_cast, num_cast]
      simp [mul_left_comm])
    (fun _ _ _ => by
      rw [← Int.cast_inj (α := ℚ), Int.cast_add, num_cast, num_cast, num_cast]
      simp [mul_add])
    (fun _ _ _ => by
      rw [← Int.cast_inj (α := ℚ), smul_eq_mul, Int.cast_mul, num_cast, num_cast]
      simp [mul_left_comm])
  scale := b.ratFormDenominator
  scale_pos := hpos
  isSymm := ⟨fun x y => by simp [hsymm x y]⟩
  form_root i x := by
    rw [LinearMap.mk₂_apply, ← Int.cast_inj (α := ℚ), num_cast, hroot, Int.cast_mul,
      Int.cast_natCast]

@[simp]
theorem ofRational_scale : (ofRational b hpos hsymm hroot).scale = b.ratFormDenominator := (rfl)

/-- The integer form of `ofRational b` is `L b`. -/
@[simp]
theorem ofRational_form (x y : X) :
    ((ofRational b hpos hsymm hroot).form x y : ℚ) = b.ratFormDenominator * b x y :=
  num_cast b x y

/-- **The scale of `ofRational b` is the least one**: it divides the scale `N` of every weight
form whose form is `N b`. -/
theorem ofRational_scale_dvd (B : D.WeightForm) (hB : ∀ x y, (B.form x y : ℚ) = B.scale * b x y) :
    (ofRational b hpos hsymm hroot).scale ∣ B.scale := by
  rw [ofRational_scale, ← Int.natCast_dvd_natCast, LinearMap.ratFormDenominator_dvd_iff]
  exact fun x y => ⟨B.form x y, by simpa using hB x y⟩

end WeightForm

/-! ### Rank one -/

section RankOne

variable {Y : Type*} [AddCommGroup Y]

/-- The form `(μ, ν) = μ(h)ν(h)/2` on `X = Hom(Y, ℤ)`, the weight lattice of a rank-one datum with
coroot `h`. -/
noncomputable def rankOneForm (h : Y) : Dual ℤ Y →ₗ[ℤ] Dual ℤ Y →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun μ ν => (μ h * ν h : ℚ) / 2) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

@[simp]
theorem rankOneForm_apply (h : Y) (μ ν : Dual ℤ Y) :
    rankOneForm h μ ν = (μ h * ν h : ℚ) / 2 := (rfl)

/-- The least common denominator of the form `(μ, ν) = μ(h)ν(h)/2` divides `2`. -/
theorem ratFormDenominator_rankOneForm_dvd_two (h : Y) :
    (rankOneForm h).ratFormDenominator ∣ 2 := by
  rw [← Int.natCast_dvd_natCast, LinearMap.ratFormDenominator_dvd_iff]
  exact fun μ ν => ⟨μ h * ν h, by rw [rankOneForm_apply]; push_cast; ring⟩

variable [IsReflexive ℤ Y] (α : Dual ℤ Y) (h : Y) (hα : α h = 2)

/-- A weight form of a rank-one datum, from `(μ, ν) = μ(h)ν(h)/2`. The datum need not determine this
form: for `GL₂` it differs from the trace form, and the weight `(1, 1)` is in its radical. -/
noncomputable def rankOneWeightForm : (rankOne α h hα).WeightForm :=
  .ofRational (rankOneForm h)
    (Nat.pos_of_dvd_of_pos (ratFormDenominator_rankOneForm_dvd_two h) two_pos)
    (fun _ _ => by simp [mul_comm]) fun _ _ => by simp [simpleTorus_def, hα]

@[simp]
theorem rankOneWeightForm_scale :
    (rankOneWeightForm α h hα).scale = (rankOneForm h).ratFormDenominator :=
  WeightForm.ofRational_scale ..

/-- The integer form of `rankOneWeightForm` is `(μ, ν) ↦ L μ(h)ν(h)/2`, where `L` is its scale. -/
@[simp]
theorem rankOneWeightForm_form (μ ν : Dual ℤ Y) :
    ((rankOneWeightForm α h hα).form μ ν : ℚ) =
      (rankOneForm h).ratFormDenominator * ((μ h * ν h : ℚ) / 2) := by
  rw [rankOneWeightForm, WeightForm.ofRational_form, rankOneForm_apply]

end RankOne

/-! ### The weight lattice of `SL₂`

A weight `μ : ℤ → ℤ` is identified with the integer `μ(1)`, and the simple root is `2`. -/

/-- The least common denominator of the form `(μ, ν) = μν/2` of `SL₂` is `2`. -/
theorem ratFormDenominator_rankOneForm_one :
    (rankOneForm (1 : ℤ)).ratFormDenominator = 2 := by
  apply Nat.dvd_antisymm (ratFormDenominator_rankOneForm_dvd_two 1)
  obtain ⟨z, hz⟩ := (rankOneForm (1 : ℤ)).exists_int_eq_ratFormDenominator_mul .id .id
  simp only [rankOneForm_apply, LinearMap.id_apply, Int.cast_one, mul_one] at hz
  refine Int.natCast_dvd_natCast.1 ⟨z, ?_⟩
  rw [← Int.cast_inj (α := ℚ), Int.cast_mul, hz]
  push_cast
  ring

/-- A weight form of `SL₂`, from `(μ, ν) = μν/2`. It is the case `h = 1` of `rankOneWeightForm`. -/
noncomputable def slTwoWeightForm : slTwo.WeightForm := rankOneWeightForm _ _ _

/-- The scale of `slTwoWeightForm` is `2`, the least common denominator of `(μ, ν) = μν/2`. -/
@[simp]
theorem slTwoWeightForm_scale : slTwoWeightForm.scale = 2 :=
  (rankOneWeightForm_scale ..).trans ratFormDenominator_rankOneForm_one

/-- The integer form of `slTwoWeightForm` is `(μ, ν) ↦ μν`. -/
@[simp]
theorem slTwoWeightForm_form (μ ν : Dual ℤ ℤ) : slTwoWeightForm.form μ ν = μ 1 * ν 1 := by
  rw [← Int.cast_inj (α := ℚ), slTwoWeightForm, rankOneWeightForm_form,
    ratFormDenominator_rankOneForm_one]
  push_cast
  ring

end CartanDatum

end TauCeti
