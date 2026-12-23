/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.Data.Rat.Defs
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.WeightForm

/-!
# Weight forms from rational forms, with the least scale

The braiding of the representations of a quantum group is usually described by a symmetric form
`(-, -)` on `X_ℚ`, for the weight lattice `X`, which is invariant under the Weyl group and has
`(αᵢ, αᵢ) = 2dᵢ`. Such a form satisfies `(αᵢ, x) = dᵢ⟨x, hᵢ⟩`. If `L` is the least positive integer
such that `L(-, -)` takes integer values on `X`, then the braiding is defined over any field which
contains an `L`-th root of `q`. This file constructs the corresponding `CartanDatum.WeightForm`,
which consists of `L(-, -)` and `L`.

A form on `X_ℚ` is the same as a `ℤ`-bilinear map `X × X → ℚ`, and we use the latter.

## Main definitions

* `TauCeti.CartanDatum.slTwo`: the Cartan datum of `SL₂`.
* `TauCeti.ratFormDenominator b`: the least common denominator `L` of the values of `b`.
* `TauCeti.CartanDatum.WeightForm.ofRational`: the weight form `(L b, L)`.

## Main results

* `TauCeti.ratFormDenominator_dvd_iff`: `L ∣ n` if and only if `n b` takes integer values.
* `TauCeti.CartanDatum.apply_root_of_reflection_invariant`: an invariant form with
  `b(αᵢ, αᵢ) = 2dᵢ` satisfies `b(αᵢ, x) = dᵢ⟨x, hᵢ⟩`.
* `TauCeti.CartanDatum.WeightForm.ofRational_scale_dvd`: the scale of `ofRational` divides the
  scale `N` of every weight form whose form is `N b`.
* `TauCeti.CartanDatum.rankOneWeightForm_scale`: `L = 2` for `SL₂`, where `(μ, ν) = μν/2`.
-/

public section

namespace TauCeti

section Denominator

variable {X : Type*} [AddCommGroup X] (b : X →ₗ[ℤ] X →ₗ[ℤ] ℚ)

/-- The integers `n` such that `n b` takes integer values. -/
private def denominatorIdeal : Ideal ℤ where
  carrier := {n | ∀ x y, ∃ z : ℤ, (z : ℚ) = n * b x y}
  zero_mem' x y := ⟨0, by simp⟩
  add_mem' {m n} hm hn x y := by
    obtain ⟨z, hz⟩ := hm x y
    obtain ⟨w, hw⟩ := hn x y
    exact ⟨z + w, by push_cast; rw [hz, hw, add_mul]⟩
  smul_mem' c n hn x y := by
    obtain ⟨z, hz⟩ := hn x y
    exact ⟨c * z, by push_cast; rw [hz, smul_eq_mul]; push_cast; ring⟩

/-- The least common denominator of the values of a rational form on `X`. It is `0` if the values
have no common denominator. -/
noncomputable def ratFormDenominator : ℕ :=
  (Submodule.IsPrincipal.generator (denominatorIdeal b)).natAbs

/-- The common denominators of the values of `b` are the multiples of `ratFormDenominator b`. -/
theorem ratFormDenominator_dvd_iff {n : ℤ} :
    (ratFormDenominator b : ℤ) ∣ n ↔ ∀ x y, ∃ z : ℤ, (z : ℚ) = n * b x y := by
  rw [ratFormDenominator, Int.natAbs_dvd, ← Submodule.IsPrincipal.mem_iff_generator_dvd]
  rfl

/-- `L b` takes integer values. -/
theorem exists_int_eq_ratFormDenominator_mul (x y : X) :
    ∃ z : ℤ, (z : ℚ) = ratFormDenominator b * b x y := by
  simpa using (ratFormDenominator_dvd_iff b).1 dvd_rfl x y

/-- On a finitely generated lattice the values of a form have a common denominator. -/
theorem ratFormDenominator_pos [Module.Finite ℤ X] : 0 < ratFormDenominator b := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := X)
  let n : ℕ := ∏ p ∈ s ×ˢ s, (b p.1 p.2).den
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => (b p.1 p.2).den_ne_zero
  refine Nat.pos_of_ne_zero fun h0 => hn ?_
  suffices h : (ratFormDenominator b : ℤ) ∣ n by simpa [h0] using h
  rw [ratFormDenominator_dvd_iff]
  have hx (x : X) : x ∈ Submodule.span ℤ (s : Set X) := hs ▸ Submodule.mem_top
  intro x y
  induction hx x, hx y using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨c, hc⟩ : (b x y).den ∣ n :=
      Finset.dvd_prod_of_mem (fun p : X × X => (b p.1 p.2).den) (Finset.mk_mem_product hx hy)
    refine ⟨c * (b x y).num, ?_⟩
    rw [Int.cast_natCast, hc, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
    push_cast
    ring
  | zero_left y _ => exact ⟨0, by simp⟩
  | zero_right x _ => exact ⟨0, by simp⟩
  | add_left x y z _ _ _ h h' =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨w, hw⟩ := h'
    exact ⟨u + w, by rw [Int.cast_add, hu, hw, map_add, LinearMap.add_apply, mul_add]⟩
  | add_right x y z _ _ _ h h' =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨w, hw⟩ := h'
    exact ⟨u + w, by rw [Int.cast_add, hu, hw, map_add, mul_add]⟩
  | smul_left r x y _ _ h =>
    obtain ⟨u, hu⟩ := h
    exact ⟨r * u, by rw [Int.cast_mul, hu, map_smul, LinearMap.smul_apply, zsmul_eq_mul]; ring⟩
  | smul_right r x y _ _ h =>
    obtain ⟨u, hu⟩ := h
    exact ⟨r * u, by rw [Int.cast_mul, hu, map_smul, zsmul_eq_mul]; ring⟩

end Denominator

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

/-- **An invariant form is determined on `ℤΦ × X`.** If a rational form `b` on `X` is invariant
under the simple reflections and `b(αᵢ, αᵢ) = 2dᵢ`, then `b(αᵢ, x) = dᵢ⟨x, hᵢ⟩`. -/
theorem apply_root_of_reflection_invariant {b : X →ₗ[ℤ] X →ₗ[ℤ] ℚ} {i : ι}
    (hinv : ∀ x y, b (D.reflection i x) (D.reflection i y) = b x y)
    (hdiag : b (D.root i) (D.root i) = 2 * D.symmetrizer i) (x : X) :
    b (D.root i) x = D.pairing x (D.simpleTorus i) := by
  have h := hinv (D.root i) x
  rw [reflection_apply, reflection_apply, D.pairing_root_coroot_self, map_sub, map_sub, map_smul,
    map_smul, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hdiag] at h
  simp only [zsmul_eq_mul, Int.cast_ofNat] at h
  rw [simpleTorus_def, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  linarith

namespace WeightForm

variable [Module.Finite ℤ X] (b : X →ₗ[ℤ] X →ₗ[ℤ] ℚ) (hsymm : ∀ x y, b x y = b y x)
  (hroot : ∀ i x, b (D.root i) x = D.pairing x (D.simpleTorus i))

omit [Module.Finite ℤ X] in
private theorem num_cast (x y : X) : (((ratFormDenominator b * b x y : ℚ).num : ℤ) : ℚ) =
    ratFormDenominator b * b x y := by
  obtain ⟨z, hz⟩ := exists_int_eq_ratFormDenominator_mul b x y
  rw [← hz, Rat.num_intCast]

/-- **The weight form of a rational form.** For a symmetric rational form `b` on `X` with
`b(αᵢ, x) = dᵢ⟨x, hᵢ⟩`, this is the weight form `L b` with scale `L`, for the least `L > 0` such
that `L b` takes integer values. -/
noncomputable def ofRational : D.WeightForm where
  form := LinearMap.mk₂ ℤ (fun x y => (ratFormDenominator b * b x y : ℚ).num)
    (fun x x' y => by
      rw [← Int.cast_inj (α := ℚ), Int.cast_add, num_cast, num_cast, num_cast, map_add,
        LinearMap.add_apply, mul_add])
    (fun c x y => by
      rw [← Int.cast_inj (α := ℚ), smul_eq_mul, Int.cast_mul, num_cast, num_cast, map_smul,
        LinearMap.smul_apply, zsmul_eq_mul, mul_left_comm])
    (fun x y y' => by
      rw [← Int.cast_inj (α := ℚ), Int.cast_add, num_cast, num_cast, num_cast, map_add, mul_add])
    (fun c x y => by
      rw [← Int.cast_inj (α := ℚ), smul_eq_mul, Int.cast_mul, num_cast, num_cast, map_smul,
        zsmul_eq_mul, mul_left_comm])
  scale := ratFormDenominator b
  scale_pos := ratFormDenominator_pos b
  isSymm := ⟨fun x y => by simp [hsymm x y]⟩
  form_root i x := by
    rw [LinearMap.mk₂_apply, ← Int.cast_inj (α := ℚ), num_cast, hroot]
    push_cast
    rfl

@[simp]
theorem ofRational_scale : (ofRational b hsymm hroot).scale = ratFormDenominator b := (rfl)

/-- The integer form of `ofRational b` is `L b`. -/
@[simp]
theorem ofRational_form (x y : X) :
    ((ofRational b hsymm hroot).form x y : ℚ) = ratFormDenominator b * b x y :=
  num_cast b x y

/-- **The scale of `ofRational b` is the least one**: it divides the scale `N` of every weight
form whose form is `N b`. -/
theorem ofRational_scale_dvd (B : D.WeightForm) (hB : ∀ x y, (B.form x y : ℚ) = B.scale * b x y) :
    (ofRational b hsymm hroot).scale ∣ B.scale := by
  rw [ofRational_scale, ← Int.natCast_dvd_natCast, ratFormDenominator_dvd_iff]
  exact fun x y => ⟨B.form x y, by simpa using hB x y⟩

end WeightForm

/-! ### The weight lattice of `SL₂` -/

/-- The Cartan datum of `SL₂`: `X = Hom(ℤ, ℤ)`, `Y = ℤ`, the coroot is `1` and the simple root is
twice the generator of `X`. -/
abbrev slTwo : CartanDatum Unit (Module.Dual ℤ ℤ) ℤ :=
  rankOne ((2 : ℤ) • LinearMap.id) 1 (by simp)

/-- The invariant form `(μ, ν) = μν/2` on the weight lattice of `SL₂`. A weight `μ : ℤ → ℤ` is
identified with the integer `μ(1)`, and the simple root is `2`. -/
noncomputable def rankOneForm : Module.Dual ℤ ℤ →ₗ[ℤ] Module.Dual ℤ ℤ →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun μ ν => (μ 1 * ν 1 : ℚ) / 2) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

@[simp]
theorem rankOneForm_apply (μ ν : Module.Dual ℤ ℤ) : rankOneForm μ ν = (μ 1 * ν 1 : ℚ) / 2 := (rfl)

/-- The least common denominator of the form of `SL₂` is `2`. -/
theorem ratFormDenominator_rankOneForm : ratFormDenominator rankOneForm = 2 := by
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd_natCast, ratFormDenominator_dvd_iff]
    exact fun μ ν => ⟨μ 1 * ν 1, by rw [rankOneForm_apply]; push_cast; ring⟩
  · obtain ⟨z, hz⟩ := exists_int_eq_ratFormDenominator_mul rankOneForm LinearMap.id LinearMap.id
    simp only [rankOneForm_apply, LinearMap.id_apply, Int.cast_one, mul_one] at hz
    refine Int.natCast_dvd_natCast.1 ⟨z, ?_⟩
    rw [← Int.cast_inj (α := ℚ), Int.cast_mul, hz]
    push_cast
    ring

/-- The weight form of `SL₂`, from `(μ, ν) = μν/2`. -/
noncomputable def rankOneWeightForm : slTwo.WeightForm :=
  .ofRational rankOneForm (fun _ _ => by simp [mul_comm]) fun _ _ => by
    simp [simpleTorus_def]

/-- For `SL₂` the least scale is `2`. -/
@[simp]
theorem rankOneWeightForm_scale : rankOneWeightForm.scale = 2 := ratFormDenominator_rankOneForm

/-- For `SL₂` the integer form is `(μ, ν) ↦ μν`. -/
@[simp]
theorem rankOneWeightForm_form (μ ν : Module.Dual ℤ ℤ) :
    rankOneWeightForm.form μ ν = μ 1 * ν 1 := by
  rw [← Int.cast_inj (α := ℚ), rankOneWeightForm, WeightForm.ofRational_form,
    ratFormDenominator_rankOneForm, rankOneForm_apply]
  push_cast
  ring

end CartanDatum

end TauCeti
