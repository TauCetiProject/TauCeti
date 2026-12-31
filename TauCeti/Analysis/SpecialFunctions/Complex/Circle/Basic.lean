/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The character `e^{2πi·}` of `ℚ/ℤ`

Mathlib's `AddCircle.toCircle` is the character `x ↦ e^{2πi x / T}` of the real circle
`AddCircle (T : ℝ)`. Discriminant forms, finite quadratic modules and character modules take their
values in the rational circle `ℚ/ℤ = AddCircle (1 : ℚ)` instead, and this file names the standard
character of that group,

```text
expCircle : ℚ/ℤ → ℂ,   r mod ℤ ↦ e^{2πi r},
```

as a Mathlib `AddChar`. It is faithful, so composing it with a `ℚ/ℤ`-valued character of a finite
abelian group gives a complex character that is trivial exactly when the original one is; the
orthogonality relation for such characters is the basic input of Gauss sums of finite quadratic
modules.

The file also records a local property of the real exponential `Circle.exp` of Mathlib's unit
circle: small nonzero rotations move every point, so the angular coordinate `t ↦ ω * Circle.exp t`
around `ω` sends punctured neighbourhoods of `0` to punctured neighbourhoods of `ω`.
It also records the kernel of the real Fourier character `Real.fourierChar`, `x ↦ e^{2πi x}`:
the integers.
Finally, real exponents are determined by their one-parameter subgroups of the circle, and so real
linear forms are determined by their exponentials.

## Main declarations

* `TauCeti.expCircle`: the additive character `r mod ℤ ↦ e^{2πi r}` of `AddCircle (1 : ℚ)`.
* `TauCeti.expCircle_coe`: its value on the class of a rational number.
* `TauCeti.expCircle_eq_one_iff` and `TauCeti.expCircle_injective`: it is faithful.
* `TauCeti.expCircle_neg`: its value at `-x` is the complex conjugate of its value at `x`.
* `TauCeti.norm_expCircle`: its values have norm one.
* `TauCeti.expCircleToCircle`: the same character with values in `Circle`. Its value at an element
  killed by `k` is a `k`-th root of unity (`TauCeti.expCircleToCircle_pow_eq_one`).
* `TauCeti.expCircle_one_div_two` and `TauCeti.expCircle_one_div_four`: `e^{2πi/2} = -1` and
  `e^{2πi/4} = i`.
* `TauCeti.isPrimitiveRoot_expCircle`: its value at the class of `1 / n` is a primitive `n`-th
  root of unity; more generally, by `TauCeti.isPrimitiveRoot_expCircle_addOrderOf`, its value at
  a class of additive order `n` is.
* `TauCeti.mem_range_expCircle_iff`: its values are exactly the complex roots of unity.
* `CharacterModule.sum_expCircle`: the orthogonality relation
  `∑ m, e^{2πi χ(m)} = if χ = 0 then #M else 0` for a `ℚ/ℤ`-valued character `χ` of a finite
  abelian group `M`.
* `Circle.tendsto_mul_exp_nhdsNE`: moving a small nonzero angle `t` along the unit circle from `ω`
  leaves `ω`, that is, `t ↦ ω * Circle.exp t` maps punctured neighbourhoods of `0` into punctured
  neighbourhoods of `ω`.
* `Circle.eq_of_forall_exp_mul_eq`: if `Circle.exp (t * a) = Circle.exp (t * b)` for every real
  `t`, then `a = b`; `LinearMap.ext_circleExp` is the resulting extensionality of real linear
  forms.
* `Real.fourierChar_eq_one_iff`: the real Fourier character `x ↦ e^{2πi x}` takes the value `1`
  exactly at the integers; `Real.preimage_fourierChar_one` is the same fact as a preimage.
* `Real.fourierChar_eq_exp_two_pi_I_mul`: the real Fourier character is `t ↦ exp (2πi t)`.

## References

* grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic PBC):
  `Real.fourierChar_eq_one_iff` has the statement of `New.fourierChar_eq_one_iff` in
  `grh/src/Lib/Adelic/Adeles/AdditiveCharacter.lean`; its proof is the one formerly inlined in
  `TauCeti.numberFieldTraceChar_apply_eq_one_iff`.
-/

public section

open Complex ComplexConjugate
open scoped Real

namespace TauCeti

/-- The exponential `r ↦ e^{2πi r}` on `ℚ` has period `1`. -/
private theorem periodic_exp_two_pi_mul_I_ratCast :
    Function.Periodic (fun r : ℚ ↦ exp (2 * π * I * r)) 1 := fun r ↦ by
  simp only [Rat.cast_add, Rat.cast_one, mul_add, mul_one, exp_add, exp_two_pi_mul_I]

/-- **The standard character `e^{2πi·}` of `ℚ/ℤ`.** The class of a rational number `r` is sent to
`e^{2πi r}`; this is well defined because `e^{2πi}` is `1`. It is the analogue for the rational
circle `AddCircle (1 : ℚ)` of Mathlib's `AddCircle.toCircle` on a real circle. -/
noncomputable def expCircle : AddChar (AddCircle (1 : ℚ)) ℂ where
  toFun := periodic_exp_two_pi_mul_I_ratCast.lift
  map_zero_eq_one' := by
    rw [← QuotientAddGroup.mk_zero, Function.Periodic.lift_coe, Rat.cast_zero, mul_zero, exp_zero]
  map_add_eq_mul' x y := by
    induction x using QuotientAddGroup.induction_on with | H r =>
    induction y using QuotientAddGroup.induction_on with | H s =>
    rw [← QuotientAddGroup.mk_add, Function.Periodic.lift_coe, Function.Periodic.lift_coe,
      Function.Periodic.lift_coe, Rat.cast_add, mul_add, exp_add]

/-- The value of `expCircle` on the class of a rational number `r` is `e^{2πi r}`. -/
@[simp]
theorem expCircle_coe (r : ℚ) :
    expCircle (r : AddCircle (1 : ℚ)) = exp (2 * π * I * r) :=
  periodic_exp_two_pi_mul_I_ratCast.lift_coe r

/-- `expCircle` is faithful: its value is `1` only at `0`. -/
@[simp]
theorem expCircle_eq_one_iff {x : AddCircle (1 : ℚ)} : expCircle x = 1 ↔ x = 0 := by
  induction x using QuotientAddGroup.induction_on with | H r =>
  rw [expCircle_coe, exp_eq_one_iff, AddCircle.coe_eq_zero_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hr : ((n : ℚ) : ℂ) = (r : ℂ) := by
      rw [Rat.cast_intCast]
      exact (mul_right_cancel₀ h2πI (by rw [← hn]; ring)).symm
    rw [zsmul_eq_mul, mul_one]
    exact_mod_cast hr
  · rw [← hn, zsmul_eq_mul, mul_one, Rat.cast_intCast]
    ring

/-- `expCircle` is injective. -/
theorem expCircle_injective : Function.Injective expCircle :=
  AddChar.injective_iff.mpr fun _ ↦ expCircle_eq_one_iff.mp

/-- `expCircle` takes values on the unit circle: its value at `-x` is the complex conjugate of its
value at `x`. -/
@[simp]
theorem expCircle_neg (x : AddCircle (1 : ℚ)) : expCircle (-x) = conj (expCircle x) := by
  induction x using QuotientAddGroup.induction_on with | H r =>
  rw [← QuotientAddGroup.mk_neg, expCircle_coe, expCircle_coe, ← exp_conj]
  simp [map_ofNat]

/-- `expCircle` takes values of norm one. -/
@[simp]
theorem norm_expCircle (x : AddCircle (1 : ℚ)) : ‖expCircle x‖ = 1 := by
  induction x using QuotientAddGroup.induction_on with | H r =>
  rw [expCircle_coe, norm_exp]
  simp

/-- `expCircle` as a character with values in the unit circle. -/
noncomputable def expCircleToCircle : AddChar (AddCircle (1 : ℚ)) Circle where
  toFun r := (⟨expCircle r, mem_sphere_zero_iff_norm.2 (norm_expCircle r)⟩ : Submonoid.unitSphere ℂ)
  map_zero_eq_one' := Circle.ext (AddChar.map_zero_eq_one expCircle)
  map_add_eq_mul' a b := Circle.ext (AddChar.map_add_eq_mul expCircle a b)

/-- The complex number under `expCircleToCircle r` is `expCircle r`. -/
@[simp]
theorem coe_expCircleToCircle (r : AddCircle (1 : ℚ)) : (expCircleToCircle r : ℂ) = expCircle r :=
  (rfl)

/-- If `k • r = 0`, then `expCircleToCircle r` is a `k`-th root of unity in the circle. -/
theorem expCircleToCircle_pow_eq_one {k : ℕ} {r : AddCircle (1 : ℚ)} (hr : k • r = 0) :
    expCircleToCircle r ^ k = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, hr, AddChar.map_zero_eq_one]

/-- `e^{2πi/2} = -1`. -/
theorem expCircle_one_div_two : expCircle ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = -1 := by
  rw [expCircle_coe]
  convert exp_pi_mul_I using 2
  push_cast
  ring

/-- `e^{2πi/4} = i`. -/
theorem expCircle_one_div_four : expCircle ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) = I := by
  rw [expCircle_coe]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- `e^{2πi/n}` is a primitive `n`-th root of unity: the value of `expCircle` at the class of
`1 / n` has multiplicative order `n`. -/
theorem isPrimitiveRoot_expCircle (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (expCircle ((1 / n : ℚ) : AddCircle (1 : ℚ))) n := by
  rw [expCircle_coe]
  convert Complex.isPrimitiveRoot_exp n hn using 2
  push_cast
  ring

/-- The value of `expCircle` at a class of additive order `n` is a primitive `n`-th root of
unity. -/
theorem isPrimitiveRoot_expCircle_addOrderOf (x : AddCircle (1 : ℚ)) :
    IsPrimitiveRoot (expCircle x) (addOrderOf x) := by
  induction x using QuotientAddGroup.induction_on with | H r =>
  have h := AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := r)
  rw [Rat.cast_id, mul_one] at h
  rw [expCircle_coe, h]
  exact Complex.isPrimitiveRoot_exp_rat r

/-- **The values of `expCircle` are the roots of unity**: a complex number is a value of
`expCircle` exactly when some positive power of it is `1`. -/
theorem mem_range_expCircle_iff {z : ℂ} : z ∈ Set.range expCircle ↔ ∃ n ≠ 0, z ^ n = 1 := by
  refine ⟨?_, fun ⟨n, hn, hz⟩ ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with | H r =>
    rw [expCircle_coe]
    exact ⟨r.den, r.den_ne_zero, (Complex.isPrimitiveRoot_exp_rat r).pow_eq_one⟩
  · have : NeZero n := ⟨hn⟩
    obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_expCircle n hn).eq_pow_of_pow_eq_one hz
    exact ⟨i • ((1 / n : ℚ) : AddCircle (1 : ℚ)), by rw [AddChar.map_nsmul_eq_pow, hi]⟩

end TauCeti

namespace CharacterModule

open TauCeti

/-- **Orthogonality for a `ℚ/ℤ`-valued character.** Summing `e^{2πi χ(m)}` over a finite abelian
group gives its order when the character `χ` is trivial and `0` otherwise. -/
theorem sum_expCircle {M : Type*} [AddCommGroup M] [Fintype M] (χ : CharacterModule M)
    [Decidable (χ = 0)] :
    ∑ m, expCircle (χ m) = if χ = 0 then (Fintype.card M : ℂ) else 0 := by
  let ψ : AddChar M ℂ := expCircle.compAddMonoidHom χ
  have hψ : ψ = 0 ↔ χ = 0 := by
    rw [AddChar.eq_zero_iff, CharacterModule.ext_iff]
    exact forall_congr' fun _ ↦ expCircle_eq_one_iff
  classical
  calc ∑ m, expCircle (χ m) = ∑ m, ψ m := rfl
    _ = if ψ = 0 then (Fintype.card M : ℂ) else 0 := AddChar.sum_eq_ite ψ
    _ = _ := if_congr hψ rfl rfl

end CharacterModule

namespace Circle

open Filter Topology

/-- **Small nonzero rotations move every point of the circle.** As `t → 0` with `t ≠ 0`, the point
`ω * Circle.exp t` tends to `ω` without being equal to `ω`. -/
theorem tendsto_mul_exp_nhdsNE (ω : Circle) :
    Tendsto (fun t : ℝ => ω * Circle.exp t) (𝓝[≠] 0) (𝓝[≠] ω) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul Circle.exp.continuous).tendsto' 0 ω (by simp))
  · have hpi := Real.pi_pos
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos hpi) hpi),
      self_mem_nhdsWithin] with t ht ht0
    rw [Set.mem_compl_singleton_iff, Ne, mul_eq_left, ← Circle.exp_zero]
    exact fun h => ht0 (Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi) (by linarith)
      (Set.Ioo_subset_Ioc_self ht) ⟨neg_neg_of_pos hpi, hpi.le⟩ h)

/-- **Exponents of one-parameter subgroups of the circle are unique.** If
`Circle.exp (t * a) = Circle.exp (t * b)` for every real `t`, then `a = b`. -/
theorem eq_of_forall_exp_mul_eq {a b : ℝ} (h : ∀ t : ℝ, exp (t * a) = exp (t * b)) : a = b :=
  AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one Real.probChar_ne_one) <|
    DFunLike.ext _ _ fun t ↦ by
      simpa only [AddChar.mulShift_apply, Real.probChar_apply', mul_comm] using h t

end Circle

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Real linear forms are determined by their exponentials.** Two real linear forms `ℓ` and
`ℓ'` with `Circle.exp (ℓ x) = Circle.exp (ℓ' x)` for every `x` are equal. -/
theorem ext_circleExp {ℓ ℓ' : E →ₗ[ℝ] ℝ} (h : ∀ x, Circle.exp (ℓ x) = Circle.exp (ℓ' x)) :
    ℓ = ℓ' :=
  ext fun x ↦ Circle.eq_of_forall_exp_mul_eq fun t ↦ by
    simpa only [map_smul, smul_eq_mul] using h (t • x)

end LinearMap

namespace Real

/-- **The kernel of the real Fourier character**: `e^{2πi x} = 1` exactly when `x` is an
integer. -/
theorem fourierChar_eq_one_iff {x : ℝ} : fourierChar x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [fourierChar_apply', Circle.exp_eq_one]
  refine exists_congr fun n ↦ ?_
  constructor <;> intro h
  · nlinarith [pi_pos]
  · rw [h]; ring

/-- The preimage of `1` under the real Fourier character `x ↦ e^{2πi x}` is `ℤ`. -/
theorem preimage_fourierChar_one :
    (fourierChar : ℝ → Circle) ⁻¹' {1} = Set.range ((↑) : ℤ → ℝ) := by
  ext t
  simp only [Set.mem_preimage, Set.mem_singleton_iff, fourierChar_eq_one_iff, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- The real Fourier character is `𝐞 t = exp (2πi t)`, with the factor `2πi` written first. -/
theorem fourierChar_eq_exp_two_pi_I_mul (t : ℝ) :
    (fourierChar t : ℂ) = Complex.exp (2 * π * Complex.I * t) := by
  rw [fourierChar_apply]
  push_cast
  ring_nf

end Real
