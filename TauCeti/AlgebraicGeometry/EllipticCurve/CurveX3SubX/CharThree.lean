/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
import TauCeti.Algebra.Group.Units.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The curve `y² = x³ - x` in characteristic three

In characteristic three the curve `y² = x³ - x` has `j = 0`, so it is supersingular, and over a
separably closed field of characteristic three it is the only supersingular elliptic curve up to
isomorphism. Its automorphisms are the changes of variables `(u, r, 0, 0)` with `u⁴ = 1` and
`r³ = r`, that is `x = u²x' + r`, `y = u³y'`; over a field, `u` is a fourth root of unity and `r`
lies in the prime field `𝔽₃`. Over an integral domain in which `-1` is a square they form the
dicyclic group of order twelve, `ℤ/3 ⋊ ℤ/4`, which is Mathlib's `QuaternionGroup 3`. Over `𝔽₉`
the curve therefore has exactly twelve automorphisms, the largest automorphism group of an
elliptic curve in characteristic three (Silverman, Appendix A, Proposition 1.2).

## Main results

* `TauCeti.CurveX3SubX.smul_curve_eq_curve_iff_of_char_three` and
  `TauCeti.CurveX3SubX.mem_autGroup_curve_iff_of_char_three`: in characteristic three, a change
  of variables `C` fixes `y² = x³ - x` exactly when `C.u ^ 4 = 1`, `C.r ^ 3 = C.r` and
  `C.s = C.t = 0`, over every commutative ring.
* `TauCeti.CurveX3SubX.autGroupMulEquivQuaternionGroup`: over an integral domain of
  characteristic three containing a square root `ι` of `-1`, the automorphism group of
  `y² = x³ - x` is isomorphic to `QuaternionGroup 3`. The generator `QuaternionGroup.xa 0`
  corresponds to `(ι, 0, 0, 0)`, the automorphism `(x, y) ↦ (-x, -ιy)`, and
  `QuaternionGroup.a 1` to `(-1, 1, 0, 0)`, the automorphism `(x, y) ↦ (x + 1, -y)`.
* `TauCeti.CurveX3SubX.card_autGroup_curve_of_char_three` and
  `TauCeti.CurveX3SubX.card_autGroup_curve_galoisField_three_two`: there are then twelve
  automorphisms, in particular over `𝔽₉`.
* `TauCeti.CurveX3SubX.isElliptic_curve_of_char_three` and
  `TauCeti.CurveX3SubX.j_curve_of_char_three`: in characteristic three the curve is elliptic with
  `j = 0`.
* `TauCeti.CurveX3SubX.isSupersingular_curve_of_char_three`: in characteristic three the curve is
  supersingular.
* `TauCeti.CurveX3SubX.isSupersingular_iff_exists_smul_curve_eq_of_char_three`: over a separably
  closed field of characteristic three, an elliptic curve is supersingular exactly when a change
  of variables carries `y² = x³ - x` to it.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.10 and Appendix A,
  Proposition 1.2.
-/

public section

open WeierstrassCurve

namespace TauCeti.CurveX3SubX

/-! ### Automorphisms over a ring of characteristic three -/

section CommRing

variable {R : Type*} [CommRing R] [CharP R 3]

/-- **The automorphisms of `y² = x³ - x` in characteristic three.** Over a commutative ring of
characteristic three, a change of variables `C = (u, r, s, t)` fixes `y² = x³ - x` exactly when
`u⁴ = 1`, `r³ = r` and `s = t = 0`. Over a field, `r³ = r` says that `r` lies in the prime
field `𝔽₃`. -/
theorem smul_curve_eq_curve_iff_of_char_three {C : VariableChange R} :
    C • curve R = curve R ↔ C.u ^ 4 = 1 ∧ C.r ^ 3 = C.r ∧ C.s = 0 ∧ C.t = 0 := by
  have h3 : (3 : R) = 0 := CharP.ofNat_eq_zero R 3
  rw [WeierstrassCurve.ext_iff]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
  constructor
  · rintro ⟨h₁, -, h₃, h₄, h₆⟩
    -- The coefficient laws, with the unit factor `u⁻ⁿ` cancelled.
    rw [← pow_one ((C.u⁻¹ : Rˣ) : R), Units.inv_pow_mul_eq_iff_eq_pow_mul] at h₁
    rw [Units.inv_pow_mul_eq_iff_eq_pow_mul] at h₃ h₄ h₆
    -- `2 = -1` is a unit, so the laws for `a₁` and `a₃` force `s = t = 0`.
    have hs : C.s = 0 := by linear_combination C.s * h3 - h₁
    have ht : C.t = 0 := by linear_combination C.t * h3 - h₃
    simp only [hs, ht] at h₄ h₆
    refine ⟨Units.val_eq_one.mp ?_, by linear_combination h₆, hs, ht⟩
    rw [Units.val_pow_eq_pow_val]
    linear_combination h₄ - C.r ^ 2 * h3
  · rintro ⟨hu4, hr, hs, ht⟩
    have hu4' : (C.u : R) ^ 4 = 1 := by rw [← Units.val_pow_eq_pow_val, hu4, Units.val_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hs, ht, Units.inv_pow_mul_eq_iff_eq_pow_mul]
    · ring
    · linear_combination C.r * h3
    · ring
    · linear_combination C.r ^ 2 * h3 + hu4'
    · linear_combination hr

/-- **Membership in the automorphism group of `y² = x³ - x` in characteristic three**: `C` is an
automorphism exactly when `C.u ^ 4 = 1`, `C.r ^ 3 = C.r` and `C.s = C.t = 0`. -/
theorem mem_autGroup_curve_iff_of_char_three {C : VariableChange R} :
    C ∈ (curve R).autGroup ↔ C.u ^ 4 = 1 ∧ C.r ^ 3 = C.r ∧ C.s = 0 ∧ C.t = 0 :=
  MulAction.mem_stabilizer_iff.trans smul_curve_eq_curve_iff_of_char_three

end CommRing

/-! ### The dicyclic group of order twelve

A square root `ι` of `-1` gives an isomorphism of the automorphism group with
`QuaternionGroup 3`, the dicyclic group `⟨a, x | a⁶ = 1, x² = a³, x a x⁻¹ = a⁻¹⟩` of order twelve.
It sends `a k` to `((-1) ^ k, k, 0, 0)` and `xa k` to `((-1) ^ k ι, k, 0, 0)`, where `k : ZMod 6`
is reduced modulo two in the sign and modulo three in the translation. -/

section Dicyclic

variable {R : Type*} [CommRing R]

/-- The sign `(-1) ^ k` of `k : ZMod 6`, an additive character because `6` is even. -/
private noncomputable def sign : AddChar (ZMod 6) Rˣ :=
  AddChar.zmodChar 6 (Even.neg_one_pow ⟨3, rfl⟩)

private lemma sign_apply (k : ZMod 6) : (sign k : Rˣ) = (-1) ^ k.val :=
  AddChar.zmodChar_apply _ k

private lemma sign_natCast (n : ℕ) : (sign (n : ZMod 6) : Rˣ) = (-1) ^ n :=
  AddChar.zmodChar_apply' _ n

private lemma sign_sq (k : ZMod 6) : (sign k : Rˣ) ^ 2 = 1 := by
  rw [sign_apply, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma sign_sub (i j : ZMod 6) : (sign (i - j) : Rˣ) = sign i * sign j := by
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, inv_eq_of_mul_eq_one_right (a := sign j)]
  rw [← sq, sign_sq]

/-- The change of variables `(u, r, 0, 0)`, that is `x ↦ u²x + r`, `y ↦ u³y`. -/
private def scaleShift (u : Rˣ) (r : R) : VariableChange R :=
  ⟨u, r, 0, 0⟩

private lemma scaleShift_mul (u v : Rˣ) (r r' : R) :
    scaleShift u r * scaleShift v r' = scaleShift (u * v) (r * (v : R) ^ 2 + r') := by
  ext <;> simp [scaleShift, VariableChange.mul_def]

private lemma val_sq_of_sq {u : Rˣ} {a : Rˣ} (hu : u ^ 2 = a) : (u : R) ^ 2 = a := by
  rw [← Units.val_pow_eq_pow_val, hu]

private lemma pow_four_of_sq {u : Rˣ} (hu : u ^ 2 = 1 ∨ u ^ 2 = -1) : u ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  rcases hu with hu | hu <;> simp [hu]

private lemma sq_sign_mul {ι : Rˣ} (hι : ι ^ 2 = -1) (k : ZMod 6) : (sign k * ι) ^ 2 = -1 := by
  rw [mul_pow, sign_sq, hι, one_mul]

variable [CharP R 3]

/-- The reduction `ℤ/6 → ℤ/3 → R` in characteristic three. -/
private lemma cast_add (i j : ZMod 6) : ((i + j).cast : R) = i.cast + j.cast :=
  ZMod.cast_add (by norm_num : 3 ∣ 6) i j

private lemma cast_sub (i j : ZMod 6) : ((i - j).cast : R) = i.cast - j.cast :=
  ZMod.cast_sub (by norm_num : 3 ∣ 6) i j

private lemma cast_natCast (n : ℕ) : (((n : ZMod 6)).cast : R) = n :=
  ZMod.cast_natCast (by norm_num : 3 ∣ 6) n

private lemma cast_pow_three (k : ZMod 6) : (k.cast : R) ^ 3 = k.cast := by
  have hk : k ^ 3 = k := by revert k; decide
  rw [← ZMod.cast_pow (by norm_num : 3 ∣ 6), hk]

private lemma scaleShift_mem {u : Rˣ} {r : R} (hu : u ^ 4 = 1) (hr : r ^ 3 = r) :
    scaleShift u r ∈ (curve R).autGroup :=
  mem_autGroup_curve_iff_of_char_three.mpr ⟨hu, hr, rfl, rfl⟩

/-- In characteristic three `-1 ≠ 1`, since `2 ≠ 0`. -/
private lemma neg_one_ne_one : (-1 : Rˣ) ≠ 1 := fun h ↦
  haveI : Fact (2 < 3) := ⟨by norm_num⟩
  CharP.neg_one_ne_one R 3 (by simpa using congrArg Units.val h)

/-- Each pair of a sign and an element of `𝔽₃` is attained by some `k : ZMod 6`. -/
private lemma exists_sign_cast {e : Rˣ} {r : R} (he : e = 1 ∨ e = -1)
    (hr : r = 0 ∨ r = 1 ∨ r = -1) : ∃ k : ZMod 6, sign k = e ∧ (k.cast : R) = r := by
  have h3 : (3 : R) = 0 := CharP.ofNat_eq_zero R 3
  have hev (n : ℕ) (hn : Even n) : (-1 : Rˣ) ^ n = 1 := hn.neg_one_pow
  have hodd (n : ℕ) (hn : Odd n) : (-1 : Rˣ) ^ n = -1 := hn.neg_one_pow
  rcases he with rfl | rfl <;> rcases hr with rfl | rfl | rfl
  · exact ⟨(0 : ℕ), by rw [sign_natCast, hev _ (by decide)], by rw [cast_natCast]; simp⟩
  · exact ⟨(4 : ℕ), by rw [sign_natCast, hev _ (by decide)],
      by rw [cast_natCast]; push_cast; linear_combination h3⟩
  · exact ⟨(2 : ℕ), by rw [sign_natCast, hev _ (by decide)],
      by rw [cast_natCast]; push_cast; linear_combination h3⟩
  · exact ⟨(3 : ℕ), by rw [sign_natCast, hodd _ (by decide)],
      by rw [cast_natCast]; push_cast; exact h3⟩
  · exact ⟨(1 : ℕ), by rw [sign_natCast, hodd _ (by decide)], by rw [cast_natCast]; simp⟩
  · exact ⟨(5 : ℕ), by rw [sign_natCast, hodd _ (by decide)],
      by rw [cast_natCast]; push_cast; linear_combination 2 * h3⟩

variable {ι : Rˣ} (hι : ι ^ 2 = -1)
include hι

/-- The map `QuaternionGroup 3 → Aut(y² = x³ - x)` underlying `toAut`. -/
private noncomputable def toAutFun : QuaternionGroup 3 → (curve R).autGroup
  | .a k => ⟨scaleShift (sign k) k.cast, scaleShift_mem (pow_four_of_sq (.inl (sign_sq k)))
      (cast_pow_three k)⟩
  | .xa k => ⟨scaleShift (sign k * ι) k.cast,
      scaleShift_mem (pow_four_of_sq (.inr (sq_sign_mul hι k))) (cast_pow_three k)⟩

/-- The homomorphism `QuaternionGroup 3 →* Aut(y² = x³ - x)` sending `a k` to
`((-1) ^ k, k, 0, 0)` and `xa k` to `((-1) ^ k ι, k, 0, 0)`. -/
private noncomputable def toAut : QuaternionGroup 3 →* (curve R).autGroup where
  toFun := toAutFun hι
  map_one' := by
    rw [QuaternionGroup.one_def]
    ext <;> simp [toAutFun, scaleShift, VariableChange.one_def]
  map_mul' := by
    have h3 : (3 : R) = 0 := CharP.ofNat_eq_zero R 3
    -- Each of the four multiplication rules of `QuaternionGroup 3` is checked on the scaling `u`
    -- and on the translation `r`; the products in the target are `(u, r) (v, r') =
    -- (u v, r v² + r')`, with `v² = 1` for a sign and `v² = -1` for a sign times `ι`.
    rintro (i | i) (j | j) <;> refine Subtype.ext ?_ <;>
      simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
        QuaternionGroup.xa_mul_xa, toAutFun, Subgroup.coe_mul, scaleShift_mul] <;>
      congr 1
    · rw [AddChar.map_add_eq_mul]
    · rw [val_sq_of_sq (sign_sq j), Units.val_one, cast_add]; ring
    · rw [sign_sub]; ac_rfl
    · rw [val_sq_of_sq (sq_sign_mul hι j), cast_sub, Units.val_neg, Units.val_one]; ring
    · rw [AddChar.map_add_eq_mul]; ac_rfl
    · rw [val_sq_of_sq (sign_sq j), Units.val_one, cast_add]; ring
    · rw [sign_sub, AddChar.map_add_eq_mul, sign_natCast, Odd.neg_one_pow (by decide), ← hι, sq]
      ac_rfl
    · rw [val_sq_of_sq (sq_sign_mul hι j), cast_sub, cast_add, cast_natCast, Nat.cast_ofNat, h3,
        Units.val_neg, Units.val_one]
      ring

private lemma toAut_a (k : ZMod 6) :
    (toAut hι (.a k) : VariableChange R) = scaleShift (sign k) k.cast :=
  rfl

private lemma toAut_xa (k : ZMod 6) :
    (toAut hι (.xa k) : VariableChange R) = scaleShift (sign k * ι) k.cast :=
  rfl

private lemma toAut_injective : Function.Injective (toAut hι) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  rintro (k | k) h <;>
    obtain ⟨hu, hr, -, -⟩ := VariableChange.ext_iff.mp (congrArg Subtype.val h) <;>
    simp only [toAut_a, toAut_xa, scaleShift, OneMemClass.coe_one, VariableChange.one_def] at hu hr
  · -- `(-1) ^ k = 1` and `k = 0` in `R` force `k` to be even and divisible by three.
    have h2 : Even k.val :=
      (neg_one_pow_eq_one_iff_even (R := Rˣ) neg_one_ne_one).mp ((sign_apply k).symm.trans hu)
    have h3 : 3 ∣ k.val :=
      (CharP.cast_eq_zero_iff R 3 _).mp (by rw [ZMod.natCast_val]; exact hr)
    have hk : k.val = 0 := by have := ZMod.val_lt k; obtain ⟨m, hm⟩ := h2; omega
    rw [(ZMod.val_eq_zero k).mp hk, QuaternionGroup.one_def]
  · -- `(-1) ^ k ι = 1` would make `-1 = ι² = 1`.
    exact absurd (by rw [← sq_sign_mul hι k, hu, one_pow]) neg_one_ne_one

private lemma toAut_surjective [IsDomain R] : Function.Surjective (toAut hι) := by
  rintro ⟨C, hC⟩
  obtain ⟨hu, hr, hs, ht⟩ := mem_autGroup_curve_iff_of_char_three.mp hC
  -- The translation `r` is a root of `r³ - r = r (r - 1) (r + 1)`.
  have hr' : C.r = 0 ∨ C.r = 1 ∨ C.r = -1 := by
    have : C.r * ((C.r - 1) * (C.r + 1)) = 0 := by linear_combination hr
    rcases mul_eq_zero.mp this with h | h
    · exact .inl h
    rcases mul_eq_zero.mp h with h | h
    · exact .inr (.inl (by linear_combination h))
    · exact .inr (.inr (by linear_combination h))
  have hC' (u : Rˣ) (k : ZMod 6) (hk : (k.cast : R) = C.r) (hCu : u = C.u) :
      scaleShift u k.cast = C :=
    VariableChange.ext hCu hk hs.symm ht.symm
  -- The scaling `u` is a sign, or a sign times `ι`, according as `u² = 1` or `u² = -1 = ι²`.
  have hsq {e : Rˣ} (he : e ^ 2 = 1) : e = 1 ∨ e = -1 :=
    Units.eq_or_eq_neg_of_sq_eq_sq _ 1 (by rw [he, one_pow])
  rcases hsq (e := C.u ^ 2) (by rw [← pow_mul, hu]) with hu2 | hu2
  · obtain ⟨k, hk, hkr⟩ := exists_sign_cast (hsq hu2) hr'
    exact ⟨.a k, Subtype.ext (by rw [toAut_a, hC' _ k hkr hk])⟩
  · have he : (C.u * ι⁻¹) ^ 2 = 1 := by rw [mul_pow, inv_pow, hu2, hι, mul_inv_cancel]
    obtain ⟨k, hk, hkr⟩ := exists_sign_cast (hsq he) hr'
    exact ⟨.xa k, Subtype.ext (by rw [toAut_xa, hC' _ k hkr (by rw [hk, inv_mul_cancel_right])])⟩

variable [IsDomain R]

private lemma toAut_bijective : Function.Bijective (toAut hι) :=
  ⟨toAut_injective hι, toAut_surjective hι⟩

/-- **The automorphism group of `y² = x³ - x` in characteristic three is dicyclic of order
twelve.** Over an integral domain of characteristic three containing a square root `ι` of `-1`,
the automorphism group of `y² = x³ - x` is isomorphic to `QuaternionGroup 3`, the dicyclic group
`ℤ/3 ⋊ ℤ/4`. Its inverse sends `a k` to `((-1) ^ k, k, 0, 0)` and `xa k` to
`((-1) ^ k ι, k, 0, 0)` (`autGroupMulEquivQuaternionGroup_symm_apply_a` and
`autGroupMulEquivQuaternionGroup_symm_apply_xa`). -/
noncomputable def autGroupMulEquivQuaternionGroup : (curve R).autGroup ≃* QuaternionGroup 3 :=
  (MulEquiv.ofBijective (toAut hι) (toAut_bijective hι)).symm

/-- The inverse of `autGroupMulEquivQuaternionGroup` sends `a k` to `((-1) ^ k, k, 0, 0)`. -/
@[simp]
theorem autGroupMulEquivQuaternionGroup_symm_apply_a (k : ZMod (2 * 3)) :
    ((autGroupMulEquivQuaternionGroup hι).symm (.a k) : VariableChange R) =
      ⟨(-1) ^ k.val, k.cast, 0, 0⟩ := by
  rw [autGroupMulEquivQuaternionGroup, MulEquiv.symm_symm, MulEquiv.ofBijective_apply, toAut_a,
    scaleShift, sign_apply]

/-- The inverse of `autGroupMulEquivQuaternionGroup` sends `xa k` to `((-1) ^ k ι, k, 0, 0)`. -/
@[simp]
theorem autGroupMulEquivQuaternionGroup_symm_apply_xa (k : ZMod (2 * 3)) :
    ((autGroupMulEquivQuaternionGroup hι).symm (.xa k) : VariableChange R) =
      ⟨(-1) ^ k.val * ι, k.cast, 0, 0⟩ := by
  rw [autGroupMulEquivQuaternionGroup, MulEquiv.symm_symm, MulEquiv.ofBijective_apply, toAut_xa,
    scaleShift, sign_apply]

omit hι in
/-- Over an integral domain of characteristic three in which `-1` is a square, the curve
`y² = x³ - x` has exactly twelve automorphisms. -/
theorem card_autGroup_curve_of_char_three (h : IsSquare (-1 : R)) :
    Nat.card (curve R).autGroup = 12 := by
  -- A square root `ι` of `-1` is a unit, with inverse `-ι`.
  obtain ⟨ι, hι⟩ := h
  let ι' : Rˣ := ⟨ι, -ι, by rw [mul_neg, ← hι, neg_neg], by rw [neg_mul, ← hι, neg_neg]⟩
  have hι' : ι' ^ 2 = -1 := Units.ext (by simp [ι', sq, hι])
  rw [Nat.card_congr (autGroupMulEquivQuaternionGroup hι').toEquiv, Nat.card_eq_fintype_card,
    QuaternionGroup.card]

end Dicyclic

/-- `𝔽₉` contains a square root of `-1`, since `9 ≡ 1 mod 4`. -/
theorem isSquare_neg_one_galoisField_three_two : IsSquare (-1 : GaloisField 3 2) := by
  let _ := Fintype.ofFinite (GaloisField 3 2)
  refine FiniteField.isSquare_neg_one_iff.mpr ?_
  rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by norm_num)]
  norm_num

/-- **Over `𝔽₉` the curve `y² = x³ - x` has twelve automorphisms**: `𝔽₉` has characteristic three
and contains a square root of `-1`, since `9 ≡ 1 mod 4`. -/
theorem card_autGroup_curve_galoisField_three_two :
    Nat.card (curve (GaloisField 3 2)).autGroup = 12 :=
  card_autGroup_curve_of_char_three isSquare_neg_one_galoisField_three_two

/-! ### Ellipticity and the `j`-invariant -/

section CommRing

variable {R : Type*} [CommRing R] [CharP R 3]

/-- In characteristic three `y² = x³ - x` is elliptic, since its discriminant is
`64 = 1 + 21 · 3 = 1`. -/
instance isElliptic_curve_of_char_three : (curve R).IsElliptic := by
  have h3 : (3 : R) = 0 := CharP.ofNat_eq_zero R 3
  rw [isElliptic_iff, Δ_curve, show (64 : R) = 1 by linear_combination 21 * h3]
  exact isUnit_one

/-- In characteristic three `y² = x³ - x` has `j = 0`, since `b₂ = a₁² + 4a₂ = 0`. -/
@[simp]
theorem j_curve_of_char_three : (curve R).j = 0 :=
  (curve R).j_eq_zero_of_char_three (by simp [b₂])

end CommRing

/-! ### Supersingularity -/

section Field

variable {K : Type*} [Field K] [CharP K 3]

/-- **In characteristic three `y² = x³ - x` is supersingular**: it has no nonzero geometric point
of order three. -/
theorem isSupersingular_curve_of_char_three : (curve K).IsSupersingular 3 :=
  isSupersingular_iff_j_eq_zero_of_char_three.mpr j_curve_of_char_three

/-- **Up to isomorphism `y² = x³ - x` is the only supersingular elliptic curve in characteristic
three**: over a separably closed field of characteristic three, an elliptic curve is
supersingular exactly when a change of variables carries `y² = x³ - x` to it. -/
theorem isSupersingular_iff_exists_smul_curve_eq_of_char_three [IsSepClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] :
    W.IsSupersingular 3 ↔ ∃ C : VariableChange K, C • curve K = W := by
  refine ⟨fun h ↦ exists_variableChange_of_j_eq _ _ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · rw [j_curve_of_char_three, ← isSupersingular_iff_j_eq_zero_of_char_three.mp h]
  · rw [← hC, isSupersingular_variableChange_iff]
    exact isSupersingular_curve_of_char_three

end Field

end TauCeti.CurveX3SubX
