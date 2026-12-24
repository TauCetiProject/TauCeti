/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Restriction
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.RootsOfUnity.Torsion

/-!
# Finiteness of `W_i(F)` for number fields and finite fields

Let `F` be a field with separable closure `K`. The group `W_0(F)` consists of all roots of unity of
`K` and is infinite. For `i ≠ 0` the group `W_i(F)` is finite when `F` is a number field and when
`F` is a finite field, and its order `w_i(F)` is then a positive integer.

For `F = ℚ` and `i > 0`, every root of unity in `W_i(ℚ)` is killed by `(2 ^ i - 1) (3 ^ i - 1)`:
some automorphism squares a given root of unity of odd order, and some automorphism cubes a given
root of unity of order a power of two. A number field `F` reduces to `ℚ` by
`W_i(F) ⊆ W_{i [F : ℚ]}(ℚ)`. Over a field with `q` elements every automorphism acts on a given root
of unity as a power of the `q`-th power map, and `W_i` is the group of all roots of unity of order
dividing `q ^ |i| - 1`.

## Main results

* `TauCeti.WInvariant.infinite_zero`: `W_0(F)` is infinite.
* `TauCeti.WInvariant.finite_of_numberField`: `W_i(F)` is finite for a number field `F` and
  `i ≠ 0`.
* `TauCeti.wInvariant_one_eq_torsionOrder`: `w_1(F)` is the number of roots of unity of a number
  field `F`.
* `TauCeti.wInvariant_of_finite`: `w_i(F) = q ^ |i| - 1` for a field `F` with `q` elements.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Example 2.1.1 and
  Proposition 2.2.
-/

public section

namespace TauCeti

namespace WInvariant

/-- **`W_0(F)` is infinite** when `K` is separably closed. -/
theorem infinite_zero (F K : Type*) [Field F] [Field K] [Algebra F K] [IsSepClosed K] :
    Infinite (WInvariant F K 0) := by
  refine not_finite_iff_infinite.1 fun hfin ↦ ?_
  have : Finite (CommGroup.torsion Kˣ) := by
    rw [zero_eq_top] at hfin
    exact .of_equiv _ ((Submodule.topEquiv (R := ℤ)).toEquiv.trans Additive.toMul)
  -- A prime larger than the number of roots of unity and than the characteristic divides it.
  obtain ⟨p, hle, hp⟩ :=
    Nat.exists_infinite_primes (Nat.card (CommGroup.torsion Kˣ) + ringChar K + 1)
  have hpK : NeZero (p : K) := ⟨fun h ↦ by
    rcases (Nat.dvd_prime hp).1 ((ringChar.spec K p).1 h) with h1 | h1
    · exact CharP.ringChar_ne_one h1
    · omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  have h := Nat.le_of_dvd Nat.card_pos hζ.dvd_natCard_torsion_units
  omega

/-- Let `K` be normal over `ℚ` and `y` an element of `W_i(ℚ)`, for `i : ℕ`, killed by `n ≠ 0`. If
`a` is prime to `n`, some automorphism of `K` raises `y` to the `a`-th power, so `a ^ i • y = y`. -/
private theorem pow_nsmul_eq_self_of_mem_rat {K : Type*} [Field K] [Algebra ℚ K] [Normal ℚ K]
    {i a n : ℕ} (hn : n ≠ 0) (hcop : n.Coprime a) {y : Additive (CommGroup.torsion Kˣ)}
    (hny : n • y = 0) (hy : y ∈ WInvariant ℚ K i) : a ^ i • y = y := by
  set ζ : K := ((y.toMul : Kˣ) : K)
  have hpow : ζ ^ n = 1 :=
    (mem_rootsOfUnity' _ _).1 (nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.1 hny)
  have : NeZero (orderOf ζ) :=
    ⟨(orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hpow⟩)).ne'⟩
  obtain ⟨σ, hσ⟩ := (IsPrimitiveRoot.orderOf ζ).exists_algEquiv_apply_eq_pow_of_coprime
    (hcop.of_dvd_left (orderOf_dvd_of_pow_eq_one hpow))
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos _))
  rw [← rootsOfUnityTwist_natCast_apply_of_smul_eq_pow (g := σ) hσ i]
  exact mem_iff_forall_rootsOfUnityTwist_apply.1 hy σ

/-- An element of `W_i(ℚ)`, for `i : ℕ`, is killed by `(2 ^ i - 1) * (3 ^ i - 1)`. -/
private theorem nsmul_eq_zero_of_mem_rat {K : Type*} [Field K] [Algebra ℚ K] [Normal ℚ K] {i : ℕ}
    {x : Additive (CommGroup.torsion Kˣ)} (hx : x ∈ WInvariant ℚ K i) :
    ((2 ^ i - 1) * (3 ^ i - 1)) • x = 0 := by
  have hfin : IsOfFinAddOrder x :=
    (WInvariant ℚ K i).subtype.toAddMonoidHom.isOfFinAddOrder (isAddTorsion ℚ K i ⟨x, hx⟩)
  obtain ⟨k, m, hm, hord⟩ := Nat.exists_eq_two_pow_mul_odd hfin.addOrderOf_pos.ne'
  have hzero : (2 ^ k * m) • x = 0 := hord ▸ addOrderOf_nsmul_eq_zero x
  -- The element `2 ^ k • x` has odd order, so squaring gives `m ∣ 2 ^ i - 1`.
  have h2 : (2 ^ i - 1) • 2 ^ k • x = 0 := by
    rw [sub_nsmul _ Nat.one_le_two_pow, one_nsmul, add_neg_eq_zero]
    exact pow_nsmul_eq_self_of_mem_rat hm.pos.ne' hm.coprime_two_right
      (by rw [smul_smul, mul_comm, hzero]) (nsmul_mem hx _)
  -- The element `m • x` has order a power of two, so cubing gives `2 ^ k ∣ 3 ^ i - 1`.
  have h3 : (3 ^ i - 1) • m • x = 0 := by
    rw [sub_nsmul _ (Nat.one_le_pow _ _ (by norm_num)), one_nsmul, add_neg_eq_zero]
    exact pow_nsmul_eq_self_of_mem_rat (pow_ne_zero k two_ne_zero)
      (Nat.Coprime.pow_left k (by norm_num)) (by rw [smul_smul, hzero]) (nsmul_mem hx _)
  rw [smul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord] at h2 h3
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord, mul_comm (2 ^ i - 1)]
  rw [mul_comm (2 ^ i - 1)] at h2
  exact mul_dvd_mul (Nat.dvd_of_mul_dvd_mul_right hm.pos h3)
    (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) h2)

private theorem finite_of_numberField_of_isSepClosure (F K : Type*) [Field F] [NumberField F]
    [Field K] [Algebra F K] [IsSepClosure F K] {i : ℤ} (hi : i ≠ 0) :
    Finite (WInvariant F K i) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  have : IsSepClosure ℚ K := ⟨inferInstance, inferInstance⟩
  let n := (i * Module.finrank ℚ F).natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.2 (mul_ne_zero hi (mod_cast Module.finrank_pos.ne'))
  have hN : NeZero ((2 ^ n - 1) * (3 ^ n - 1)) := by
    have h2 := Nat.one_lt_pow hn (by norm_num : 1 < 2)
    have h3 := Nat.one_lt_pow hn (by norm_num : 1 < 3)
    exact ⟨mul_ne_zero (by omega) (by omega)⟩
  have hmem (x : WInvariant F K i) : ((x : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) ∈
      rootsOfUnity ((2 ^ n - 1) * (3 ^ n - 1)) K := by
    refine nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.1 (nsmul_eq_zero_of_mem_rat ?_)
    have hle := le_mul_finrank ℚ F K i x.property
    obtain h | h := Int.natAbs_eq (i * Module.finrank ℚ F)
    · rwa [h] at hle
    · rwa [h, neg_eq] at hle
  refine .of_injective (fun x ↦ (⟨_, hmem x⟩ : rootsOfUnity _ K)) fun x y hxy ↦ ?_
  have hval := congrArg Subtype.val hxy
  exact Subtype.ext (Additive.toMul.injective (Subtype.ext hval))

/-- **`W_i(F)` is finite for a number field `F` and `i ≠ 0`.** Here `K` can be any normal extension
of `F`, for instance a separable closure. -/
theorem finite_of_numberField (F K : Type*) [Field F] [NumberField F] [Field K] [Algebra F K]
    [Normal F K] {i : ℤ} (hi : i ≠ 0) : Finite (WInvariant F K i) :=
  have : IsSepClosure F (AlgebraicClosure K) :=
    ⟨inferInstance, have : Algebra.IsAlgebraic F (AlgebraicClosure K) := .trans F K _
      inferInstance⟩
  have := finite_of_numberField_of_isSepClosure F (AlgebraicClosure K) hi
  .of_injective _ (map_injective (E := F) (IsScalarTower.toAlgHom F K (AlgebraicClosure K)) i)

/-- **For a number field `F`, `W_1(F)` is the torsion subgroup of the units of the ring of
integers.** This holds for every field `F` and normal extension `K / F`. -/
noncomputable def oneEquivUnitsTorsion (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Normal F K] : WInvariant F K 1 ≃+ Additive (NumberField.Units.torsion F) :=
  (oneEquivRootsOfUnity F K).trans
    (torsionUnitsMulEquiv (NumberField.RingOfIntegers F) F).symm.toAdditive

/-- The unit attached to an element of `W_1(F)` has that element as image in `K`. -/
@[simp]
theorem algebraMap_oneEquivUnitsTorsion {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Normal F K] (x : WInvariant F K 1) :
    algebraMap F K (((oneEquivUnitsTorsion F K x).toMul : (NumberField.RingOfIntegers F)ˣ) :
      NumberField.RingOfIntegers F) = (((x : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) : K) := by
  rw [← algebraMap_oneEquivRootsOfUnity]
  exact congrArg (algebraMap F K)
    (algebraMap_torsionUnitsMulEquiv_symm_apply (NumberField.RingOfIntegers F) F _)

/-- The element of `W_1(F)` attached to a torsion unit of the ring of integers is its image in
`K`. -/
@[simp]
theorem coe_oneEquivUnitsTorsion_symm {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Normal F K] (u : Additive (NumberField.Units.torsion F)) :
    ((((oneEquivUnitsTorsion F K).symm u : Additive (CommGroup.torsion Kˣ)).toMul : Kˣ) : K) =
      algebraMap F K ((u.toMul : (NumberField.RingOfIntegers F)ˣ) :
        NumberField.RingOfIntegers F) := by
  rw [← algebraMap_oneEquivUnitsTorsion, AddEquiv.apply_symm_apply]

/-- Over a field `F` with `q` elements, `W_i(F)` consists of the roots of unity killed by
`q ^ |i| - 1`. -/
theorem mem_iff_of_finite {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] {i : ℤ} {x : Additive (CommGroup.torsion Kˣ)} :
    x ∈ WInvariant F K i ↔ (Nat.card F ^ i.natAbs - 1) • x = 0 := by
  obtain ⟨n, hn, hi⟩ : ∃ n : ℕ, WInvariant F K i = WInvariant F K n ∧ i.natAbs = n := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · exact ⟨n, rfl, by simp⟩
    · exact ⟨n, neg_eq F K n, by simp⟩
  rw [hn, hi]
  let _ := Fintype.ofFinite F
  rw [sub_nsmul _ (Nat.one_le_pow _ _ Nat.card_pos), one_nsmul, add_neg_eq_zero,
    mem_iff_forall_rootsOfUnityTwist_apply, Nat.card_eq_fintype_card]
  refine ⟨fun h ↦ ?_, fun h σ ↦ ?_⟩
  · rw [← rootsOfUnityTwist_natCast_apply_of_smul_eq_pow
      (g := FiniteField.frobeniusAlgEquivOfAlgebraic F K) rfl n]
    exact h _
  · -- Every automorphism acts on `x` as a power of the Frobenius does.
    obtain ⟨k, hk⟩ := (FiniteField.mem_orbit_iff_exists_pow_card_pow F).1 <|
      (FiniteField.mem_orbit_iff_minpoly_eq F).2 (minpoly.algEquiv_eq σ ((x.toMul : Kˣ) : K))
    rw [rootsOfUnityTwist_natCast_apply_of_smul_eq_pow hk.symm n, ← pow_mul, mul_comm, pow_mul]
    rw [pow_smul_eq_of_smul_eq (μ := (1 : ℕ)) (by rw [h, one_nsmul]) k, one_pow, one_nsmul]

end WInvariant

/-- **`w_1(F)` is the number of roots of unity of `F`.** -/
theorem wInvariant_one_eq_torsionOrder (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Normal F K] : wInvariant F K 1 = NumberField.Units.torsionOrder F := by
  rw [wInvariant_def, Nat.card_congr (WInvariant.oneEquivUnitsTorsion F K).toEquiv,
    Nat.card_congr Additive.toMul, NumberField.Units.torsionOrder]

/-- **`w_i(F) = q ^ |i| - 1` for a field `F` with `q` elements.** For `i = 0` both sides are `0`, as
`W_0(F)` is infinite. -/
theorem wInvariant_of_finite (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    [IsSepClosure F K] (i : ℤ) : wInvariant F K i = Nat.card F ^ i.natAbs - 1 := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  rw [wInvariant_def]
  obtain rfl | hi := eq_or_ne i 0
  · have := WInvariant.infinite_zero F K
    rw [Nat.card_eq_zero_of_infinite, Int.natAbs_zero, pow_zero, Nat.sub_self]
  let N := Nat.card F ^ i.natAbs - 1
  -- In `K` the integer `q` is zero, so `N = q ^ |i| - 1` is `-1` there.
  have hN : (N : K) = -1 := by
    let _ := Fintype.ofFinite F
    have hq : (Nat.card F : K) = 0 := by
      rw [← map_natCast (algebraMap F K), Nat.card_eq_fintype_card, Nat.cast_card_eq_zero, map_zero]
    rw [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, hq,
      zero_pow (Int.natAbs_ne_zero.2 hi), Nat.cast_one, zero_sub]
  have : NeZero (N : K) := ⟨hN ▸ neg_ne_zero.2 one_ne_zero⟩
  have : NeZero N := .of_neZero_natCast K
  let e : WInvariant F K i ≃ rootsOfUnity N K :=
    { toFun x := ⟨_, nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.1
        (WInvariant.mem_iff_of_finite.1 x.property)⟩
      invFun ζ := ⟨Additive.ofMul
        ⟨ζ, isOfFinOrder_iff_pow_eq_one.2 ⟨N, NeZero.pos N, ζ.property⟩⟩,
        WInvariant.mem_iff_of_finite.2 (nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.2 ζ.property)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

end TauCeti
