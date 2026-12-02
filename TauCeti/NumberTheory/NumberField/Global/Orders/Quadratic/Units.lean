/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.NumberField.Quadratic.Units
import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Units in imaginary quadratic orders

In the Gaussian and Eisenstein models, `QuadraticAlgebra.omega` lifts to the unit
`TauCeti.QuadraticAlgebra.omegaUnit`. The lemmas
`TauCeti.QuadraticAlgebra.isPrimitiveRoot_omega_neg_one_zero` and
`TauCeti.QuadraticAlgebra.isPrimitiveRoot_omega_neg_one_one` give its orders using the
quadratic relation in `QuadraticAlgebra` and the `IsPrimitiveRoot` API.

## Units of the order of conductor `f`

Let `K` be a quadratic field and `O_f = ℤ + f 𝓞 K` its order of conductor `f`. For `f > 1` the
only roots of unity of `K` lying in `O_f` are `±1`. Write a root of unity `ζ ∉ {±1}` of `K` as
`ζ = a + f y` with `a ∈ ℤ` and `y ∈ 𝓞 K`. Its order is `3`, `4` or `6`, so `ζ` is a root of
`X² + t X + 1` with `t ∈ {1, 0, -1}`, and the discriminant `t² - 4` of that polynomial equals
`f²` times the discriminant `Tr(y)² - 4 N(y)` of `y`. As `t² - 4` is `-3` or `-4`, this forces
`f = 1`: for `f = 2` and `t = 0` it would give `Tr(y)² + 1 = 4 N(y)`, which is impossible
modulo `4`.

Every unit of an imaginary quadratic field is a root of unity, so the image of the units of
`O_f` in `(𝓞 K)ˣ` is `{1, -1}` when `f > 1`. Its index `[(𝓞 K)ˣ : O_fˣ]` is therefore half the
number `w` of roots of unity of `K`: it is `3` for discriminant `-3`, `2` for discriminant `-4`
and `1` otherwise, and it is `1` for `f = 1`. This is the unit index in the class number formula
`h(O_f) = h_K f / [(𝓞 K)ˣ : O_fˣ] · ∏_{p ∣ f} (1 - (D / p) / p)` for orders.

## Main results

* `TauCeti.GlobalNumberFields.NumberFieldOrder.eq_one_or_eq_neg_one_of_mem_intAddMulOrder`: in a
  quadratic field, a root of unity in `ℤ + f 𝓞 K` with `f > 1` is `±1`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.coe_range_unitsMap_intAddMulOrder`: in an
  imaginary quadratic field, the units of `ℤ + f 𝓞 K` with `f > 1` are `±1`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.card_units_intAddMulOrder`: in an imaginary
  quadratic field, the order `ℤ + f 𝓞 K` with `f > 1` has exactly two units.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.index_range_unitsMap_intAddMulOrder_mul_two`: for
  `f > 1`, twice the unit index `[(𝓞 K)ˣ : O_fˣ]` is the number of roots of unity of `K`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.index_range_unitsMap_intAddMulOrder`: the unit
  index is `1` for `f = 1`, and for `f > 1` it is `2` if `disc K = -4`, `3` if `disc K = -3` and
  `1` otherwise.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7, Theorem 7.24 (the class number formula for
  orders, in which this unit index appears).
-/

public section

open NumberField NumberField.Units Module
open TauCeti.NumberField.Units (torsionOrder_eq_two_or_four_or_six
  torsion_eq_top_of_isTotallyComplex torsionOrder_eq_of_finrank_eq_two)
open scoped NumberField

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {f : ℕ} [NeZero f]

/-- If an algebraic integer `ζ ∈ ℤ + f 𝓞 K` of a quadratic field is a root of `X² + t X + 1`
with `t² < 4`, then `f = 1`. Writing `ζ = a + f y`, the discriminant `t² - 4` of `X² + t X + 1`
is `f²` times the discriminant `Tr(y)² - 4 N(y)` of `y`. -/
private theorem eq_one_of_mem_intAddMulOrder_of_sq_add_mul_add_one (hK : finrank ℚ K = 2)
    {ζ : 𝓞 K} (hζ : ζ ∈ (intAddMulOrder K f).toRingOfIntegers) {t : ℤ} (ht : t ^ 2 < 4)
    (h : (ζ : K) ^ 2 + t * (ζ : K) + 1 = 0) : f = 1 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨a, y, hy⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hζ
  -- `ζ` is irrational, since `X² + t X + 1` has negative discriminant.
  have hζℚ : (ζ : K) ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, hq⟩
    have hq' : q ^ 2 + t * q + 1 = 0 := by
      apply (algebraMap ℚ K).injective
      rw [← hq] at h
      simpa using h
    have ht' : (t : ℚ) ^ 2 < 4 := by exact_mod_cast ht
    nlinarith [sq_nonneg (2 * q + t)]
  have h' : (ζ : K) ^ 2 + algebraMap ℚ K t * (ζ : K) + algebraMap ℚ K 1 = 0 := by simpa using h
  have htr := Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hζℚ h'
  have hn := Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero hζℚ h'
  have hζK : (ζ : K) = algebraMap ℚ K a + algebraMap ℚ K f * (y : K) := by
    rw [hy]
    simp
  rw [hζK, Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul,
    ← Algebra.coe_trace_int] at htr
  rw [hζK, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul,
    ← Algebra.coe_trace_int, ← Algebra.coe_norm_int] at hn
  set T := Algebra.trace ℤ (𝓞 K) y
  set N := Algebra.norm ℤ y
  have htr' : (f : ℤ) * T + 2 * a = -t := by exact_mod_cast htr
  have hn' : a ^ 2 + f * a * T + f ^ 2 * N = 1 := by exact_mod_cast hn
  -- The two discriminants differ by the factor `f²`.
  have key : (f : ℤ) ^ 2 * (4 * N - T ^ 2) = 4 - t ^ 2 := by
    linear_combination 4 * hn' + (t - f * T - 2 * a) * htr'
  by_contra hf
  have hf2 : (2 : ℤ) ≤ f := by
    have := NeZero.ne f
    omega
  have hk : 4 * N - T ^ 2 = 1 := by
    have hk0 : 0 < 4 * N - T ^ 2 := by
      by_contra hk0
      nlinarith [sq_nonneg (f : ℤ)]
    nlinarith
  -- `T² + 1 = 4 N` has no solution modulo `4`.
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) (show T ^ 2 + 1 = 4 * N by linarith)
  push_cast at h4
  rw [show (4 : ZMod 4) = 0 by decide, zero_mul] at h4
  generalize (T : ZMod 4) = x at h4
  revert x
  decide

/-- **Roots of unity in `ℤ + f 𝓞 K`.** In a quadratic field, a root of unity lying in the order
`ℤ + f 𝓞 K` of conductor `f > 1` is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_mem_intAddMulOrder (hK : finrank ℚ K = 2) (hf : 1 < f)
    {u : (𝓞 K)ˣ} (hu : u ∈ torsion K)
    (huf : (u : 𝓞 K) ∈ (intAddMulOrder K f).toRingOfIntegers) : u = 1 ∨ u = -1 := by
  have hdvd : orderOf u ∣ torsionOrder K := by
    calc orderOf u = orderOf (⟨u, hu⟩ : torsion K) :=
          orderOf_injective (torsion K).subtype Subtype.coe_injective ⟨u, hu⟩
      _ ∣ Nat.card (torsion K) := orderOf_dvd_natCard _
  have hζ : IsPrimitiveRoot ((u : 𝓞 K) : K) (orderOf u) :=
    (IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf u)).map_of_injective
      (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  have hpos : 0 < orderOf u := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero
    (torsionOrder_ne_zero K))
  have hle : orderOf u ≤ 6 := by
    rcases torsionOrder_eq_two_or_four_or_six hK.le with h | h | h <;> rw [h] at hdvd <;>
      exact (Nat.le_of_dvd (by norm_num) hdvd).trans (by norm_num)
  have hf' : f ≠ 1 := hf.ne'
  interval_cases h : orderOf u
  · exact Or.inl (orderOf_eq_one_iff.mp h)
  · refine Or.inr (Units.ext (RingOfIntegers.coe_injective ?_))
    simpa using hζ.eq_neg_one_of_two_right
  · refine absurd (eq_one_of_mem_intAddMulOrder_of_sq_add_mul_add_one hK huf (t := 1)
      (by norm_num) ?_) hf'
    push_cast
    linear_combination hζ.one_add_add_sq
  · refine absurd (eq_one_of_mem_intAddMulOrder_of_sq_add_mul_add_one hK huf (t := 0)
      (by norm_num) ?_) hf'
    have := (hζ.pow (by norm_num) (show 4 = 2 * 2 by rfl)).eq_neg_one_of_two_right
    push_cast
    linear_combination this
  · rcases torsionOrder_eq_two_or_four_or_six hK.le with h' | h' | h' <;>
      rw [h'] at hdvd <;> norm_num at hdvd
  · refine absurd (eq_one_of_mem_intAddMulOrder_of_sq_add_mul_add_one hK huf (t := -1)
      (by norm_num) ?_) hf'
    push_cast
    linear_combination TauCeti.isPrimitiveRoot_six_iff.mp hζ

/-- **The units of `ℤ + f 𝓞 K` are `±1`.** In an imaginary quadratic field, the image of the units
of the order of conductor `f > 1` in `(𝓞 K)ˣ` is `{1, -1}`. -/
theorem coe_range_unitsMap_intAddMulOrder [IsTotallyComplex K] (hK : finrank ℚ K = 2)
    (hf : 1 < f) :
    ((Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
      (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range : Set (𝓞 K)ˣ) = {1, -1} := by
  ext u
  simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact eq_one_or_eq_neg_one_of_mem_intAddMulOrder hK hf
      (torsion_eq_top_of_isTotallyComplex hK ▸ Subgroup.mem_top _)
      (w : (intAddMulOrder K f).toRingOfIntegers).property
  · rintro (rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, Units.ext (by simp)⟩

/-- **The order `ℤ + f 𝓞 K` has two units.** In an imaginary quadratic field, the order of
conductor `f > 1` has exactly the two units `±1`. -/
@[simp]
theorem card_units_intAddMulOrder [IsTotallyComplex K] (hK : finrank ℚ K = 2) (hf : 1 < f) :
    Nat.card (intAddMulOrder K f).toRingOfIntegersˣ = 2 := by
  have hne : (1 : (𝓞 K)ˣ) ≠ -1 := by
    intro h
    have := congrArg (fun v : (𝓞 K)ˣ ↦ ((v : 𝓞 K) : K)) h
    norm_num at this
  set φ : (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K :=
    ((intAddMulOrder K f).toRingOfIntegers.val : (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)
  rw [Nat.card_congr (MonoidHom.ofInjective (Units.map_injective (f := φ)
      Subtype.val_injective)).toEquiv, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq,
    coe_range_unitsMap_intAddMulOrder hK hf, Set.ncard_pair hne]

/-- **The unit index of `ℤ + f 𝓞 K` is `w / 2`.** In an imaginary quadratic field with `w` roots
of unity, the units of the order of conductor `f > 1` have index `w / 2` in `(𝓞 K)ˣ`. -/
theorem index_range_unitsMap_intAddMulOrder_mul_two [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (hf : 1 < f) :
    (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
      (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index * 2 = torsionOrder K := by
  set φ : (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K :=
    ((intAddMulOrder K f).toRingOfIntegers.val : (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)
  rw [← card_units_intAddMulOrder hK hf, Nat.card_congr (MonoidHom.ofInjective
      (Units.map_injective (f := φ) Subtype.val_injective)).toEquiv, Subgroup.index_mul_card,
    torsionOrder, torsion_eq_top_of_isTotallyComplex hK, Subgroup.card_top]

/-- **The unit index of the order of conductor `f`.** In an imaginary quadratic field `K`, the
index `[(𝓞 K)ˣ : O_fˣ]` of the units of `O_f = ℤ + f 𝓞 K` is `1` for `f = 1`; for `f > 1` it is
`2` if `disc K = -4`, `3` if `disc K = -3`, and `1` otherwise. -/
@[simp]
theorem index_range_unitsMap_intAddMulOrder [IsTotallyComplex K] (hK : finrank ℚ K = 2) :
    (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
      (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index =
      if f = 1 then 1
      else if NumberField.discr K = -4 then 2 else if NumberField.discr K = -3 then 3 else 1 := by
  split_ifs with hf h4 h3
  · subst hf
    simp
  all_goals
    have hf' : 1 < f := by
      have := NeZero.ne f
      omega
    have := index_range_unitsMap_intAddMulOrder_mul_two hK hf'
    rw [torsionOrder_eq_of_finrank_eq_two hK] at this
    split_ifs at this
    omega

end TauCeti.GlobalNumberFields.NumberFieldOrder

namespace TauCeti.QuadraticAlgebra

open _root_.QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- The distinguished generator `ω` of `QuadraticAlgebra R (-1) b` as a unit. -/
def omegaUnit (b : R) : (QuadraticAlgebra R (-1) b)ˣ :=
  Unitary.toUnits ⟨ω, mem_unitary (by simp [norm_def])⟩

/-- The underlying element of `omegaUnit b` is the generator `ω`. -/
@[simp]
theorem omegaUnit_coe (b : R) : (omegaUnit b : QuadraticAlgebra R (-1) b) = ω := by
  rw [omegaUnit, Unitary.toUnits]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]

/-- If `2 ≠ 0` in `R`, then `-1` is not `1` in `QuadraticAlgebra R (-1) b`. -/
theorem neg_one_ne_one [NeZero (2 : R)] (b : R) : (-1 : QuadraticAlgebra R (-1) b) ≠ 1 := by
  intro h
  have hre : (-1 : R) = 1 := by
    simpa only [re_neg, re_one] using congrArg re h
  exact (IsPrimitiveRoot.neg_one_of_two_ne_zero (NeZero.ne (2 : R))).ne_one
    (by decide) hre

/-- If `2 ≠ 0` in the base ring, the unit `ω` with `ω² = -1` has order four. -/
theorem isPrimitiveRoot_omega_neg_one_zero [NeZero (2 : R)] :
    IsPrimitiveRoot (omegaUnit (0 : R)) 4 := by
  rw [← IsPrimitiveRoot.coe_units_iff, omegaUnit_coe, IsPrimitiveRoot.iff_orderOf]
  let w : QuadraticAlgebra R (-1) 0 := ω
  have hsq : w ^ 2 = -1 := by
    rw [pow_two, omega_mul_omega_eq_mk]
    ext <;> simp
  have hfour : w ^ 4 = 1 := by
    calc
      w ^ 4 = (w ^ 2) ^ 2 := pow_mul w 2 2
      _ = 1 := by simp [hsq]
  refine orderOf_eq_of_pow_and_pow_div_prime hfour fun p hp hd ↦ ?_
  have hdvd : p ∣ 2 ^ 2 := hd
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
  subst p
  intro h
  exact neg_one_ne_one 0 (hsq.symm.trans h)

/-- If `2 ≠ 0` in the base ring, the unit `ω` with `ω² = ω - 1` has order six. -/
theorem isPrimitiveRoot_omega_neg_one_one [NeZero (2 : R)] :
    IsPrimitiveRoot (omegaUnit (1 : R)) 6 := by
  rw [← IsPrimitiveRoot.coe_units_iff, omegaUnit_coe, IsPrimitiveRoot.iff_orderOf]
  let w : QuadraticAlgebra R (-1) 1 := ω
  have hsq : w ^ 2 = ⟨-1, 1⟩ := by rw [pow_two, omega_mul_omega_eq_mk]
  have hcube : w ^ 3 = -1 := by
    rw [pow_succ', hsq, omega_mul_mk]
    ext <;> simp
  have hsix : w ^ 6 = 1 := by
    calc
      w ^ 6 = (w ^ 3) ^ 2 := pow_mul w 3 2
      _ = 1 := by simp [hcube]
  refine orderOf_eq_of_pow_and_pow_div_prime hsix fun p hp hd ↦ ?_
  have hdvd : p ∣ 2 * 3 := hd
  rcases hp.dvd_mul.mp hdvd with h2 | h3
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    intro h
    exact neg_one_ne_one 1 (hcube.symm.trans h)
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    subst p
    intro h
    have hcoord : (⟨-1, 1⟩ : QuadraticAlgebra R (-1) 1) = 1 := hsq.symm.trans h
    have him : (1 : R) = 0 := by simpa only [im_one] using congrArg im hcoord
    exact NeZero.ne (2 : R) (by rw [← one_add_one_eq_two, him, add_zero])

end TauCeti.QuadraticAlgebra
