/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.WithAbs
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Nonarchimedean absolute values

Three facts about nonarchimedean real absolute values. Mathlib has the first only for norms, and the
second only for valuations and for absolute values on commutative rings. They are what is needed to
describe the absolute values of a finite extension of number fields lying over a finite place
without passing to a completion: such an absolute value is bounded on `ℤ`, hence nonarchimedean
and bounded by `1` on the ring of integers, and it is a real power, with exponent the inverse of a
local degree, of the absolute value of a finite place of the extension.

* `AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one`: an absolute value on a field is
  nonarchimedean if and only if it is bounded by `1` on the natural numbers. Mathlib has the
  forward implication for every nonarchimedean function, `IsNonarchimedean.apply_natCast_le_one`,
  and the reverse one for the norm of a normed division ring,
  `IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one`; here the latter is
  transferred to absolute values through `WithAbs`. Consequently an absolute value on a field lying
  over another is nonarchimedean if and only if the base absolute value is
  (`AbsoluteValue.isNonarchimedean_of_liesOver`, `AbsoluteValue.isNonarchimedean_under_of_liesOver`,
  `AbsoluteValue.isNonarchimedean_iff_of_liesOver`). Being bounded by `1` on the natural numbers is
  the same as being bounded there (`AbsoluteValue.isNonarchimedean_iff_bddAbove_range_natCast`), it
  is preserved by equivalence (`AbsoluteValue.IsEquiv.isNonarchimedean_iff`), and it holds for every
  absolute value on a field of positive characteristic (`AbsoluteValue.isNonarchimedean_of_charP`),
  so a field with an archimedean absolute value has characteristic zero
  (`AbsoluteValue.charZero_of_not_isNonarchimedean`).
* `IsNonarchimedean.isUltrametricDist_withAbs`: equipping a ring with a nonarchimedean real
  absolute value through `WithAbs` produces an ultrametric distance, and so does its completion
  (`IsNonarchimedean.isUltrametricDist_completion`).
* `AbsoluteValue.apply_le_one_of_isIntegral`: a nonarchimedean absolute value on an
  `R`-algebra which is bounded by `1` on the image of `R` is bounded by `1` on every element
  integral over `R`. Over `ℤ` the hypothesis on `R` is automatic,
  `AbsoluteValue.apply_le_one_of_isIntegral_int`. Mathlib's
  `IsNonarchimedean.apply_le_one_of_isIntegral` is the case of real-valued absolute values on a
  nontrivial commutative ring. This is the absolute-value analogue of
  Mathlib's `Valuation.Integers.isIntegral_iff_v_le_one`, and the proof follows the same size
  argument on the equation of integrality.
* `AbsoluteValue.nonarchRpow`: for `t > 0`, the function `x ↦ v x ^ t` is again an absolute value
  (an `AbsoluteValue.rpow`) when `v` is nonarchimedean, equivalent to `v`, nonarchimedean, and
  lying over the corresponding power of the restriction of `v`. For an archimedean absolute value
  only `t ≤ 1` works in general; the example at the end of the file checks that `|·| ^ 2` on `ℚ`
  is not an absolute value.
* `AbsoluteValue.isNonarchimedean_comp` and `AbsoluteValue.isNonarchimedean_comp_iff_of_surjective`:
  the restriction of a nonarchimedean absolute value along an injective ring homomorphism is
  nonarchimedean, and along a bijective ring homomorphism the pullback is nonarchimedean if and
  only if the original absolute value is.
* `AbsoluteValue.isNonarchimedean_trivial`: the trivial absolute value on any semiring without zero
  divisors is nonarchimedean.
* `AbsoluteValue.isNontrivial_iff_of_liesOver`: an absolute value on an algebraic field extension
  is nontrivial if and only if its restriction to the base is. This is an application of the
  integrality bound above.
* `NormedField.isNonarchimedean_toAbsoluteValue`: the norm of a nonarchimedean normed field is a
  nonarchimedean absolute value.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Chapter 1.
-/

public section

open Polynomial

namespace AbsoluteValue

/-- An absolute value lying over `v` agrees with `v` on the base. -/
theorem LiesOver.apply_algebraMap {K L S : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    [FaithfulSMul K L] [PartialOrder S] [Semiring S] {w : AbsoluteValue L S}
    (v : AbsoluteValue K S) [w.LiesOver v] (x : K) : w (algebraMap K L x) = v x := by
  rw [← LiesOver.under_eq w v, under_def, comp_apply]

/-- The restriction of a nonarchimedean absolute value along an injective ring homomorphism is
nonarchimedean. -/
theorem isNonarchimedean_comp {R T S : Type*} [Semiring R] [Semiring T] [Semiring S]
    [LinearOrder S] {v : AbsoluteValue R S} (hv : IsNonarchimedean v) {f : T →+* R}
    (hf : Function.Injective f) :
    IsNonarchimedean (v.comp hf) := fun x y ↦ by
  simpa only [comp_apply, map_add] using hv (f x) (f y)

/-- Pullback of an absolute value along a bijective ring homomorphism is nonarchimedean iff `w`
is. -/
theorem isNonarchimedean_comp_iff_of_surjective {L L' S : Type*} [Semiring L] [Semiring L']
    [Semiring S] [LinearOrder S] (w : AbsoluteValue L S) {e : L' →+* L}
    (he_inj : Function.Injective e) (he_surj : Function.Surjective e) :
    IsNonarchimedean (w.comp he_inj) ↔ IsNonarchimedean w := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ isNonarchimedean_comp h he_inj⟩
  obtain ⟨x', rfl⟩ := he_surj x; obtain ⟨y', rfl⟩ := he_surj y
  simpa only [AbsoluteValue.comp_apply, map_add] using h x' y'

/-- An absolute value underneath a nonarchimedean absolute value is nonarchimedean. -/
theorem isNonarchimedean_under_of_liesOver {K L S : Type*} [CommSemiring K] [Semiring L]
    [Algebra K L] [FaithfulSMul K L] [LinearOrder S] [Semiring S]
    {w : AbsoluteValue L S} (u : AbsoluteValue K S) [w.LiesOver u]
    (hw : IsNonarchimedean w) : IsNonarchimedean u := by
  rw [← LiesOver.under_eq w u, under_def]
  exact isNonarchimedean_comp hw _

/-- The trivial absolute value is nonarchimedean. -/
theorem isNonarchimedean_trivial {R S : Type*} [Semiring R] [DecidablePred fun x : R ↦ x = 0]
    [NoZeroDivisors R] [Semiring S] [LinearOrder S] [IsOrderedRing S] [Nontrivial S] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue R S) := by
  intro x y
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rcases eq_or_ne (x + y) 0 with hxy | hxy
    · simp [hxy]
    · simp [trivial_apply hx, trivial_apply hxy]

section Field

variable {F : Type*} [Field F] {v : AbsoluteValue F ℝ}

/-- An absolute value on a field which is bounded by `1` on the natural numbers is
nonarchimedean. -/
theorem isNonarchimedean_of_forall_natCast_le_one (h : ∀ n : ℕ, v n ≤ 1) :
    IsNonarchimedean v := by
  have : IsUltrametricDist (WithAbs v) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ by
      simpa [WithAbs.norm_eq_apply_ofAbs, ← WithAbs.equiv_apply, map_natCast] using h n
  intro x y
  have h := IsUltrametricDist.norm_add_le_max (WithAbs.toAbs v x) (WithAbs.toAbs v y)
  rwa [← WithAbs.toAbs_add, WithAbs.norm_toAbs_eq, WithAbs.norm_toAbs_eq,
    WithAbs.norm_toAbs_eq] at h

/-- An absolute value on a field is nonarchimedean if and only if it is bounded by `1` on the
natural numbers. -/
theorem isNonarchimedean_iff_forall_natCast_le_one :
    IsNonarchimedean v ↔ ∀ n : ℕ, v n ≤ 1 :=
  ⟨fun hv _ ↦ hv.apply_natCast_le_one (by simp) v.map_one,
    isNonarchimedean_of_forall_natCast_le_one⟩

/-- An absolute value on a field lying over a nonarchimedean absolute value is nonarchimedean: it
agrees with the latter on the natural numbers, where both are therefore bounded by `1`. -/
theorem isNonarchimedean_of_liesOver {K : Type*} [CommSemiring K] [Algebra K F] [FaithfulSMul K F]
    {u : AbsoluteValue K ℝ} [v.LiesOver u] (hu : IsNonarchimedean u) : IsNonarchimedean v :=
  isNonarchimedean_of_forall_natCast_le_one fun n ↦ by
    have : Nontrivial K := (algebraMap K F).domain_nontrivial
    rw [← map_natCast (algebraMap K F), LiesOver.apply_algebraMap u]
    exact hu.apply_natCast_le_one (by simp) (map_one _)

/-- An absolute value on a field is nonarchimedean if and only if it is bounded on the natural
numbers. -/
theorem isNonarchimedean_iff_bddAbove_range_natCast :
    IsNonarchimedean v ↔ BddAbove (Set.range fun n : ℕ ↦ v n) := by
  refine ⟨fun hv ↦ ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  · exact isNonarchimedean_iff_forall_natCast_le_one.1 hv n
  refine isNonarchimedean_of_forall_natCast_le_one fun n ↦ not_lt.1 fun hn ↦ ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hn
  exact hk.not_ge <| by simpa using hB (Set.mem_range_self (n ^ k))

/-- Every absolute value on a field of positive characteristic is nonarchimedean. -/
theorem isNonarchimedean_of_charP (p : ℕ) [CharP F p] [NeZero p] (v : AbsoluteValue F ℝ) :
    IsNonarchimedean v := by
  refine isNonarchimedean_iff_bddAbove_range_natCast.2 <|
    ((Set.finite_range fun m : Fin p ↦ v (m : ℕ)).bddAbove).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩, by simp [← CharP.cast_eq_mod]⟩

/-- A field carrying an archimedean absolute value has characteristic zero. -/
theorem charZero_of_not_isNonarchimedean (hv : ¬ IsNonarchimedean v) : CharZero F := by
  obtain h | ⟨p, hp, _⟩ := CharP.exists' F
  · exact h
  · have : NeZero p := ⟨hp.out.ne_zero⟩
    exact absurd (isNonarchimedean_of_charP p v) hv

end Field

/-- An absolute value on a field lying over an absolute value `u` is nonarchimedean if and only if
`u` is nonarchimedean. -/
theorem isNonarchimedean_iff_of_liesOver {K F : Type*} [CommSemiring K] [Field F] [Algebra K F]
    [FaithfulSMul K F] (v : AbsoluteValue F ℝ) (u : AbsoluteValue K ℝ) [v.LiesOver u] :
    IsNonarchimedean v ↔ IsNonarchimedean u :=
  ⟨isNonarchimedean_under_of_liesOver u, isNonarchimedean_of_liesOver⟩

/-- Equivalent absolute values are both nonarchimedean or both archimedean. -/
theorem IsEquiv.isNonarchimedean_iff {R S : Type*} [Semiring R] [Semiring S] [LinearOrder S]
    {v w : AbsoluteValue R S} (h : v.IsEquiv w) : IsNonarchimedean v ↔ IsNonarchimedean w := by
  simp only [IsNonarchimedean, le_max_iff, h.le_iff_le]

end AbsoluteValue

namespace IsNonarchimedean

/-- Equipping a ring with a nonarchimedean real absolute value via `WithAbs` yields an
ultrametric distance. -/
theorem isUltrametricDist_withAbs {R : Type*} [Ring R] {v : AbsoluteValue R ℝ}
    (hv : IsNonarchimedean v) : IsUltrametricDist (WithAbs v) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ by
    simpa only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add] using hv x.ofAbs y.ofAbs

/-- The completion of a field at a nonarchimedean real absolute value is ultrametric. -/
theorem isUltrametricDist_completion {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) : IsUltrametricDist v.Completion :=
  have := hv.isUltrametricDist_withAbs
  ⟨fun x y z ↦ by
    simpa only [(AbsoluteValue.Completion.isometry_toCompletion v).dist_eq] using
      dist_triangle_max x.toCompletion y.toCompletion z.toCompletion⟩

end IsNonarchimedean

namespace AbsoluteValue

section IsIntegral

variable {R F S : Type*} [CommRing R] [Ring F] [Algebra R F] [Semifield S] [LinearOrder S]
  [IsStrictOrderedRing S] {v : AbsoluteValue F S}

/-- A nonarchimedean absolute value on an `R`-algebra, with values in a linearly ordered semifield,
which is bounded by `1` on the image of `R` is bounded by `1` on every element integral over `R`.

This is the absolute-value analogue of the forward implication of Mathlib's
`Valuation.Integers.isIntegral_iff_v_le_one`, and the case of absolute values of
`IsNonarchimedean.apply_le_one_of_isIntegral_of_isPowMul`. Mathlib's
`IsNonarchimedean.apply_le_one_of_isIntegral` is the special case of real-valued absolute values on
a nontrivial commutative ring. -/
theorem apply_le_one_of_isIntegral (hv : IsNonarchimedean v)
    (h : ∀ r : R, v (algebraMap R F r) ≤ 1) {x : F} (hx : IsIntegral R x) : v x ≤ 1 :=
  hv.apply_le_one_of_isIntegral_of_isPowMul v.nonneg (fun a b ↦ (v.map_mul a b).le)
    (MulHomClass.isPowMul v) h hx

/-- A nonarchimedean absolute value is bounded by `1` on every element integral over `ℤ`. -/
theorem apply_le_one_of_isIntegral_int (hv : IsNonarchimedean v) {x : F} (hx : IsIntegral ℤ x) :
    v x ≤ 1 := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · simp [Subsingleton.elim x 0]
  -- `S` need not be a ring, so `v (-1) = 1` comes from `v (-1) ^ 2 = v 1` and `0 ≤ v (-1)`.
  have hneg : v (-1) = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) two_ne_zero).mp <| by
    rw [sq, ← map_mul, neg_one_mul, neg_neg, v.map_one]
  refine v.apply_le_one_of_isIntegral hv (fun r ↦ ?_) hx
  simpa using hv.apply_intCast_le_one (by simp) v.map_one
    (fun a ↦ by rw [neg_eq_neg_one_mul, map_mul, hneg, one_mul]) (n := r)

end IsIntegral

variable {R : Type*} [Semiring R] (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) {t : ℝ}
  (ht : 0 < t)

/-- The `t`-th power `x ↦ v x ^ t` of a nonarchimedean absolute value `v`, for `t > 0`, as an
absolute value. The strong triangle inequality is what makes it subadditive; for an archimedean
`v` and `t > 1` it is in general not an absolute value. -/
noncomputable def nonarchRpow : AbsoluteValue R ℝ :=
  v.rpow ht fun x y ↦ by
    have hmax : v (x + y) ^ t ≤ max (v x ^ t) (v y ^ t) := by
      rw [← Real.rpow_max (v.nonneg x) (v.nonneg y) ht.le]
      exact Real.rpow_le_rpow (v.nonneg _) (hv x y) ht.le
    exact hmax.trans (max_le_add_of_nonneg (Real.rpow_nonneg (v.nonneg x) t)
      (Real.rpow_nonneg (v.nonneg y) t))

@[simp]
theorem nonarchRpow_apply (x : R) : v.nonarchRpow hv ht x = v x ^ t :=
  v.rpow_apply ht _ x

/-- A real power of a nonarchimedean absolute value is nonarchimedean. -/
theorem isNonarchimedean_nonarchRpow : IsNonarchimedean (v.nonarchRpow hv ht) := fun x y ↦ by
  simpa [Real.rpow_max (v.nonneg x) (v.nonneg y) ht.le] using
    Real.rpow_le_rpow (v.nonneg _) (hv x y) ht.le

/-- A nonarchimedean absolute value is equivalent to each of its positive real powers. -/
theorem isEquiv_nonarchRpow : v.IsEquiv (v.nonarchRpow hv ht) :=
  v.isEquiv_rpow ht _

@[simp]
theorem nonarchRpow_one : v.nonarchRpow hv one_pos = v := by
  ext
  simp

@[simp]
theorem nonarchRpow_nonarchRpow {s : ℝ} (hs : 0 < s)
    (hv' : IsNonarchimedean (v.nonarchRpow hv hs)) :
    (v.nonarchRpow hv hs).nonarchRpow hv' ht = v.nonarchRpow hv (mul_pos hs ht) := by
  ext
  simp [Real.rpow_mul (v.nonneg _)]

/-- Real powers of nonarchimedean absolute values preserve lying over: if `w` lies over `u`, then
`w ^ t` lies over `u ^ t`. -/
theorem liesOver_nonarchRpow {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    [FaithfulSMul K L] {w : AbsoluteValue L ℝ} {u : AbsoluteValue K ℝ} [w.LiesOver u]
    (hw : IsNonarchimedean w) (hu : IsNonarchimedean u) :
    (w.nonarchRpow hw ht).LiesOver (u.nonarchRpow hu ht) := by
  refine ⟨ext fun x ↦ ?_⟩
  simp [under_def, LiesOver.apply_algebraMap u]

/-- An absolute value on an algebraic field extension `L / K` is nontrivial if and only if its
restriction to `K` is. -/
theorem isNontrivial_iff_of_liesOver {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (w : AbsoluteValue L ℝ) (u : AbsoluteValue K ℝ) [w.LiesOver u] :
    w.IsNontrivial ↔ u.IsNontrivial := by
  refine ⟨fun hw ↦ ?_, fun ⟨k, hk, hk1⟩ ↦
    ⟨algebraMap K L k, by simpa using hk, by rwa [LiesOver.apply_algebraMap u]⟩⟩
  -- If `w` is trivial on `K`, it is bounded by `1` on the natural numbers, hence nonarchimedean,
  -- and so bounded by `1` on every element of `L`, which is integral over `K`; applied to `x` and
  -- `x⁻¹` this gives `w x = 1`.
  by_contra hu
  have hle (k : K) : w (algebraMap K L k) ≤ 1 := by
    rw [LiesOver.apply_algebraMap u]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact (u.not_isNontrivial_iff.mp hu k hk).le
  have hna : IsNonarchimedean w :=
    isNonarchimedean_of_forall_natCast_le_one fun n ↦ by simpa using hle n
  obtain ⟨x, hx, hx1⟩ := hw
  have h1 := w.apply_le_one_of_isIntegral hna hle (Algebra.IsIntegral.isIntegral x)
  have h2 := w.apply_le_one_of_isIntegral hna hle (Algebra.IsIntegral.isIntegral x⁻¹)
  rw [map_inv₀, inv_le_one₀ (w.pos hx)] at h2
  exact hx1 (le_antisymm h1 h2)

end AbsoluteValue

namespace NormedField

/-- The norm of a nonarchimedean normed field is a nonarchimedean absolute value. -/
theorem isNonarchimedean_toAbsoluteValue (K : Type*) [NormedField K] [IsUltrametricDist K] :
    IsNonarchimedean (toAbsoluteValue K) := fun x y ↦ by
  simpa using IsUltrametricDist.isNonarchimedean_norm x y

end NormedField

/- For an archimedean absolute value a power with exponent greater than `1` need not be an
absolute value: `|·| ^ 2` on `ℚ` violates the triangle inequality at `1 + 1`. -/
example : ¬ ∃ w : AbsoluteValue ℚ ℝ, ∀ x, w x = |(x : ℝ)| ^ (2 : ℝ) := by
  rintro ⟨w, hw⟩
  have h := w.add_le 1 1
  norm_num [hw, Real.rpow_two] at h
