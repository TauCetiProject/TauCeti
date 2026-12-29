/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.WithAbs
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Normed.Unbundled.IsPowMulTrivial
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Nonarchimedean absolute values

Facts about nonarchimedean absolute values. They are what is needed to describe the absolute
values of a finite extension of number fields lying over a finite place without passing to a
completion: such an absolute value is bounded on `ℤ`, hence nonarchimedean and bounded by `1` on
the ring of integers, and it is a real power, with exponent the inverse of a local degree, of the
absolute value of a finite place of the extension.

* `AbsoluteValue.isNonarchimedean_iff_bddAbove_range_natCast`: an absolute value on a commutative
  semiring with values in an Archimedean strictly ordered semiring is nonarchimedean if and only if
  it is bounded on the natural numbers. Consequently, an absolute value lying over another is
  nonarchimedean if and only if the base absolute value is
  (`AbsoluteValue.isNonarchimedean_of_liesOver`, `AbsoluteValue.isNonarchimedean_under_of_liesOver`,
  `AbsoluteValue.isNonarchimedean_iff_of_liesOver`), every such absolute value in positive
  characteristic is nonarchimedean (`AbsoluteValue.isNonarchimedean_of_charP`), and a commutative
  semiring with an archimedean absolute value has characteristic zero
  (`AbsoluteValue.charZero_of_not_isNonarchimedean`). Being nonarchimedean is also preserved by
  equivalence (`AbsoluteValue.IsEquiv.isNonarchimedean_iff`).
* `IsNonarchimedean.isUltrametricDist_withAbs`: equipping a ring with a nonarchimedean real
  absolute value through `WithAbs` produces an ultrametric distance. For a field, the completion is
  ultrametric too (`IsNonarchimedean.isUltrametricDist_completion`), and each of its elements has
  the same absolute value as some element of the field
  (`AbsoluteValue.exists_apply_eq_norm_completion`).
* `AbsoluteValue.apply_le_one_of_isIntegral_int`: a nonarchimedean absolute value is bounded by
  `1` on every element integral over `ℤ`. This is the case over `ℤ` of Mathlib's
  `IsNonarchimedean.apply_le_one_of_isIntegral`, by which a nonarchimedean absolute value on an
  `R`-algebra bounded by `1` on the image of `R` is bounded by `1` on every element integral over
  `R`; over `ℤ` the hypothesis on the base is automatic.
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
* `AbsoluteValue.isNontrivial_iff_of_liesOver`: an absolute value on an algebraic algebra over a
  commutative ring, with values in an Archimedean linearly ordered semiring, is nontrivial if and
  only if its restriction to the base is.
* `AbsoluteValue.under_liesOver_of_liesOver`: in a tower `L / M / K`, the restriction to `M` of an
  absolute value lying over `v` lies over `v`.
* `NormedField.isNonarchimedean_toAbsoluteValue`: the norm of a nonarchimedean normed field is a
  nonarchimedean absolute value.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Chapter 1.
-/

public section

namespace AbsoluteValue

/-- An absolute value lying over `v` agrees with `v` on the base. -/
theorem LiesOver.apply_algebraMap {K L S : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    [FaithfulSMul K L] [PartialOrder S] [Semiring S] {w : AbsoluteValue L S}
    (v : AbsoluteValue K S) [w.LiesOver v] (x : K) : w (algebraMap K L x) = v x := by
  rw [← under_apply, LiesOver.under_eq w v]

/-- In a tower `L / M / K`, the restriction to `M` of an absolute value on `L` lying over `v` also
lies over `v`. -/
instance under_liesOver_of_liesOver {K M L S : Type*} [CommSemiring K] [CommSemiring M] [Semiring L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] [FaithfulSMul K M]
    [FaithfulSMul M L] [FaithfulSMul K L] [PartialOrder S] [Semiring S] {w : AbsoluteValue L S}
    {v : AbsoluteValue K S} [w.LiesOver v] : (w.under M).LiesOver v :=
  (under_liesOver_iff M).mpr ‹_›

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
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue R S) :=
  isNonarchimedean_of_not_isNontrivial (by simp [isNontrivial_iff_ne_trivial])

section CommSemiring

variable {F S : Type*} [CommSemiring F] [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
  [ExistsAddOfLE S] [Archimedean S] {v : AbsoluteValue F S}

/-- In an Archimedean strictly ordered semiring with `ExistsAddOfLE`, if `a ^ n ≤ (n + 1) * M ^ n`
for all `n : ℕ`, then `a ≤ M`. -/
private theorem le_of_forall_pow_le_succ_mul_pow {S : Type*} [Semiring S] [LinearOrder S]
    [IsStrictOrderedRing S] [ExistsAddOfLE S] [Archimedean S] {a M : S}
    (hpow : ∀ n : ℕ, a ^ n ≤ ((n + 1 : ℕ) : S) * M ^ n) : a ≤ M := by
  rcases le_or_gt M 0 with hM0 | hM
  · have h1 := hpow 1
    simp only [pow_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h1
    exact h1.trans (add_le_of_nonpos_right hM0)
  by_contra! hlt
  obtain ⟨d, hd, hxy⟩ := exists_pos_add_of_lt' hlt
  obtain ⟨k, hk⟩ := Archimedean.arch M hd
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hM.not_ge (by simpa [h0] using hk)
  have hstep : (k + 1) • M ≤ k • (M + d) := by
    rw [succ_nsmul, nsmul_add]; exact add_le_add_right hk _
  set n := 4 * k ^ 2 + 4
  have hle : ((k + 1) ^ n : ℕ) * M ^ n ≤ ((k ^ n * (n + 1) : ℕ) : S) * M ^ n := by
    calc ((k + 1) ^ n : ℕ) * M ^ n = ((k + 1) • M) ^ n := by
            rw [nsmul_eq_mul, (Nat.cast_commute _ _).mul_pow, Nat.cast_pow]
      _ ≤ (k • (M + d)) ^ n := pow_le_pow_left₀ (nsmul_nonneg hM.le _) hstep n
      _ = (k ^ n : ℕ) * a ^ n := by
            rw [nsmul_eq_mul, (Nat.cast_commute _ _).mul_pow, Nat.cast_pow, hxy]
      _ ≤ (k ^ n : ℕ) * (((n + 1 : ℕ) : S) * M ^ n) :=
            mul_le_mul_of_nonneg_left (hpow n) (Nat.cast_nonneg _)
      _ = ((k ^ n * (n + 1) : ℕ) : S) * M ^ n := by rw [Nat.cast_mul, mul_assoc]
  have hnat_le : (k + 1) ^ n ≤ k ^ n * (n + 1) :=
    Nat.cast_le.mp (le_of_mul_le_mul_right hle (pow_pos hM n))
  have hchoose : k ^ 2 * (n + 1) < n.choose 2 := by
    rw [Nat.choose_two_right]
    have : 2 * (k ^ 2 * (n + 1)) + 1 < n * (n - 1) := by dsimp [n]; nlinarith
    omega
  have hterm : k ^ (n - 2) * n.choose 2 ≤ (k + 1) ^ n := by
    rw [add_pow]
    simpa [Nat.choose_symm (show 2 ≤ n by omega)] using
      Finset.single_le_sum (f := fun i ↦ k ^ i * 1 ^ (n - i) * n.choose i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (show n - 2 < n + 1 by omega))
  have hlt_nat : k ^ n * (n + 1) < (k + 1) ^ n := by
    calc k ^ n * (n + 1) = k ^ (n - 2) * (k ^ 2 * (n + 1)) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      _ < k ^ (n - 2) * n.choose 2 := Nat.mul_lt_mul_of_pos_left hchoose (pow_pos hkpos _)
      _ ≤ (k + 1) ^ n := hterm
  exact hlt_nat.not_ge hnat_le

/-- An absolute value on a commutative semiring with values in an Archimedean strictly ordered
semiring is nonarchimedean if and only if it is bounded on the natural numbers. -/
theorem isNonarchimedean_iff_bddAbove_range_natCast :
    IsNonarchimedean v ↔ BddAbove (Set.range fun n : ℕ ↦ v n) := by
  refine ⟨fun hv ↦ ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩, fun ⟨B, hB⟩ x y ↦ ?_⟩
  · rcases subsingleton_or_nontrivial F with _ | _
    · simp [Subsingleton.elim (n : F) 0]
    · exact hv.apply_natCast_le_one (by simp) (map_one v)
  rcases subsingleton_or_nontrivial F with _ | _
  · simp [Subsingleton.elim (x + y) 0]
  have hnat (n : ℕ) : v n ≤ 1 := by
    by_contra! hn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hn
    exact hk.not_ge <| by simpa using hB (Set.mem_range_self (n ^ k))
  set M := max (v x) (v y)
  have hM0 : 0 ≤ M := (v.nonneg x).trans (le_max_left _ _)
  refine le_of_forall_pow_le_succ_mul_pow fun n ↦ ?_
  rw [← map_pow, add_pow]
  refine (v.sum_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (M ^ n) fun i hi ↦ ?_).trans_eq (by simp [nsmul_eq_mul])
  rw [map_mul, map_mul, map_pow, map_pow]
  have h1 : v x ^ i * v y ^ (n - i) ≤ M ^ i * M ^ (n - i) :=
    mul_le_mul (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _)
      (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _)
      (pow_nonneg (v.nonneg _) _) (pow_nonneg hM0 _)
  rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)] at h1
  exact (mul_le_mul_of_nonneg_left (hnat _) (mul_nonneg (pow_nonneg (v.nonneg _) _)
    (pow_nonneg (v.nonneg _) _))).trans (by simpa using h1)

/-- An absolute value on a commutative semiring lying over a nonarchimedean absolute value is
nonarchimedean: it agrees with the latter on the natural numbers, where both are therefore bounded
by `1`. -/
theorem isNonarchimedean_of_liesOver {K : Type*} [CommSemiring K] [Algebra K F] [FaithfulSMul K F]
    {u : AbsoluteValue K S} [v.LiesOver u] (hu : IsNonarchimedean u) : IsNonarchimedean v := by
  rcases subsingleton_or_nontrivial F with _ | _
  · exact fun x y ↦ by simp [Subsingleton.elim (x + y) 0]
  refine isNonarchimedean_iff_bddAbove_range_natCast.2 ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
  have : Nontrivial K := (algebraMap K F).domain_nontrivial
  rw [← map_natCast (algebraMap K F), LiesOver.apply_algebraMap u]
  exact hu.apply_natCast_le_one (by simp) (map_one _)

/-- A commutative semiring carrying an archimedean absolute value with values in an Archimedean
strictly ordered semiring has characteristic zero. -/
theorem charZero_of_not_isNonarchimedean (hv : ¬ IsNonarchimedean v) : CharZero F := by
  refine ⟨fun a b hab ↦ ?_⟩
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hred (n : ℕ) : ∃ m : Fin b, (n : F) = (m : ℕ) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < b
      · exact ⟨⟨n, hn⟩, rfl⟩
      · obtain ⟨m, hm⟩ := ih (n - b + a) (by omega)
        refine ⟨m, ?_⟩
        rw [← hm, Nat.cast_add, hab, ← Nat.cast_add, Nat.sub_add_cancel (not_lt.mp hn)]
  refine hv <| isNonarchimedean_iff_bddAbove_range_natCast.mpr <|
    ((Set.finite_range fun m : Fin b ↦ v (m : ℕ)).bddAbove).mono ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨m, hm⟩ := hred n
  exact ⟨m, by dsimp only; rw [hm]⟩

/-- Every absolute value on a commutative semiring of positive characteristic with values in an
Archimedean strictly ordered semiring is nonarchimedean. -/
theorem isNonarchimedean_of_charP (p : ℕ) [CharP F p] [NeZero p] (v : AbsoluteValue F S) :
    IsNonarchimedean v := by
  by_contra hv
  have := charZero_of_not_isNonarchimedean hv
  exact NeZero.ne p (CharP.eq F ‹CharP F p› (CharP.ofCharZero F))

/-- An absolute value on a commutative semiring lying over an absolute value `u` is nonarchimedean
if and only if `u` is nonarchimedean. -/
theorem isNonarchimedean_iff_of_liesOver {K : Type*} [CommSemiring K] [Algebra K F]
    [FaithfulSMul K F] (v : AbsoluteValue F S) (u : AbsoluteValue K S) [v.LiesOver u] :
    IsNonarchimedean v ↔ IsNonarchimedean u :=
  ⟨isNonarchimedean_under_of_liesOver u, isNonarchimedean_of_liesOver⟩

end CommSemiring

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

/-- Every element of the completion at a nonarchimedean absolute value `v` has the same absolute
value as some element of the field. -/
theorem exists_apply_eq_norm_completion {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (z : v.Completion) :
    ∃ a : K, v a = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by simp⟩
  have := hv.isUltrametricDist_completion
  obtain ⟨a, ha⟩ := IsUltrametricDist.exists_norm_eq_of_denseRange (Completion.denseRange_coe v)
    (norm_ne_zero_iff.mpr hz)
  exact ⟨a.ofAbs, by rwa [Completion.norm_coe] at ha⟩

section IsIntegral

variable {F S : Type*} [Ring F] [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
  {v : AbsoluteValue F S}

/-- A nonarchimedean absolute value is bounded by `1` on every element integral over `ℤ`: the
hypothesis of Mathlib's `IsNonarchimedean.apply_le_one_of_isIntegral` on the base `ℤ` holds
automatically. -/
theorem apply_le_one_of_isIntegral_int (hv : IsNonarchimedean v) {x : F} (hx : IsIntegral ℤ x) :
    v x ≤ 1 := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · simp [Subsingleton.elim x 0]
  refine hv.apply_le_one_of_isIntegral (fun r ↦ ?_) hx
  simpa using hv.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v) (n := r)

end IsIntegral

section nonarchRpow

variable {R : Type*} [Semiring R] (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v) {t : ℝ}
  (ht : 0 < t)

/-- The `t`-th power `x ↦ v x ^ t` of a nonarchimedean absolute value `v`, for `t > 0`, as an
absolute value. The strong triangle inequality is what makes it subadditive; for an archimedean
`v` and `t > 1` it is in general not an absolute value. -/
noncomputable def nonarchRpow : AbsoluteValue R ℝ :=
  v.rpow ht fun _ _ ↦ (hv.rpow v.nonneg ht.le).add_le fun _ ↦ Real.rpow_nonneg (v.nonneg _) t

@[simp]
theorem nonarchRpow_apply (x : R) : v.nonarchRpow hv ht x = v x ^ t :=
  v.rpow_apply ht _ x

/-- A real power of a nonarchimedean absolute value is nonarchimedean. -/
theorem isNonarchimedean_nonarchRpow : IsNonarchimedean (v.nonarchRpow hv ht) := fun x y ↦ by
  simpa using hv.rpow v.nonneg ht.le x y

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

end nonarchRpow

/-- Real powers of nonarchimedean absolute values preserve lying over: if `w` lies over `u`, then
`w ^ t` lies over `u ^ t`. -/
theorem liesOver_nonarchRpow {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    [FaithfulSMul K L] {w : AbsoluteValue L ℝ} {u : AbsoluteValue K ℝ} [w.LiesOver u]
    (hw : IsNonarchimedean w) (hu : IsNonarchimedean u) {t : ℝ} (ht : 0 < t) :
    (w.nonarchRpow hw ht).LiesOver (u.nonarchRpow hu ht) := by
  refine ⟨ext fun x ↦ ?_⟩
  simp [under_def, LiesOver.apply_algebraMap u]

/-- In an Archimedean linearly ordered semiring with `ExistsAddOfLE`, no element `r > 1` with a
right inverse `s` can have every power `r ^ m` satisfy a polynomial-degree bound
`(r ^ m) ^ d ≤ ∑ i < d, (r ^ m) ^ i`. -/
private theorem not_forall_exists_pow_le_sum_range {S : Type*} [Semiring S] [LinearOrder S]
    [IsOrderedRing S] [ExistsAddOfLE S] [Archimedean S] {r s : S} (hr : 1 < r)
    (hrs : r * s = 1) (hpoly : ∀ m : ℕ, ∃ d : ℕ, (r ^ m) ^ d ≤ ∑ i ∈ Finset.range d, (r ^ m) ^ i) :
    False := by
  have hs0 : 0 ≤ s := by
    by_contra! hs
    have h10 : (1 : S) ≤ 0 :=
      hrs ▸ (mul_le_mul_of_nonneg_left hs.le (zero_le_one.trans hr.le)).trans_eq (mul_zero r)
    exact (zero_le_one.trans_lt hr).not_ge
      (by simpa using mul_le_mul_of_nonneg_right h10 (zero_le_one.trans hr.le))
  obtain ⟨d, hd, rfl⟩ := exists_pos_add_of_lt' hr
  have h12 : (1 : S) < 2 := lt_of_le_of_ne one_le_two fun h12 ↦ by
    have hd2 (n : ℕ) (hn : 1 ≤ n) : n • d = d := Nat.le_induction (by simp)
      (fun _ _ ih ↦ by rw [succ_nsmul, ih, ← two_mul, ← h12, one_mul]) n hn
    obtain ⟨n, hn⟩ := Archimedean.arch ((1 + d) * (1 + d)) hd
    rcases n.eq_zero_or_pos with rfl | hn0
    · exact (zero_le_one.trans_lt hr).not_ge
        ((le_mul_of_one_le_left (zero_le_one.trans hr.le) hr.le).trans (by simpa using hn))
    · have hmul := mul_le_mul_of_nonneg_right
        ((hd2 n hn0 ▸ hn).trans (le_add_of_nonneg_left zero_le_one)) hs0
      rw [mul_assoc, hrs, mul_one] at hmul; exact hr.not_ge hmul
  have hmul_pow {a b : S} (hab : a * b = 1) (m : ℕ) : a ^ m * b ^ m = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a b, hab, one_mul, ih]
  have hbern (m : ℕ) : 1 + m • d ≤ (1 + d) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, ← add_assoc, pow_succ, mul_add, mul_one]
      exact add_le_add ih (le_mul_of_one_le_left hd.le (one_le_pow₀ hr.le))
  obtain ⟨m, hm⟩ := Archimedean.arch (2 : S) hd
  set R := (1 + d) ^ m
  have hR3 : (3 : S) ≤ R :=
    (show (3 : S) = 1 + 2 by norm_num).le.trans ((add_le_add_right hm 1).trans (hbern m))
  have hgeom (n : ℕ) : 2 * ∑ i ∈ Finset.range n, R ^ i + 1 ≤ R ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, add_right_comm]
      calc 2 * ∑ i ∈ Finset.range n, R ^ i + 1 + 2 * R ^ n
          ≤ 3 * R ^ n := (add_le_add_left ih _).trans_eq (by rw [← one_add_mul]; norm_num)
        _ ≤ R ^ (n + 1) := (pow_succ' R n).symm ▸
            mul_le_mul_of_nonneg_right hR3 (pow_nonneg (pow_nonneg (zero_le_one.trans hr.le) m) n)
  obtain ⟨k, hk⟩ := hpoly m
  have hfin := mul_le_mul_of_nonneg_right
    ((add_le_add_left (mul_le_mul_of_nonneg_left hk zero_le_two) 1).trans (hgeom k))
    (pow_nonneg (pow_nonneg hs0 m) k)
  rw [add_mul, mul_assoc, hmul_pow (hmul_pow hrs m) k, mul_one, one_mul] at hfin
  exact h12.not_ge ((le_add_of_nonneg_right (pow_nonneg (pow_nonneg hs0 m) k)).trans hfin)

/-- For an algebraic `K`-algebra `L` and an absolute value `w` lying over a trivial `u` into an
Archimedean partially ordered semiring, a minimal-degree annihilating polynomial of `y ≠ 0` has
nonzero constant term, yielding `z` with `w y * w z = 1`. -/
private theorem exists_apply_mul_eq_one_of_not_isNontrivial {K L S : Type*} [CommRing K] [Ring L]
    [Algebra K L] [FaithfulSMul K L] [Algebra.IsAlgebraic K L] [Semiring S] [PartialOrder S]
    [IsOrderedRing S] [Archimedean S] (w : AbsoluteValue L S)
    {u : AbsoluteValue K S} [w.LiesOver u] (hu : ¬ u.IsNontrivial) {y : L} (hy : y ≠ 0) :
    ∃ z : L, w y * w z = 1 := by
  classical
  rcases subsingleton_or_nontrivial S with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nontrivial L := ⟨⟨y, 0, hy⟩⟩
  have : Nontrivial K := (algebraMap K L).domain_nontrivial
  have hu_eq {k : K} (hk : k ≠ 0) : u k = 1 := u.not_isNontrivial_iff.mp hu k hk
  have hex : ∃ n, ∃ q : Polynomial K, q ≠ 0 ∧ q.natDegree = n ∧ Polynomial.aeval y q = 0 :=
    let ⟨q, hq, hqe⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) y; ⟨q.natDegree, q, hq, rfl, hqe⟩
  obtain ⟨q, hq, hqdeg, hqe⟩ := Nat.find_spec hex
  have hq0 : q.coeff 0 ≠ 0 := fun hc0 ↦ by
    have hdiv : Polynomial.X * q.divX = q := by simpa [hc0] using Polynomial.X_mul_divX_add q
    have hdiv_ne : q.divX ≠ 0 := fun h0 ↦ hq (by rw [← hdiv, h0, mul_zero])
    have hdiv_deg : q.divX.natDegree < Nat.find hex := by
      rw [← hqdeg]; conv_rhs => rw [← hdiv]
      rw [Polynomial.natDegree_X_mul hdiv_ne]; exact Nat.lt_succ_self _
    have hmul0 : w y * w (Polynomial.aeval y q.divX) = 0 := by
      calc w y * w (Polynomial.aeval y q.divX)
          = w (Polynomial.aeval y (Polynomial.X * q.divX)) := by simp [map_mul]
        _ = 0 := by rw [hdiv, hqe, map_zero]
    have haev0 : Polynomial.aeval y q.divX = 0 := by
      by_contra hne
      obtain ⟨m, hm⟩ := Archimedean.arch (1 : S) (w.pos hy)
      obtain ⟨n, hn⟩ := Archimedean.arch (1 : S) (w.pos hne)
      have h10 : (1 : S) ≤ 0 := calc (1 : S) = 1 * 1 := (one_mul 1).symm
        _ ≤ (m • w y) * (n • w (Polynomial.aeval y q.divX)) :=
            mul_le_mul hm hn zero_le_one (nsmul_nonneg (w.nonneg y) m)
        _ = (m * n) • (w y * w (Polynomial.aeval y q.divX)) := by
            rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, mul_assoc,
              ← mul_assoc (w y), ← (Nat.cast_commute n (w y)).eq, mul_assoc, ← mul_assoc]
        _ = 0 := by rw [hmul0, smul_zero]
      exact zero_lt_one.not_ge h10
    exact Nat.find_min hex hdiv_deg ⟨q.divX, hdiv_ne, rfl, haev0⟩
  have hsplit : y * Polynomial.aeval y q.divX = algebraMap K L (-q.coeff 0) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left <| by
      have h := congrArg (Polynomial.aeval y) (Polynomial.X_mul_divX_add q)
      rwa [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqe] at h
  refine ⟨Polynomial.aeval y q.divX, ?_⟩
  rw [← map_mul, hsplit, LiesOver.apply_algebraMap u, hu_eq (neg_ne_zero.mpr hq0)]

/-- An absolute value on an algebraic algebra over a commutative ring, with values in an
Archimedean linearly ordered semiring, is nontrivial if and only if its restriction to the base
is. -/
theorem isNontrivial_iff_of_liesOver {K L S : Type*} [CommRing K] [Ring L] [Algebra K L]
    [FaithfulSMul K L] [Algebra.IsAlgebraic K L] [Semiring S] [LinearOrder S] [IsOrderedRing S]
    [ExistsAddOfLE S] [Archimedean S] (w : AbsoluteValue L S) (u : AbsoluteValue K S)
    [w.LiesOver u] :
    w.IsNontrivial ↔ u.IsNontrivial := by
  refine ⟨fun ⟨x₀, hx₀, hx₀1⟩ ↦ ?_, fun ⟨k, hk, hk1⟩ ↦
    ⟨algebraMap K L k, by rwa [map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K L)],
      by rwa [LiesOver.apply_algebraMap u]⟩⟩
  by_contra hu
  have hu_eq {k : K} (hk : k ≠ 0) : u k = 1 := u.not_isNontrivial_iff.mp hu k hk
  have hu_le (k : K) : u k ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact (hu_eq hk).le
  have : Nontrivial S := ⟨⟨w x₀, 1, hx₀1⟩⟩
  have : Nontrivial L := ⟨⟨x₀, 0, hx₀⟩⟩
  have : Nontrivial K := (algebraMap K L).domain_nontrivial
  have hw_pow (z : L) (m : ℕ) : w (z ^ m) = w z ^ m := by
    induction m with
    | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap K L), LiesOver.apply_algebraMap u,
        hu_eq one_ne_zero]
    | succ m ih => rw [pow_succ, map_mul, ih, pow_succ]
  have hneg (z : L) : w (-z) = w z := by
    have : -z = algebraMap K L (-1) * z := by simp
    rw [this, map_mul, LiesOver.apply_algebraMap u, hu_eq (neg_ne_zero.mpr one_ne_zero), one_mul]
  have hpoly (y : L) : ∃ d : ℕ, w y ^ d ≤ ∑ i ∈ Finset.range d, w y ^ i := by
    obtain ⟨q, hq, hqe⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) y
    refine ⟨q.natDegree, ?_⟩
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hqe
    have h1 := congrArg w hqe.symm
    rw [hneg, Algebra.smul_def, map_mul, LiesOver.apply_algebraMap u, ← Polynomial.leadingCoeff,
      hu_eq (Polynomial.leadingCoeff_ne_zero.mpr hq), one_mul, hw_pow] at h1
    refine h1.le.trans ((w.sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
    rw [Algebra.smul_def, map_mul, LiesOver.apply_algebraMap u, hw_pow]
    exact mul_le_of_le_one_left (pow_nonneg (w.nonneg y) i) (hu_le _)
  obtain ⟨z₀, hz₀⟩ := exists_apply_mul_eq_one_of_not_isNontrivial w hu hx₀
  rcases hx₀1.lt_or_gt with hlt | hgt
  · have hz₀gt : 1 < w z₀ := lt_of_not_ge fun hle ↦
      hlt.not_ge (hz₀ ▸ mul_le_of_le_one_right (w.nonneg x₀) hle)
    obtain ⟨z₁, hz₁⟩ := exists_apply_mul_eq_one_of_not_isNontrivial w hu
      (w.ne_zero_iff.mp (zero_lt_one.trans hz₀gt).ne')
    exact not_forall_exists_pow_le_sum_range hz₀gt hz₁ fun m ↦ by
      simpa [hw_pow] using hpoly (z₀ ^ m)
  · exact not_forall_exists_pow_le_sum_range hgt hz₀ fun m ↦ by
      simpa [hw_pow] using hpoly (x₀ ^ m)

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
