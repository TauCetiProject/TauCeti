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
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.Analysis.AbsoluteValue.LiesOver

import Mathlib.Analysis.Normed.Unbundled.IsPowMulTrivial
import TauCeti.Algebra.Order.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.AbsoluteValue.Rpow
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Nonarchimedean absolute values

Facts about nonarchimedean absolute values, their extensions (`AbsoluteValue.LiesOver`), their
completions, and their real powers. They are what is needed to describe the absolute values of a
finite extension of number fields lying over a finite place without passing to a completion: such
an absolute value is bounded on `ℤ`, hence nonarchimedean and bounded by `1` on the ring of
integers, and it is a real power, with exponent the inverse of a local degree, of the absolute
value of a finite place of the extension.

* For values in an Archimedean linearly ordered strictly ordered semiring with `ExistsAddOfLE`, an
  absolute value on a commutative semiring lying over another is nonarchimedean if and only if the
  base absolute value is (`AbsoluteValue.isNonarchimedean_iff_of_liesOver`, with implications
  `AbsoluteValue.isNonarchimedean_of_liesOver` and
  `AbsoluteValue.isNonarchimedean_under_of_liesOver`). This rests on the boundedness criterion
  `AbsoluteValue.isNonarchimedean_iff_bddAbove_range_natCast` of
  `TauCeti.Algebra.Order.AbsoluteValue.Nonarchimedean`. Being nonarchimedean is also preserved by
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
  lying over the corresponding power of the restriction of `v`
  (`AbsoluteValue.under_nonarchRpow`). For an archimedean absolute value only `t ≤ 1` works in
  general; the example at the end of the file checks that `|·| ^ 2` on `ℚ` is not an absolute value.
* `AbsoluteValue.isNonarchimedean_comp` and `AbsoluteValue.isNonarchimedean_comp_iff_of_surjective`:
  the restriction of a nonarchimedean absolute value along an injective ring homomorphism is
  nonarchimedean, and along a bijective ring homomorphism the pullback is nonarchimedean if and
  only if the original absolute value is.
* `IsUltrametricDist.isNonarchimedean_toAbsoluteValue_norm`: the multiplicative norm of an
  ultrametric normed ring is a nonarchimedean absolute value;
  `NormedField.isNonarchimedean_toAbsoluteValue`: the same for the bundled absolute value
  `NormedField.toAbsoluteValue` of a normed field.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Chapter 1.
-/

public section

namespace AbsoluteValue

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

section CommSemiring

variable {F S : Type*} [CommSemiring F] [Semiring S] [LinearOrder S] [IsStrictOrderedRing S]
  [ExistsAddOfLE S] [Archimedean S] {v : AbsoluteValue F S}

/-- An absolute value on a commutative semiring, with values in an Archimedean linearly ordered
strictly ordered semiring with `ExistsAddOfLE`, lying over a nonarchimedean absolute value is
nonarchimedean. -/
theorem isNonarchimedean_of_liesOver {K : Type*} [CommSemiring K] [Algebra K F] [FaithfulSMul K F]
    {u : AbsoluteValue K S} [v.LiesOver u] (hu : IsNonarchimedean u) : IsNonarchimedean v := by
  refine isNonarchimedean_iff_bddAbove_range_natCast.mpr ?_
  simpa only [← map_natCast (algebraMap K F), LiesOver.apply_algebraMap u] using
    bddAbove_range_natCast_of_isNonarchimedean hu

/-- An absolute value on a commutative semiring, with values in an Archimedean linearly ordered
strictly ordered semiring with `ExistsAddOfLE`, lying over an absolute value `u` is nonarchimedean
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

/-- For `0 < t`, the `t`-th power of a nonarchimedean absolute value is nonarchimedean. -/
@[simp]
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

/-- For `0 < t`, restricting the `t`-th power of a nonarchimedean absolute value to the base of an
algebra is the same as raising the restriction to the power `t`. -/
@[simp]
theorem under_nonarchRpow {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    [FaithfulSMul K L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {t : ℝ} (ht : 0 < t) :
    (w.nonarchRpow hw ht).under K =
      (w.under K).nonarchRpow (isNonarchimedean_under_of_liesOver _ hw) ht := by
  ext x
  simp only [under_apply, nonarchRpow_apply]

/-- Positive real powers of nonarchimedean absolute values preserve lying over: if `w` lies over `u`
and `0 < t`, then `w ^ t` lies over `u ^ t`. -/
theorem liesOver_nonarchRpow {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
    [FaithfulSMul K L] {w : AbsoluteValue L ℝ} {u : AbsoluteValue K ℝ} [w.LiesOver u]
    (hw : IsNonarchimedean w) {t : ℝ} (ht : 0 < t) :
    (w.nonarchRpow hw ht).LiesOver
      (u.nonarchRpow (isNonarchimedean_under_of_liesOver u hw) ht) :=
  ⟨by simp only [under_nonarchRpow, LiesOver.under_eq w u]⟩

end AbsoluteValue

/-- The multiplicative norm of an ultrametric normed ring, as an absolute value, is
nonarchimedean. -/
theorem IsUltrametricDist.isNonarchimedean_toAbsoluteValue_norm {R : Type*} [NormedRing R]
    [NormMulClass R] [IsUltrametricDist R] :
    IsNonarchimedean (IsAbsoluteValue.toAbsoluteValue (norm : R → ℝ)) := fun x y ↦ by
  simpa only [IsAbsoluteValue.toAbsoluteValue_apply] using isNonarchimedean_norm x y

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
