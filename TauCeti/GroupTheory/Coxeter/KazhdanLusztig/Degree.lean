/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.RConditions
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Degree and monicity of R-polynomials

Any family satisfying `TauCeti.RConditions` (Bruhat support, diagonal one, and the
right-descent recursion) is monic of degree `ℓ(v) - ℓ(u)` on a comparable pair
`u ≤ v`. Together with the support condition, this shows that its nonvanishing
locus is exactly Bruhat order. The argument uses the lifting property: in an ascent step the
`(q - 1) R(u, vs)` summand has the required leading term, while
`q R(us, vs)` has smaller degree or vanishes. With the constant coefficient
`(-1) ^ (ℓ(v) - ℓ(u))`, monicity shows that the R-polynomial of a Bruhat interval of length one
is `q - 1` (`TauCeti.RConditions.eq_X_sub_one`).

These results apply to `TauCeti.RConditions`; they do not assert existence of
the polynomial family.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
Proposition 5.1.3.
-/

public section

open Polynomial

namespace TauCeti.RConditions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {R : W → W → ℤ[X]} (hR : TauCeti.RConditions cs R)

include hR

/-- On comparable endpoints an R-polynomial is monic of degree the length difference. -/
theorem isMonicOfDegree {u v : W} (huv : cs.BruhatLE u v) :
    (R u v).IsMonicOfDegree (cs.length v - cs.length u) := by
  induction v using cs.induction_on_rightDescent generalizing u with
  | one =>
    obtain rfl := cs.bruhatLE_one_iff.mp huv
    simp [hR.diagonal]
  | step v i hi ih =>
    have hvlen := cs.isRightDescent_iff.mp hi
    by_cases hu : cs.IsRightDescent u i
    · have hus := cs.isRightDescent_iff_not_isRightDescent_mul.mp hu
      have hsub := (huv.mul_simple_of_isRightDescent i hi).bruhatLE_mul_simple hus
      have hulen := cs.isRightDescent_iff.mp hu
      rw [hR.descent u v i hi hu]
      convert ih hsub using 1; omega
    · have hsub := huv.bruhatLE_mul_simple hu
      have hle := hsub.length_le
      have hulen := cs.not_isRightDescent_iff.mp hu
      have hd : cs.length v - cs.length u =
          1 + (cs.length (v * cs.simple i) - cs.length u) := by omega
      have htail := (isMonicOfDegree_X_sub_one (1 : ℤ)).mul (ih hsub)
      simp only [C_1] at htail
      rw [hR.ascent u v i hi hu, hd]
      apply htail.add_left
      by_cases hus : cs.BruhatLE (u * cs.simple i) (v * cs.simple i)
      · have hsmall := ih hus
        rw [natDegree_X_mul hsmall.ne_zero, hsmall.natDegree_eq]
        have := hus.length_le
        omega
      · rw [hR.zero_of_not_bruhatLE _ _ hus, mul_zero, natDegree_zero]
        omega

/-- The degree of an R-polynomial on a Bruhat interval is the length difference. -/
theorem natDegree {u v : W} (huv : cs.BruhatLE u v) :
    (R u v).natDegree = cs.length v - cs.length u :=
  (hR.isMonicOfDegree huv).natDegree_eq

/-- R-polynomials on comparable endpoints are monic. -/
theorem monic {u v : W} (huv : cs.BruhatLE u v) : (R u v).Monic :=
  (hR.isMonicOfDegree huv).monic

/-- On a Bruhat interval of length one, an R-polynomial is `q - 1`. -/
theorem eq_X_sub_one {u v : W} (huv : cs.BruhatLE u v) (hlen : cs.length v - cs.length u = 1) :
    R u v = X - 1 := by
  have hmon := hR.isMonicOfDegree huv
  rw [hmon.monic.eq_X_add_C (hmon.natDegree_eq.trans hlen), hR.coeff_zero huv, hlen]
  simp [sub_eq_add_neg]

/-- Nonvanishing of an R-polynomial characterizes Bruhat order. -/
theorem ne_zero_iff (u v : W) : R u v ≠ 0 ↔ cs.BruhatLE u v := by
  constructor
  · exact fun h => Classical.byContradiction fun huv => h (hR.zero_of_not_bruhatLE u v huv)
  · exact fun huv => (hR.monic huv).ne_zero

/-- An R-polynomial vanishes exactly outside Bruhat order. -/
theorem eq_zero_iff (u v : W) : R u v = 0 ↔ ¬cs.BruhatLE u v := by
  simpa only [not_not] using not_congr (hR.ne_zero_iff u v)

end TauCeti.RConditions
