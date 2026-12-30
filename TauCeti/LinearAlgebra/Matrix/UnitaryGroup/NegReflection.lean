/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Reflection
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The negative of the reflection in a vector

Let `K` be a field with an involution `star`, `H` a Hermitian matrix over `K` with form
`B (x, y) = star x ⬝ᵥ H *ᵥ y`, and `u` a vector with `B (u, u) ≠ 0`. The reflection `R` in `u`
(`Matrix.unitaryGroupOf.reflection`, the matrix `1 - (2 / B (u, u)) u (uᴴ H)`) is `-1` on the line
of `u` and `1` on its orthogonal complement for `B`, so its negative `-R` is `1` on the line and
`-1` on the complement. This file shows that `-R` is a negative reflection in the sense of
`Matrix.IsNegReflection`, and that over a star-ordered field `H (-R)` is positive definite when
`B (u, u) > 0` and `B` is negative on the nonzero vectors orthogonal to `u`. The last is the
condition on `J` in the definition of signed frames (`TauCeti.IsSignedFrame`).

When `B (u, u) = 0` the reflection is `1` (as `2 / 0 = 0` in Lean), and `-R = -1` is not a
negative reflection unless `2 = 0`; the statement that needs `B (u, u) ≠ 0` says so.

## Main results

* `Matrix.unitaryGroupOf.isNegReflection_neg_val_reflection`: for `B (u, u) ≠ 0`, `-R` is a
  negative reflection.
* `Matrix.unitaryGroupOf.posDef_mul_neg_val_reflection`: `H (-R)` is positive definite when
  `B (u, u) > 0` and `B (y, y) < 0` for every `y ≠ 0` with `B (u, y) = 0`.
* `Matrix.unitaryGroupOf.dotProduct_mulVec_neg_of_posDef_mul_neg_val_reflection`: if `H (-R)`
  is positive definite, then `B (y, y) < 0` for every `y ≠ 0` with `B (u, y) = 0`.
* `Matrix.IsNegReflection.exists_eq_neg_val_reflection`: a partial converse in characteristic
  other than `2`. A negative reflection `J` with `H J` positive definite is `-R` for the
  reflection `R` in a vector `u` with `B (u, u) > 0`; negativity of `B` on the orthogonal
  complement of `u` is not part of the conclusion.

## References

* `Matrix.IsNegReflection.exists_eq_neg_val_reflection` is adapted from
  `New.Variety.exists_eq_formReflection` in `src/Lib/Shimura/Uniformisation/BallModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), stated there for
  complex matrices.
-/

public section

namespace Matrix.unitaryGroupOf

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K] {H : Matrix n n K}

/-- For `uᴴ H u ≠ 0`, the negative `-R` of the reflection `R` in `u` for the Hermitian matrix
`H` is a negative reflection: `-R = vecMulVec u w - 1` with `w = (2 / uᴴ H u) • (uᴴ H)` and
`w ⬝ᵥ u = 2`. -/
theorem isNegReflection_neg_val_reflection (hH : H.IsHermitian) {u : n → K}
    (ha : star u ⬝ᵥ H *ᵥ u ≠ 0) :
    (-((reflection hH u : GL n K) : Matrix n n K)).IsNegReflection := by
  rw [val_reflection, neg_sub, ← vecMulVec_smul]
  exact isNegReflection_iff.mpr
    ⟨u, _, by rw [smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul, div_mul_cancel₀ _ ha], rfl⟩

/-- **Positivity of `H (-R)`.** Over a star-ordered field, let `H` be Hermitian, `uᴴ H u > 0`,
and `yᴴ H y < 0` for every `y ≠ 0` with `uᴴ H y = 0`. Then `H (-R)` is positive definite, for
`R` the reflection in `u`. -/
theorem posDef_mul_neg_val_reflection [PartialOrder K] [StarOrderedRing K]
    (hH : H.IsHermitian) {u : n → K} (hu : 0 < star u ⬝ᵥ H *ᵥ u)
    (hneg : ∀ y ≠ 0, star u ⬝ᵥ H *ᵥ y = 0 → star y ⬝ᵥ H *ᵥ y < 0) :
    (H * -((reflection hH u : GL n K) : Matrix n n K)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.mul_neg]; exact (isHermitian_mul_val_reflection hH u).neg) fun x hx ↦ ?_
  have ha : star u ⬝ᵥ H *ᵥ u ≠ 0 := hu.ne'
  -- write `x = c u + y` with `uᴴ H y = 0`; then `-R x = c u - y` and
  -- `xᴴ H (-R) x = star c * (uᴴ H u) * c - yᴴ H y`
  obtain ⟨c, y, huy, rfl⟩ : ∃ (c : K) (y : n → K), star u ⬝ᵥ H *ᵥ y = 0 ∧ x = c • u + y := by
    obtain ⟨y, huy, -, hxy⟩ := exists_comp_dotProduct_mulVec_eq_zero_and_eq_add_smul
      (σ := starRingEnd K) (Q := H) (v := u) (by rwa [TauCeti.starRingEnd_comp_eq_star]) x
    rw [TauCeti.starRingEnd_comp_eq_star] at huy
    exact ⟨_, y, huy, hxy.trans (add_comm _ _)⟩
  have hyu : star y ⬝ᵥ H *ᵥ u = 0 := by
    rw [← hH.star_dotProduct_mulVec_comm, huy, star_zero]
  have hJ : -((reflection hH u : GL n K) : Matrix n n K) *ᵥ (c • u + y) = c • u - y := by
    rw [neg_mulVec, mulVec_add, mulVec_smul, reflection_mulVec_self hH u ha,
      reflection_mulVec_of_dotProduct_eq_zero hH u huy]
    module
  have hval : star (c • u + y) ⬝ᵥ (H * -((reflection hH u : GL n K) : Matrix n n K)) *ᵥ
      (c • u + y) = star c * (star u ⬝ᵥ H *ᵥ u) * c - star y ⬝ᵥ H *ᵥ y := by
    rw [← mulVec_mulVec, hJ, star_add, star_smul]
    simp only [mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, huy, hyu, smul_eq_mul, mul_zero]
    ring
  rw [hval]
  rcases eq_or_ne y 0 with rfl | hy0
  · have hc0 : c ≠ 0 := by
      rintro rfl
      exact hx (by rw [zero_smul, add_zero])
    rw [star_zero, zero_dotProduct, sub_zero]
    exact star_left_conjugate_pos hu (IsRegular.of_ne_zero hc0)
  · exact sub_pos.mpr ((hneg y hy0 huy).trans_le (star_left_conjugate_nonneg hu.le c))

/-- If `H (-R)` is positive definite for the reflection `R` in `u`, then the form of `H`
is negative on the nonzero vectors orthogonal to `u`. -/
theorem dotProduct_mulVec_neg_of_posDef_mul_neg_val_reflection [PartialOrder K] [AddLeftMono K]
    (hH : H.IsHermitian) {u y : n → K}
    (hpos : (H * -((reflection hH u : GL n K) : Matrix n n K)).PosDef)
    (hy : y ≠ 0) (huy : star u ⬝ᵥ H *ᵥ y = 0) : star y ⬝ᵥ H *ᵥ y < 0 := by
  have h := hpos.dotProduct_mulVec_pos hy
  rw [← mulVec_mulVec, neg_mulVec, reflection_mulVec_of_dotProduct_eq_zero hH u huy, mulVec_neg,
    dotProduct_neg, neg_pos] at h
  exact h

end Matrix.unitaryGroupOf

namespace Matrix.IsNegReflection

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K]

/-- **Negative reflections with a positive form.** Let `H` be Hermitian and `J` a negative
reflection with `H J` positive definite. Then `J = -R` for the reflection `R` in a vector `u` with
`uᴴ H u > 0` (`Matrix.unitaryGroupOf.reflection`). The field must have characteristic other than
`2`. This is a partial converse of `Matrix.unitaryGroupOf.posDef_mul_neg_val_reflection`: it does
not conclude that `B` is negative on the nonzero vectors orthogonal to `u`. -/
theorem exists_eq_neg_val_reflection [PartialOrder K] [NeZero (2 : K)]
    {H J : Matrix n n K} (hH : H.IsHermitian) (hJ : J.IsNegReflection)
    (hHJ : (H * J).PosDef) :
    ∃ u : n → K, 0 < star u ⬝ᵥ H *ᵥ u ∧
      J = -((unitaryGroupOf.reflection hH u : GL n K) : Matrix n n K) := by
  -- write `J = u wᵀ - 1` with `w ⬝ᵥ u = 2`, so that `J u = u`
  obtain ⟨u, w, hwu, rfl⟩ := isNegReflection_iff.mp hJ
  have hJ (x : n → K) : (vecMulVec u w - 1) *ᵥ x = (w ⬝ᵥ x) • u - x := by
    simp [sub_mulVec, vecMulVec_mulVec]
  have hfix : (vecMulVec u w - 1) *ᵥ u = u := by
    rw [hJ, hwu, two_smul, add_sub_cancel_right]
  have hu : u ≠ 0 := by
    rintro rfl
    exact two_ne_zero (hwu.symm.trans (dotProduct_zero w))
  have hpos : 0 < star u ⬝ᵥ H *ᵥ u := by
    simpa only [← mulVec_mulVec, hfix] using hHJ.dotProduct_mulVec_pos hu
  -- `H J` and `H` are Hermitian and `J u = u`, so `H (u, J x) = H (u, x)`
  have hsymm (x : n → K) : star u ⬝ᵥ H *ᵥ ((vecMulVec u w - 1) *ᵥ x) = star u ⬝ᵥ H *ᵥ x := by
    have h := hHJ.isHermitian.star_dotProduct_mulVec_comm x u
    simp only [← mulVec_mulVec, hfix] at h
    rw [← h, hH.star_dotProduct_mulVec_comm]
  -- expanding `J x`, this is `(w ⬝ᵥ x) H (u, u) = 2 H (u, x)`
  have hexp (x : n → K) : w ⬝ᵥ x * star u ⬝ᵥ H *ᵥ u = 2 * star u ⬝ᵥ H *ᵥ x := by
    have h := hsymm x
    simp only [hJ, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
    linear_combination h
  have hw : w = (2 / (star u ⬝ᵥ H *ᵥ u)) • (star u ᵥ* H) := by
    refine dotProduct_eq _ _ fun x ↦ ?_
    rw [smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', hexp]
  refine ⟨u, hpos, ?_⟩
  rw [unitaryGroupOf.val_reflection, neg_sub, ← vecMulVec_smul, hw]

end Matrix.IsNegReflection
