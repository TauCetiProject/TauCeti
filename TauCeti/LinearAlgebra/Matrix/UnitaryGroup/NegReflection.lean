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

Over any ring with involution, the negative of an element of the unitary group of a form is again
in it, so every `ε` in the unitary group has the partner `δ = −ε⁻¹` with `δ ε = −1`.

## Main results

* `Matrix.unitaryGroupOf.isNegReflection_neg_val_reflection`: for `B (u, u) ≠ 0`, `-R` is a
  negative reflection.
* `Matrix.unitaryGroupOf.posDef_mul_neg_val_reflection`: `H (-R)` is positive definite when
  `B (u, u) > 0` and `B (y, y) < 0` for every `y ≠ 0` with `B (u, y) = 0`.
* `Matrix.unitaryGroupOf.exists_mul_eq_neg_one`: over any ring with involution, every `ε` in
  the unitary group of a form has a `δ` in it with `δ ε = −1`, namely `δ = −ε⁻¹`.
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

/-- For every element `ε` of the unitary group of a form, `δ = −ε⁻¹` lies in the unitary group and
satisfies `δ ε = −1`. -/
theorem exists_mul_eq_neg_one {R : Type*} [Ring R] [StarRing R] {A : Matrix n n R}
    (ε : unitaryGroupOf A) :
    ∃ δ : unitaryGroupOf A, ((δ : GL n R) : Matrix n n R) * ((ε : GL n R) : Matrix n n R) = -1 := by
  refine ⟨⟨-(ε : GL n R)⁻¹, ?_⟩, ?_⟩
  · have h := (ε⁻¹).property
    rw [mem_unitaryGroupOf_iff] at h ⊢
    simpa [Units.val_neg] using h
  · simp [Units.val_neg]

end Matrix.unitaryGroupOf
