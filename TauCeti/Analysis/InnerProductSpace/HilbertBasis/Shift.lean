/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Isometry
public import TauCeti.Analysis.Normed.Lp.Shift

/-!
# The unilateral shift of a Hilbert basis

A Hilbert basis `b` indexed by `ℕ` has a unilateral shift `S`, the isometry `b n ↦ b (n + 1)`. Its
adjoint is the backward shift, which kills `b 0` and sends `b (n + 1)` to `b n`. So `S* S = 1`,
while `1 - S S*` is the rank-one projection onto the line of `b 0`. For the standard basis of
`ℓ²(ℕ, 𝕜)`, `S` is the right shift `lp.rightShift`.

That `S` is a Fredholm operator of index `-1` is proved in `TauCeti.Analysis.Fredholm.HilbertBasis`.

## Main declarations

* `HilbertBasis.unilateralShift`: the shift `b n ↦ b (n + 1)` of a Hilbert basis indexed by `ℕ`.
* `HilbertBasis.eq_unilateralShift_iff`: it is the only continuous linear map with these values.
* `HilbertBasis.one_sub_unilateralShift_mul_star_self`: `1 - S S*` is the rank-one projection onto
  the line of `b 0`.
* `HilbertBasis.unilateralShift_default`: on `ℓ²(ℕ, 𝕜)` the right shift is the unilateral shift of
  the standard Hilbert basis.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped lp

namespace HilbertBasis

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  (b : HilbertBasis ℕ 𝕜 E)

/-- The **unilateral shift** of a Hilbert basis indexed by `ℕ`: the isometry `b n ↦ b (n + 1)`. -/
def unilateralShift : E →L[𝕜] E :=
  (b.linearIsometryOfOrthonormal
    (b.orthonormal.comp Nat.succ Nat.succ_injective)).toContinuousLinearMap

/-- The unilateral shift is the isometry `b n ↦ b (Nat.succ n)` of
`HilbertBasis.linearIsometryOfOrthonormal`. -/
theorem unilateralShift_def :
    b.unilateralShift = (b.linearIsometryOfOrthonormal
      (b.orthonormal.comp Nat.succ Nat.succ_injective)).toContinuousLinearMap :=
  (rfl)

/-- The unilateral shift sends `b n` to `b (n + 1)`. -/
@[simp]
theorem unilateralShift_apply_self (n : ℕ) : b.unilateralShift (b n) = b (n + 1) :=
  b.linearIsometryOfOrthonormal_apply_self _ n

/-- The unilateral shift is the only continuous linear map sending each `b n` to `b (n + 1)`. -/
theorem eq_unilateralShift_iff {T : E →L[𝕜] E} :
    T = b.unilateralShift ↔ ∀ n, T (b n) = b (n + 1) :=
  ⟨fun h n ↦ h ▸ b.unilateralShift_apply_self n, b.eq_linearIsometryOfOrthonormal _⟩

/-- The `m`-th power of the unilateral shift sends `b n` to `b (n + m)`. -/
@[simp]
theorem unilateralShift_pow_apply_self (m n : ℕ) :
    (b.unilateralShift ^ m) (b n) = b (n + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_def, comp_apply, ih, unilateralShift_apply_self, add_assoc]

/-- The unilateral shift is an isometry. -/
theorem isometry_unilateralShift : Isometry b.unilateralShift :=
  (b.linearIsometryOfOrthonormal _).isometry

/-- The backward shift is a left inverse of the unilateral shift: `S* S = 1`. -/
@[simp]
theorem star_unilateralShift_mul_self : star b.unilateralShift * b.unilateralShift = 1 := by
  rw [star_eq_adjoint, mul_def, (isometry_iff_adjoint_comp_self _).1 b.isometry_unilateralShift]

/-- The adjoint of the unilateral shift is the backward shift: it kills `b 0`. -/
@[simp]
theorem adjoint_unilateralShift_apply_self_zero : adjoint b.unilateralShift (b 0) = 0 := by
  have h : innerSL 𝕜 (b 0) ∘L b.unilateralShift = 0 :=
    b.ext_continuousLinearMap fun n ↦ by simp [b.orthonormal.inner_eq_zero n.succ_ne_zero.symm]
  exact ext_inner_right 𝕜 fun y ↦ by simpa [adjoint_inner_left] using congr($h y)

/-- The adjoint of the unilateral shift is the backward shift: it sends `b (n + 1)` to `b n`. -/
@[simp]
theorem adjoint_unilateralShift_apply_self_succ (n : ℕ) :
    adjoint b.unilateralShift (b (n + 1)) = b n := by
  rw [← unilateralShift_apply_self]
  simpa [star_eq_adjoint] using congr($(b.star_unilateralShift_mul_self) (b n))

/-- The range projection `S S*` of the unilateral shift misses only the line of `b 0`. -/
theorem one_sub_unilateralShift_mul_star_self :
    1 - b.unilateralShift * star b.unilateralShift = rankOne 𝕜 (b 0) (b 0) := by
  refine b.ext_continuousLinearMap fun n ↦ ?_
  cases n with
  | zero => simp [star_eq_adjoint, b.orthonormal.norm_eq_one]
  | succ n => simp [star_eq_adjoint, b.orthonormal.inner_eq_zero n.succ_ne_zero.symm]

/-- The unilateral shift of the standard Hilbert basis of `ℓ²(ℕ, 𝕜)` is the right shift. -/
@[simp]
theorem unilateralShift_default :
    (default : HilbertBasis ℕ 𝕜 ℓ²(ℕ, 𝕜)).unilateralShift = lp.rightShift 𝕜 𝕜 2 := by
  have hb (n : ℕ) : (default : HilbertBasis ℕ 𝕜 ℓ²(ℕ, 𝕜)) n = lp.single 2 n (1 : 𝕜) :=
    (HilbertBasis.repr_symm_single default n).symm
  exact ((HilbertBasis.eq_unilateralShift_iff _).2 fun n ↦ by simp [hb]).symm

end HilbertBasis
