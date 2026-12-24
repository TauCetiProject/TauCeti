/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Calculus.Newton
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.HessianComparison
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The dual local norm and the Newton decrement

Let `f` be twice differentiable at `x`, with Hessian `D²f(x)` viewed as a continuous linear map
from `E` to its dual. The *dual local norm* of a functional `s` at `x` is
`‖s‖⋆ₓ = √(s[D²f(x)⁻¹ s])`, where the inverse is `ContinuousLinearMap.inverse`. The *Newton
decrement* of `f` at `x` is the dual local norm of its derivative,
`λ(x) = ‖Df(x)‖⋆ₓ = √(Df(x)[D²f(x)⁻¹ Df(x)])`.

In all cases `‖s‖⋆ₓ` is the local norm `|D²f(x)⁻¹ s|ₓ` of the vector representing `s`
(`TauCeti.dualLocalNorm_eq_localNorm`), so that `λ(x)` is the local norm of the Newton step
`newtonMap (fderiv ℝ f) x - x = -D²f(x)⁻¹ Df(x)`. When `D²f(x)` is nonnegative on the diagonal,
`‖·‖⋆ₓ` is a seminorm. When `D²f(x)` is moreover symmetric and invertible, `‖s‖⋆ₓ` is the norm dual
to the local norm `|·|ₓ`: `|s v| ≤ ‖s‖⋆ₓ |v|ₓ` for every `v`, with equality attained, so that
`‖s‖⋆ₓ` is the largest value of `s` on the unit ball of `|·|ₓ`
(`TauCeti.isGreatest_dualLocalNorm_of_isInvertible`). For the Newton decrement this reads
`λ(x) = sup_(v ≠ 0) Df(x)[v] / |v|ₓ` (`TauCeti.isGreatest_newtonDecrement_of_isInvertible`).

When `E` is finite-dimensional and `D²f(x)` is positive definite, `D²f(x)` is invertible. Each
result that needs an invertible Hessian is therefore stated twice: with the suffix
`_of_isInvertible` for an invertible Hessian in any dimension, and without it for a positive
definite Hessian in finite dimension.

Dual norms reverse comparisons of norms: if `c |v|ₓ ≤ |v|_y` for every `v` then
`c ‖s‖⋆_y ≤ ‖s‖⋆ₓ`. For a self-concordant function, the Hessian comparison over a step `h` of
local length `r = |h|ₓ < 1` therefore gives `(1 - r) ‖s‖⋆ₓ ≤ ‖s‖⋆_{x + h} ≤ ‖s‖⋆ₓ / (1 - r)`.
These are the estimates through which the Newton decrement and the dual norm of a linear
objective are followed along Newton and path-following steps.

## Main definitions

* `TauCeti.dualLocalNorm f x s`: the dual local norm `√(s[D²f(x)⁻¹ s])`.
* `TauCeti.newtonDecrement f x`: the Newton decrement `λ(x)`, the dual local norm of `Df(x)`.

## Main results

* `TauCeti.dualLocalNorm_eq_localNorm`: the dual local norm is the local norm of the
  representing vector.
* `TauCeti.sq_dualLocalNorm`, `TauCeti.dualLocalNorm_add_le`: the square of the dual local norm
  and its triangle inequality, for a Hessian nonnegative on the diagonal.
* `TauCeti.dualLocalNorm_eq_zero_iff`: the dual local norm is definite for a positive definite
  Hessian.
* `TauCeti.abs_apply_le_dualLocalNorm_mul_localNorm`, `TauCeti.isGreatest_dualLocalNorm`: the
  dual local norm is the norm dual to the local norm.
* `TauCeti.mul_dualLocalNorm_le_of_mul_localNorm_le`: comparison of dual local norms at two
  points.
* `TauCeti.SelfConcordantOn.dualLocalNorm_add_le_div`,
  `TauCeti.SelfConcordantOn.mul_dualLocalNorm_le_dualLocalNorm_add`: the dual local norm of a
  self-concordant function after a step `h`, the upper bound for `|h|ₓ < 1`.
* `TauCeti.newtonDecrement_eq_localNorm_newtonMap_sub`,
  `TauCeti.fderiv_apply_newtonMap_sub`, `TauCeti.newtonDecrement_eq_zero_iff`,
  `TauCeti.abs_fderiv_apply_le_newtonDecrement_mul_localNorm`,
  `TauCeti.isGreatest_newtonDecrement`: the Newton decrement is the local length of the Newton
  step, the derivative along that step is `-λ(x)²`, the decrement vanishes exactly at critical
  points, it bounds the derivative in local norm, and it is the largest derivative over the local
  unit ball.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, items IV and IVa, pp. 24–25.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §9.6.3,
  (9.44), p. 501.
* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, §5.1.
-/

public section

namespace TauCeti

section TopologicalModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-! ### Definitions -/

/-- The *dual local norm* `‖s‖⋆ₓ = √(s[D²f(x)⁻¹ s])` of a continuous linear functional `s` at `x`
for a function `f`, with the Hessian `D²f(x)` inverted by `ContinuousLinearMap.inverse`. For a
symmetric positive definite Hessian on a finite-dimensional space it is the norm dual to the local
norm `TauCeti.localNorm f x`; if the Hessian is not invertible, the inverse is `0` by convention,
and so is the dual local norm. -/
noncomputable def dualLocalNorm (f : E → ℝ) (x : E) (s : E →L[ℝ] ℝ) : ℝ :=
  √(s ((fderiv ℝ (fderiv ℝ f) x).inverse s))

/-- The defining formula of `TauCeti.dualLocalNorm`. -/
theorem dualLocalNorm_def (f : E → ℝ) (x : E) (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x s = √(s ((fderiv ℝ (fderiv ℝ f) x).inverse s)) :=
  (rfl)

/-- The *Newton decrement* `λ(x) = √(Df(x)[D²f(x)⁻¹ Df(x)])` of `f` at `x`: the dual local norm of
the derivative of `f` at `x`. -/
noncomputable def newtonDecrement (f : E → ℝ) (x : E) : ℝ :=
  dualLocalNorm f x (fderiv ℝ f x)

/-- The Newton decrement is the dual local norm of the derivative. -/
theorem newtonDecrement_eq_dualLocalNorm (f : E → ℝ) (x : E) :
    newtonDecrement f x = dualLocalNorm f x (fderiv ℝ f x) :=
  (rfl)

/-- The defining formula of `TauCeti.newtonDecrement`. -/
theorem newtonDecrement_def (f : E → ℝ) (x : E) :
    newtonDecrement f x =
      √(fderiv ℝ f x ((fderiv ℝ (fderiv ℝ f) x).inverse (fderiv ℝ f x))) := by
  rw [newtonDecrement_eq_dualLocalNorm, dualLocalNorm_def]

/-! ### Elementary properties -/

section Basic

variable (f : E → ℝ) (x : E)

/-- The dual local norm is nonnegative. -/
@[simp]
theorem dualLocalNorm_nonneg (s : E →L[ℝ] ℝ) : 0 ≤ dualLocalNorm f x s := by
  rw [dualLocalNorm_def]
  exact Real.sqrt_nonneg _

grind_pattern dualLocalNorm_nonneg => dualLocalNorm f x s

/-- The dual local norm of the zero functional is zero. -/
@[simp]
theorem dualLocalNorm_zero : dualLocalNorm f x 0 = 0 := by
  simp [dualLocalNorm_def]

/-- The dual local norm of `s` is the local norm of the vector `D²f(x)⁻¹ s` representing it. If the
Hessian is not invertible, both sides are `0`. -/
theorem dualLocalNorm_eq_localNorm (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x s = localNorm f x ((fderiv ℝ (fderiv ℝ f) x).inverse s) := by
  rw [dualLocalNorm_def, localNorm_def, ContinuousLinearMap.apply_inverse_self_eq]

/-- The dual local norm is absolutely homogeneous: `‖c • s‖⋆ₓ = |c| ‖s‖⋆ₓ`. -/
@[simp]
theorem dualLocalNorm_smul (c : ℝ) (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x (c • s) = |c| * dualLocalNorm f x s := by
  rw [dualLocalNorm_eq_localNorm, dualLocalNorm_eq_localNorm, map_smul, localNorm_smul]

/-- The dual local norm is invariant under negation. -/
@[simp]
theorem dualLocalNorm_neg (s : E →L[ℝ] ℝ) : dualLocalNorm f x (-s) = dualLocalNorm f x s := by
  rw [← neg_one_smul ℝ s, dualLocalNorm_smul, abs_neg, abs_one, one_mul]

/-- The Newton decrement is nonnegative. -/
@[simp]
theorem newtonDecrement_nonneg : 0 ≤ newtonDecrement f x := by
  rw [newtonDecrement_eq_dualLocalNorm]
  exact dualLocalNorm_nonneg f x _

grind_pattern newtonDecrement_nonneg => newtonDecrement f x

/-- The Newton decrement is the local norm of the Newton step
`newtonMap (fderiv ℝ f) x - x = -D²f(x)⁻¹ Df(x)`. -/
theorem newtonDecrement_eq_localNorm_newtonMap_sub :
    newtonDecrement f x = localNorm f x (newtonMap (fderiv ℝ f) x - x) := by
  rw [newtonDecrement_eq_dualLocalNorm, dualLocalNorm_eq_localNorm, newtonMap_def,
    sub_sub_cancel_left, localNorm_neg]

end Basic

/-! ### Positive semidefinite Hessians -/

section PosSemidef

variable {f : E → ℝ} {x : E}

/-- If the Hessian is nonnegative on the diagonal, the square of the dual local norm is
`s[D²f(x)⁻¹ s]`. -/
@[simp]
theorem sq_dualLocalNorm (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x s ^ 2 = s ((fderiv ℝ (fderiv ℝ f) x).inverse s) := by
  rw [dualLocalNorm_def, Real.sq_sqrt]
  rw [ContinuousLinearMap.apply_inverse_self_eq]
  exact hnn _

/-- **The triangle inequality for the dual local norm.** If the Hessian is nonnegative on the
diagonal, then `‖s + t‖⋆ₓ ≤ ‖s‖⋆ₓ + ‖t‖⋆ₓ`. -/
theorem dualLocalNorm_add_le (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) (s t : E →L[ℝ] ℝ) :
    dualLocalNorm f x (s + t) ≤ dualLocalNorm f x s + dualLocalNorm f x t := by
  rw [dualLocalNorm_eq_localNorm, dualLocalNorm_eq_localNorm, dualLocalNorm_eq_localNorm, map_add]
  exact localNorm_add_le hnn _ _

/-- If the Hessian is nonnegative on the diagonal, the derivative of `f` along the Newton step is
`-λ(x)²`. -/
theorem fderiv_apply_newtonMap_sub (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) :
    fderiv ℝ f x (newtonMap (fderiv ℝ f) x - x) = -newtonDecrement f x ^ 2 := by
  rw [newtonDecrement_eq_dualLocalNorm, sq_dualLocalNorm hnn, newtonMap_def, sub_sub_cancel_left,
    map_neg]

end PosSemidef

/-! ### Definiteness -/

section Definite

variable {f : E → ℝ} {x : E}

/-- For an invertible Hessian that is positive on nonzero diagonal vectors, the dual local norm
vanishes only at the zero functional. In finite dimension positivity implies invertibility; see
`TauCeti.dualLocalNorm_eq_zero_iff`. -/
theorem dualLocalNorm_eq_zero_iff_of_isInvertible
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) {s : E →L[ℝ] ℝ} :
    dualLocalNorm f x s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dualLocalNorm_zero f x⟩
  rw [dualLocalNorm_eq_localNorm, localNorm_eq_zero_iff] at h
  have hw : (fderiv ℝ (fderiv ℝ f) x).inverse s = 0 := by
    by_contra hw
    exact (hpd _ hw).not_ge h
  rw [← hH.self_apply_inverse s, hw, map_zero]

/-- For an invertible Hessian that is positive on nonzero diagonal vectors, the Newton decrement
vanishes exactly at critical points. -/
theorem newtonDecrement_eq_zero_iff_of_isInvertible
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) :
    newtonDecrement f x = 0 ↔ fderiv ℝ f x = 0 := by
  rw [newtonDecrement_eq_dualLocalNorm, dualLocalNorm_eq_zero_iff_of_isInvertible hH hpd]

variable [ContinuousAdd E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

/-- For a positive definite Hessian in finite dimension, the dual local norm vanishes only at the
zero functional. -/
theorem dualLocalNorm_eq_zero_iff (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    {s : E →L[ℝ] ℝ} : dualLocalNorm f x s = 0 ↔ s = 0 :=
  dualLocalNorm_eq_zero_iff_of_isInvertible (ContinuousLinearMap.isInvertible_of_pos hpd) hpd

/-- For a positive definite Hessian in finite dimension, the Newton decrement vanishes exactly at
critical points. -/
theorem newtonDecrement_eq_zero_iff (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) :
    newtonDecrement f x = 0 ↔ fderiv ℝ f x = 0 :=
  newtonDecrement_eq_zero_iff_of_isInvertible (ContinuousLinearMap.isInvertible_of_pos hpd) hpd

end Definite

end TopologicalModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Duality for an invertible Hessian -/

section Invertible

variable {f : E → ℝ} {x : E}

/-- **The dual local norm bounds functionals.** For an invertible symmetric Hessian that is
nonnegative on the diagonal, `|s v| ≤ ‖s‖⋆ₓ |v|ₓ` for every functional `s` and every direction
`v`. -/
theorem abs_apply_le_dualLocalNorm_mul_localNorm_of_isInvertible
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    (hsymm : IsSymmSndFDerivAt ℝ f x) (s : E →L[ℝ] ℝ) (v : E) :
    |s v| ≤ dualLocalNorm f x s * localNorm f x v := by
  set w := (fderiv ℝ (fderiv ℝ f) x).inverse s
  have hsv : s v = fderiv ℝ (fderiv ℝ f) x w v := by rw [hH.self_apply_inverse]
  rw [dualLocalNorm_eq_localNorm, localNorm_def, localNorm_def, ← Real.sqrt_mul (hnn w), hsv]
  refine Real.abs_le_sqrt ?_
  -- Cauchy–Schwarz for the Hessian, a symmetric positive semidefinite bilinear form.
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (fderiv ℝ (fderiv ℝ f) x).toBilinForm.apply_sq_le_of_symm
      (by simpa only [ContinuousLinearMap.toBilinForm_apply] using hnn)
      (LinearMap.BilinForm.isSymm_iff.1 (ContinuousLinearMap.isSymm_toBilinForm_iff.2 hsymm.eq))
      w v

/-- **The dual local norm is the dual norm.** For an invertible symmetric Hessian that is
nonnegative on the diagonal, `‖s‖⋆ₓ` is the largest value of `s` on the unit ball
`{v | |v|ₓ ≤ 1}` of the local norm. -/
theorem isGreatest_dualLocalNorm_of_isInvertible
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    (hsymm : IsSymmSndFDerivAt ℝ f x) (s : E →L[ℝ] ℝ) :
    IsGreatest (s '' {v | localNorm f x v ≤ 1}) (dualLocalNorm f x s) := by
  refine ⟨?_, ?_⟩
  · rcases (dualLocalNorm_nonneg f x s).eq_or_lt with h0 | hd
    · exact ⟨0, by simp, by rw [map_zero, h0]⟩
    -- The maximizer is the representing vector `D²f(x)⁻¹ s`, rescaled to local length `1`.
    refine ⟨(dualLocalNorm f x s)⁻¹ • (fderiv ℝ (fderiv ℝ f) x).inverse s, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, localNorm_smul, ← dualLocalNorm_eq_localNorm,
        abs_of_pos (inv_pos.2 hd), inv_mul_cancel₀ hd.ne']
    · rw [map_smul, smul_eq_mul, ← sq_dualLocalNorm hnn, sq, ← mul_assoc,
        inv_mul_cancel₀ hd.ne', one_mul]
  · rintro _ ⟨v, hv, rfl⟩
    calc s v ≤ |s v| := le_abs_self _
      _ ≤ dualLocalNorm f x s * localNorm f x v :=
        abs_apply_le_dualLocalNorm_mul_localNorm_of_isInvertible hH hnn hsymm s v
      _ ≤ dualLocalNorm f x s := mul_le_of_le_one_right (dualLocalNorm_nonneg f x s) hv

/-- **Comparison of dual local norms.** Dual norms reverse comparisons of norms: if the Hessian at
`x` is invertible, symmetric and nonnegative on the diagonal, and `c |v|ₓ ≤ |v|_y` for every `v`,
then `c ‖s‖⋆_y ≤ ‖s‖⋆ₓ` for every functional `s`. -/
theorem mul_dualLocalNorm_le_of_mul_localNorm_le_of_isInvertible {y : E}
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    (hsymm : IsSymmSndFDerivAt ℝ f x) {c : ℝ}
    (h : ∀ v, c * localNorm f x v ≤ localNorm f y v) (s : E →L[ℝ] ℝ) :
    c * dualLocalNorm f y s ≤ dualLocalNorm f x s := by
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (dualLocalNorm_nonneg f y s)).trans
      (dualLocalNorm_nonneg f x s)
  rcases (dualLocalNorm_nonneg f y s).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact dualLocalNorm_nonneg f x s
  set w := (fderiv ℝ (fderiv ℝ f) y).inverse s with hw
  -- With `w` representing `s` at `y`: `‖s‖⋆_y ^ 2 = s w ≤ ‖s‖⋆ₓ |w|ₓ` and `c |w|ₓ ≤ ‖s‖⋆_y`.
  have h1 : dualLocalNorm f y s ^ 2 ≤ dualLocalNorm f x s * localNorm f x w := by
    -- The radicand `s w` is positive because its square root is.
    rw [dualLocalNorm_def f y, ← hw] at hpos ⊢
    rw [Real.sq_sqrt (Real.sqrt_pos.1 hpos).le]
    exact (le_abs_self _).trans
      (abs_apply_le_dualLocalNorm_mul_localNorm_of_isInvertible hH hnn hsymm s w)
  have h2 : c * localNorm f x w ≤ dualLocalNorm f y s := by
    rw [dualLocalNorm_eq_localNorm]
    exact h w
  refine le_of_mul_le_mul_right ?_ hpos
  calc c * dualLocalNorm f y s * dualLocalNorm f y s = c * dualLocalNorm f y s ^ 2 := by ring
    _ ≤ c * (dualLocalNorm f x s * localNorm f x w) := mul_le_mul_of_nonneg_left h1 hc.le
    _ = dualLocalNorm f x s * (c * localNorm f x w) := by ring
    _ ≤ dualLocalNorm f x s * dualLocalNorm f y s :=
      mul_le_mul_of_nonneg_left h2 (dualLocalNorm_nonneg f x s)

/-- **The Newton decrement bounds the derivative.** For an invertible symmetric Hessian that is
nonnegative on the diagonal, `|Df(x)[v]| ≤ λ(x) |v|ₓ` for every direction `v`. -/
theorem abs_fderiv_apply_le_newtonDecrement_mul_localNorm_of_isInvertible
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    (hsymm : IsSymmSndFDerivAt ℝ f x) (v : E) :
    |fderiv ℝ f x v| ≤ newtonDecrement f x * localNorm f x v := by
  rw [newtonDecrement_eq_dualLocalNorm]
  exact abs_apply_le_dualLocalNorm_mul_localNorm_of_isInvertible hH hnn hsymm _ v

/-- **The Newton decrement is the largest derivative over the local unit ball.** For an invertible
symmetric Hessian that is nonnegative on the diagonal, `λ(x)` is the largest value of `Df(x)` on
`{v | |v|ₓ ≤ 1}`. -/
theorem isGreatest_newtonDecrement_of_isInvertible
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    (hsymm : IsSymmSndFDerivAt ℝ f x) :
    IsGreatest (fderiv ℝ f x '' {v | localNorm f x v ≤ 1}) (newtonDecrement f x) := by
  rw [newtonDecrement_eq_dualLocalNorm]
  exact isGreatest_dualLocalNorm_of_isInvertible hH hnn hsymm _

end Invertible

/-! ### Duality for a positive definite Hessian in finite dimension -/

section PosDef

variable {f : E → ℝ} {x : E} [FiniteDimensional ℝ E]

/-- **The dual local norm bounds functionals.** For a symmetric positive definite Hessian,
`|s v| ≤ ‖s‖⋆ₓ |v|ₓ` for every functional `s` and every direction `v`. -/
theorem abs_apply_le_dualLocalNorm_mul_localNorm
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (hsymm : IsSymmSndFDerivAt ℝ f x)
    (s : E →L[ℝ] ℝ) (v : E) : |s v| ≤ dualLocalNorm f x s * localNorm f x v :=
  abs_apply_le_dualLocalNorm_mul_localNorm_of_isInvertible
    (ContinuousLinearMap.isInvertible_of_pos hpd)
    (ContinuousLinearMap.apply_self_nonneg_of_pos hpd) hsymm s v

/-- **The dual local norm is the dual norm.** For a symmetric positive definite Hessian, `‖s‖⋆ₓ` is
the largest value of `s` on the unit ball `{v | |v|ₓ ≤ 1}` of the local norm. -/
theorem isGreatest_dualLocalNorm (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    (hsymm : IsSymmSndFDerivAt ℝ f x) (s : E →L[ℝ] ℝ) :
    IsGreatest (s '' {v | localNorm f x v ≤ 1}) (dualLocalNorm f x s) :=
  isGreatest_dualLocalNorm_of_isInvertible (ContinuousLinearMap.isInvertible_of_pos hpd)
    (ContinuousLinearMap.apply_self_nonneg_of_pos hpd) hsymm s

/-- **Comparison of dual local norms.** Dual norms reverse comparisons of norms: if the Hessian at
`x` is symmetric and positive definite and `c |v|ₓ ≤ |v|_y` for every `v`, then
`c ‖s‖⋆_y ≤ ‖s‖⋆ₓ` for every functional `s`. -/
theorem mul_dualLocalNorm_le_of_mul_localNorm_le {y : E}
    (hpdx : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (hsymm : IsSymmSndFDerivAt ℝ f x)
    {c : ℝ} (h : ∀ v, c * localNorm f x v ≤ localNorm f y v) (s : E →L[ℝ] ℝ) :
    c * dualLocalNorm f y s ≤ dualLocalNorm f x s :=
  mul_dualLocalNorm_le_of_mul_localNorm_le_of_isInvertible
    (ContinuousLinearMap.isInvertible_of_pos hpdx)
    (ContinuousLinearMap.apply_self_nonneg_of_pos hpdx) hsymm h s

/-- **The Newton decrement bounds the derivative.** For a symmetric positive definite Hessian,
`|Df(x)[v]| ≤ λ(x) |v|ₓ` for every direction `v`. -/
theorem abs_fderiv_apply_le_newtonDecrement_mul_localNorm
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (hsymm : IsSymmSndFDerivAt ℝ f x)
    (v : E) : |fderiv ℝ f x v| ≤ newtonDecrement f x * localNorm f x v :=
  abs_fderiv_apply_le_newtonDecrement_mul_localNorm_of_isInvertible
    (ContinuousLinearMap.isInvertible_of_pos hpd)
    (ContinuousLinearMap.apply_self_nonneg_of_pos hpd) hsymm v

/-- **The Newton decrement is the largest derivative over the local unit ball.** For a symmetric
positive definite Hessian, `λ(x)` is the largest value of `Df(x)` on `{v | |v|ₓ ≤ 1}`, that is,
`λ(x) = sup_(v ≠ 0) Df(x)[v] / |v|ₓ`. -/
theorem isGreatest_newtonDecrement (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    (hsymm : IsSymmSndFDerivAt ℝ f x) :
    IsGreatest (fderiv ℝ f x '' {v | localNorm f x v ≤ 1}) (newtonDecrement f x) :=
  isGreatest_newtonDecrement_of_isInvertible (ContinuousLinearMap.isInvertible_of_pos hpd)
    (ContinuousLinearMap.apply_self_nonneg_of_pos hpd) hsymm

end PosDef

/-! ### Self-concordant functions -/

namespace SelfConcordantOn

variable {f : E → ℝ} {U : Set E} {x h : E}

/-- **The dual local norm after a step, from above.** If `f` is self-concordant on `U` with
invertible Hessian at `x ∈ U`, `x + h ∈ U` and `r = |h|ₓ < 1`, then
`‖s‖⋆_{x + h} ≤ ‖s‖⋆ₓ / (1 - r)` for every functional `s`. -/
theorem dualLocalNorm_add_le_div_of_isInvertible (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hxh : x + h ∈ U) (hr : localNorm f x h < 1) (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (s : E →L[ℝ] ℝ) :
    dualLocalNorm f (x + h) s ≤ dualLocalNorm f x s / (1 - localNorm f x h) := by
  rw [le_div_iff₀' (sub_pos.2 hr)]
  exact mul_dualLocalNorm_le_of_mul_localNorm_le_of_isInvertible hH
    (hf.fderiv_fderiv_self_nonneg hx) (hf.isSymmSndFDerivAt hx)
    (hf.mul_localNorm_le_localNorm_add hx hxh) s

/-- **The dual local norm after a step, from below.** If `f` is self-concordant on `U`, `x ∈ U`,
the Hessian at `x + h ∈ U` is invertible and `r = |h|ₓ`, then `(1 - r) ‖s‖⋆ₓ ≤ ‖s‖⋆_{x + h}` for
every functional `s`. For `1 ≤ r` the left side is nonpositive. -/
theorem mul_dualLocalNorm_le_dualLocalNorm_add_of_isInvertible (hf : SelfConcordantOn f U)
    (hx : x ∈ U) (hxh : x + h ∈ U) (hH : (fderiv ℝ (fderiv ℝ f) (x + h)).IsInvertible)
    (s : E →L[ℝ] ℝ) :
    (1 - localNorm f x h) * dualLocalNorm f x s ≤ dualLocalNorm f (x + h) s :=
  mul_dualLocalNorm_le_of_mul_localNorm_le_of_isInvertible hH
    (hf.fderiv_fderiv_self_nonneg hxh) (hf.isSymmSndFDerivAt hxh)
    (hf.mul_localNorm_add_le_localNorm hx hxh) s

variable [FiniteDimensional ℝ E]

/-- **The dual local norm after a step, from above.** If `f` is self-concordant on `U` with
positive definite Hessian at `x ∈ U`, `x + h ∈ U` and `r = |h|ₓ < 1`, then
`‖s‖⋆_{x + h} ≤ ‖s‖⋆ₓ / (1 - r)` for every functional `s`. -/
theorem dualLocalNorm_add_le_div (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (hr : localNorm f x h < 1) (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    (s : E →L[ℝ] ℝ) :
    dualLocalNorm f (x + h) s ≤ dualLocalNorm f x s / (1 - localNorm f x h) :=
  hf.dualLocalNorm_add_le_div_of_isInvertible hx hxh hr
    (ContinuousLinearMap.isInvertible_of_pos hpd) s

/-- **The dual local norm after a step, from below.** If `f` is self-concordant on `U` with
positive definite Hessian at `x ∈ U`, `x + h ∈ U` and `r = |h|ₓ`, then
`(1 - r) ‖s‖⋆ₓ ≤ ‖s‖⋆_{x + h}` for every functional `s`. For `1 ≤ r` the left side is
nonpositive. -/
theorem mul_dualLocalNorm_le_dualLocalNorm_add (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hxh : x + h ∈ U) (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (s : E →L[ℝ] ℝ) :
    (1 - localNorm f x h) * dualLocalNorm f x s ≤ dualLocalNorm f (x + h) s := by
  rcases le_or_gt 1 (localNorm f x h) with hr | hr
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) (dualLocalNorm_nonneg f x s)).trans
      (dualLocalNorm_nonneg f (x + h) s)
  exact hf.mul_dualLocalNorm_le_dualLocalNorm_add_of_isInvertible hx hxh
    (ContinuousLinearMap.isInvertible_of_pos
      fun v hv ↦ hf.fderiv_fderiv_add_self_pos hx hxh hr (hpd v hv)) s

end SelfConcordantOn

end TauCeti
