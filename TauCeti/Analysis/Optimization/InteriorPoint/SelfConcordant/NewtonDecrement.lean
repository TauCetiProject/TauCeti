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

When `E` is finite-dimensional and `D²f(x)` is positive definite, `D²f(x)` is invertible, and
`‖s‖⋆ₓ` is the local norm `|D²f(x)⁻¹ s|ₓ` of the vector representing `s`
(`TauCeti.dualLocalNorm_eq_localNorm`). If moreover `D²f(x)` is symmetric, `‖s‖⋆ₓ` is the norm
dual to the local norm `|·|ₓ`: `|s v| ≤ ‖s‖⋆ₓ |v|ₓ` for every `v`, with equality attained, so
that `‖s‖⋆ₓ` is the largest value of `s` on the unit ball of `|·|ₓ`
(`TauCeti.isGreatest_dualLocalNorm`). For the Newton decrement this reads
`λ(x) = sup_(v ≠ 0) Df(x)[v] / |v|ₓ`, and `λ(x)` is the local norm of the Newton step
`newtonMap (fderiv ℝ f) x - x = -D²f(x)⁻¹ Df(x)`.

Dual norms reverse comparisons of norms: if `c |v|ₓ ≤ |v|_y` for every `v` then
`c ‖s‖⋆_y ≤ ‖s‖⋆ₓ`. For a self-concordant function, the Hessian comparison over a step `h` of
local length `r = |h|ₓ < 1` therefore gives `(1 - r) ‖s‖⋆ₓ ≤ ‖s‖⋆_{x + h} ≤ ‖s‖⋆ₓ / (1 - r)`.
These are the estimates through which the Newton decrement and the dual norm of a linear
objective are followed along Newton and path-following steps.

## Main definitions

* `TauCeti.dualLocalNorm f x s`: the dual local norm `√(s[D²f(x)⁻¹ s])`.
* `TauCeti.newtonDecrement f x`: the Newton decrement `λ(x)`, the dual local norm of `Df(x)`.

## Main results

* `TauCeti.dualLocalNorm_eq_localNorm`, `TauCeti.sq_dualLocalNorm`,
  `TauCeti.dualLocalNorm_eq_zero_iff`: the dual local norm for a positive definite Hessian.
* `TauCeti.abs_apply_le_dualLocalNorm_mul_localNorm`, `TauCeti.isGreatest_dualLocalNorm`: the
  dual local norm is the norm dual to the local norm.
* `TauCeti.mul_dualLocalNorm_le_of_mul_localNorm_le`: comparison of dual local norms at two
  points.
* `TauCeti.SelfConcordantOn.dualLocalNorm_add_le`,
  `TauCeti.SelfConcordantOn.mul_dualLocalNorm_le_dualLocalNorm_add`: the dual local norm of a
  self-concordant function after a step of local length below `1`.
* `TauCeti.newtonDecrement_eq_localNorm_newtonMap_sub`,
  `TauCeti.fderiv_apply_newtonMap_sub`, `TauCeti.newtonDecrement_eq_zero_iff`,
  `TauCeti.abs_fderiv_apply_le_newtonDecrement_mul_localNorm`: the Newton decrement is the local
  length of the Newton step, the derivative along that step is `-λ(x)²`, the decrement vanishes
  exactly at critical points, and it bounds the derivative in local norm.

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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

/-- The dual local norm is absolutely homogeneous: `‖c • s‖⋆ₓ = |c| ‖s‖⋆ₓ`. -/
@[simp]
theorem dualLocalNorm_smul (c : ℝ) (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x (c • s) = |c| * dualLocalNorm f x s := by
  have h : (c • s) ((fderiv ℝ (fderiv ℝ f) x).inverse (c • s)) =
      c ^ 2 * s ((fderiv ℝ (fderiv ℝ f) x).inverse s) := by
    simp [sq, mul_assoc]
  rw [dualLocalNorm_def, dualLocalNorm_def, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- The dual local norm is invariant under negation. -/
@[simp]
theorem dualLocalNorm_neg (s : E →L[ℝ] ℝ) : dualLocalNorm f x (-s) = dualLocalNorm f x s := by
  rw [← neg_one_smul ℝ s, dualLocalNorm_smul, abs_neg, abs_one, one_mul]

/-- The Newton decrement is nonnegative. -/
@[simp]
theorem newtonDecrement_nonneg : 0 ≤ newtonDecrement f x :=
  dualLocalNorm_nonneg f x _

grind_pattern newtonDecrement_nonneg => newtonDecrement f x

end Basic

/-! ### Positive definite Hessians -/

section PosDef

variable {f : E → ℝ} {x : E}

/-- A positive definite Hessian is nonnegative on the diagonal. -/
private theorem fderiv_fderiv_self_nonneg_of_pos
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hpd v hv).le

variable [FiniteDimensional ℝ E]

/-- For a positive definite Hessian, `s[D²f(x)⁻¹ s] = D²f(x)[w, w]` with `w = D²f(x)⁻¹ s`. -/
private theorem apply_inverse_eq (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    (s : E →L[ℝ] ℝ) :
    s ((fderiv ℝ (fderiv ℝ f) x).inverse s) =
      fderiv ℝ (fderiv ℝ f) x ((fderiv ℝ (fderiv ℝ f) x).inverse s)
        ((fderiv ℝ (fderiv ℝ f) x).inverse s) := by
  rw [(ContinuousLinearMap.isInvertible_of_pos hpd).self_apply_inverse]

/-- For a positive definite Hessian, the dual local norm of `s` is the local norm of the vector
`D²f(x)⁻¹ s` representing it. -/
theorem dualLocalNorm_eq_localNorm (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x s = localNorm f x ((fderiv ℝ (fderiv ℝ f) x).inverse s) := by
  rw [dualLocalNorm_def, localNorm_def, apply_inverse_eq hpd]

/-- For a positive definite Hessian, the square of the dual local norm is `s[D²f(x)⁻¹ s]`. -/
theorem sq_dualLocalNorm (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x s ^ 2 = s ((fderiv ℝ (fderiv ℝ f) x).inverse s) := by
  rw [dualLocalNorm_def, Real.sq_sqrt]
  rw [apply_inverse_eq hpd]
  exact fderiv_fderiv_self_nonneg_of_pos hpd _

/-- For a positive definite Hessian, the dual local norm vanishes only at the zero functional. -/
theorem dualLocalNorm_eq_zero_iff (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    {s : E →L[ℝ] ℝ} : dualLocalNorm f x s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dualLocalNorm_zero f x⟩
  have hH := ContinuousLinearMap.isInvertible_of_pos hpd
  rw [dualLocalNorm_eq_localNorm hpd, localNorm_eq_zero_iff] at h
  have hw : (fderiv ℝ (fderiv ℝ f) x).inverse s = 0 := by
    by_contra hw
    exact (hpd _ hw).not_ge h
  rw [← hH.self_apply_inverse s, hw, map_zero]

/-- **The dual local norm bounds functionals.** For a symmetric positive definite Hessian,
`|s v| ≤ ‖s‖⋆ₓ |v|ₓ` for every functional `s` and every direction `v`. -/
theorem abs_apply_le_dualLocalNorm_mul_localNorm
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (hsymm : IsSymmSndFDerivAt ℝ f x)
    (s : E →L[ℝ] ℝ) (v : E) : |s v| ≤ dualLocalNorm f x s * localNorm f x v := by
  have hnn := fderiv_fderiv_self_nonneg_of_pos hpd
  set w := (fderiv ℝ (fderiv ℝ f) x).inverse s
  have hsv : s v = fderiv ℝ (fderiv ℝ f) x w v := by
    rw [(ContinuousLinearMap.isInvertible_of_pos hpd).self_apply_inverse]
  rw [dualLocalNorm_eq_localNorm hpd, localNorm_def, localNorm_def, ← Real.sqrt_mul (hnn w), hsv]
  refine Real.abs_le_sqrt ?_
  -- Cauchy–Schwarz for the Hessian, a symmetric positive semidefinite bilinear form.
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (fderiv ℝ (fderiv ℝ f) x).toBilinForm.apply_sq_le_of_symm (by simpa using hnn)
      (LinearMap.BilinForm.isSymm_iff.1 (ContinuousLinearMap.isSymm_toBilinForm_iff.2 hsymm.eq))
      w v

/-- **The dual local norm is the dual norm.** For a symmetric positive definite Hessian, `‖s‖⋆ₓ` is
the largest value of `s` on the unit ball `{v | |v|ₓ ≤ 1}` of the local norm. -/
theorem isGreatest_dualLocalNorm (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    (hsymm : IsSymmSndFDerivAt ℝ f x) (s : E →L[ℝ] ℝ) :
    IsGreatest (s '' {v | localNorm f x v ≤ 1}) (dualLocalNorm f x s) := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨0, by simp, by simp⟩
    -- The maximizer is the representing vector `D²f(x)⁻¹ s`, rescaled to local length `1`.
    have hd : 0 < dualLocalNorm f x s :=
      (dualLocalNorm_nonneg f x s).lt_of_ne' ((dualLocalNorm_eq_zero_iff hpd).not.2 hs)
    refine ⟨(dualLocalNorm f x s)⁻¹ • (fderiv ℝ (fderiv ℝ f) x).inverse s, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, localNorm_smul, ← dualLocalNorm_eq_localNorm hpd,
        abs_of_pos (inv_pos.2 hd), inv_mul_cancel₀ hd.ne']
    · rw [map_smul, smul_eq_mul, ← sq_dualLocalNorm hpd, sq, ← mul_assoc,
        inv_mul_cancel₀ hd.ne', one_mul]
  · rintro _ ⟨v, hv, rfl⟩
    calc s v ≤ |s v| := le_abs_self _
      _ ≤ dualLocalNorm f x s * localNorm f x v :=
        abs_apply_le_dualLocalNorm_mul_localNorm hpd hsymm s v
      _ ≤ dualLocalNorm f x s := mul_le_of_le_one_right (dualLocalNorm_nonneg f x s) hv

/-- **Comparison of dual local norms.** Dual norms reverse comparisons of norms: if the Hessians
at `x` and `y` are positive definite, the one at `x` is symmetric, `0 ≤ c` and `c |v|ₓ ≤ |v|_y` for
every `v`, then `c ‖s‖⋆_y ≤ ‖s‖⋆ₓ` for every functional `s`. -/
theorem mul_dualLocalNorm_le_of_mul_localNorm_le {y : E}
    (hpdx : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (hsymm : IsSymmSndFDerivAt ℝ f x)
    (hpdy : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) y v v) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, c * localNorm f x v ≤ localNorm f y v) (s : E →L[ℝ] ℝ) :
    c * dualLocalNorm f y s ≤ dualLocalNorm f x s := by
  set w := (fderiv ℝ (fderiv ℝ f) y).inverse s
  -- With `w` representing `s` at `y`: `‖s‖⋆_y ^ 2 = s w ≤ ‖s‖⋆ₓ |w|ₓ` and `c |w|ₓ ≤ ‖s‖⋆_y`.
  have h1 : dualLocalNorm f y s ^ 2 ≤ dualLocalNorm f x s * localNorm f x w := by
    rw [sq_dualLocalNorm hpdy]
    exact (le_abs_self _).trans (abs_apply_le_dualLocalNorm_mul_localNorm hpdx hsymm s w)
  have h2 : c * localNorm f x w ≤ dualLocalNorm f y s := by
    rw [dualLocalNorm_eq_localNorm hpdy]
    exact h w
  rcases (dualLocalNorm_nonneg f y s).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact dualLocalNorm_nonneg f x s
  · refine le_of_mul_le_mul_right ?_ hpos
    calc c * dualLocalNorm f y s * dualLocalNorm f y s = c * dualLocalNorm f y s ^ 2 := by ring
      _ ≤ c * (dualLocalNorm f x s * localNorm f x w) := mul_le_mul_of_nonneg_left h1 hc
      _ = dualLocalNorm f x s * (c * localNorm f x w) := by ring
      _ ≤ dualLocalNorm f x s * dualLocalNorm f y s :=
        mul_le_mul_of_nonneg_left h2 (dualLocalNorm_nonneg f x s)

/-! ### The Newton decrement -/

/-- For a positive definite Hessian, the Newton decrement is the local norm of the Newton step
`newtonMap (fderiv ℝ f) x - x = -D²f(x)⁻¹ Df(x)`. -/
theorem newtonDecrement_eq_localNorm_newtonMap_sub
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) :
    newtonDecrement f x = localNorm f x (newtonMap (fderiv ℝ f) x - x) := by
  rw [newtonDecrement_eq_dualLocalNorm, dualLocalNorm_eq_localNorm hpd, newtonMap_def,
    sub_sub_cancel_left, localNorm_neg]

/-- For a positive definite Hessian, the derivative of `f` along the Newton step is `-λ(x)²`. -/
theorem fderiv_apply_newtonMap_sub (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) :
    fderiv ℝ f x (newtonMap (fderiv ℝ f) x - x) = -newtonDecrement f x ^ 2 := by
  rw [newtonDecrement_eq_dualLocalNorm, sq_dualLocalNorm hpd, newtonMap_def, sub_sub_cancel_left,
    map_neg]

/-- For a positive definite Hessian, the Newton decrement vanishes exactly at critical points. -/
theorem newtonDecrement_eq_zero_iff (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) :
    newtonDecrement f x = 0 ↔ fderiv ℝ f x = 0 :=
  dualLocalNorm_eq_zero_iff hpd

/-- **The Newton decrement bounds the derivative.** For a symmetric positive definite Hessian,
`|Df(x)[v]| ≤ λ(x) |v|ₓ` for every direction `v`. -/
theorem abs_fderiv_apply_le_newtonDecrement_mul_localNorm
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (hsymm : IsSymmSndFDerivAt ℝ f x)
    (v : E) : |fderiv ℝ f x v| ≤ newtonDecrement f x * localNorm f x v :=
  abs_apply_le_dualLocalNorm_mul_localNorm hpd hsymm _ v

end PosDef

/-! ### Self-concordant functions -/

namespace SelfConcordantOn

variable {f : E → ℝ} {U : Set E} {x h : E}

/-- Positive definiteness of the Hessian of a self-concordant function survives a step `h` with
`x + h ∈ U` and `|h|ₓ < 1`. -/
theorem fderiv_fderiv_add_self_pos (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (hr : localNorm f x h < 1) (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) {v : E}
    (hv : v ≠ 0) : 0 < fderiv ℝ (fderiv ℝ f) (x + h) v v :=
  (mul_pos (pow_pos (sub_pos.2 hr) 2) (hpd v hv)).trans_le (hf.hessian_comparison hx hxh hr v).1

variable [FiniteDimensional ℝ E]

/-- **The dual local norm after a step, from above.** If `f` is self-concordant on `U` with
positive definite Hessian at `x ∈ U`, `x + h ∈ U` and `r = |h|ₓ < 1`, then
`‖s‖⋆_{x + h} ≤ ‖s‖⋆ₓ / (1 - r)` for every functional `s`. -/
theorem dualLocalNorm_add_le (hf : SelfConcordantOn f U) (hx : x ∈ U) (hxh : x + h ∈ U)
    (hr : localNorm f x h < 1) (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v)
    (s : E →L[ℝ] ℝ) :
    dualLocalNorm f (x + h) s ≤ dualLocalNorm f x s / (1 - localNorm f x h) := by
  rw [le_div_iff₀' (sub_pos.2 hr)]
  exact mul_dualLocalNorm_le_of_mul_localNorm_le hpd (hf.isSymmSndFDerivAt hx)
    (fun _ hv ↦ hf.fderiv_fderiv_add_self_pos hx hxh hr hpd hv) (sub_pos.2 hr).le
    (hf.mul_localNorm_le_localNorm_add hx hxh hr) s

/-- **The dual local norm after a step, from below.** If `f` is self-concordant on `U` with
positive definite Hessian at `x ∈ U`, `x + h ∈ U` and `r = |h|ₓ < 1`, then
`(1 - r) ‖s‖⋆ₓ ≤ ‖s‖⋆_{x + h}` for every functional `s`. -/
theorem mul_dualLocalNorm_le_dualLocalNorm_add (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hxh : x + h ∈ U) (hr : localNorm f x h < 1)
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (s : E →L[ℝ] ℝ) :
    (1 - localNorm f x h) * dualLocalNorm f x s ≤ dualLocalNorm f (x + h) s :=
  mul_dualLocalNorm_le_of_mul_localNorm_le
    (fun _ hv ↦ hf.fderiv_fderiv_add_self_pos hx hxh hr hpd hv) (hf.isSymmSndFDerivAt hxh) hpd
    (sub_pos.2 hr).le (hf.mul_localNorm_add_le_localNorm hx hxh hr) s

end SelfConcordantOn

end TauCeti
