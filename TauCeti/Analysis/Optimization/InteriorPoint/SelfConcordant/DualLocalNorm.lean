/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.LocalNorm
import TauCeti.Analysis.Calculus.SecondDerivative.Symmetric
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The dual local norm

The *dual local norm* of a continuous linear functional `s` at a point `x`, for a function `f`, is
`|s|⋆ₓ = √(s[D²f(x)⁻¹ s])`. It is `0` where the second derivative is not invertible, and also where
the number under the square root is negative.

On a real normed space, where `D²f(x)` is invertible and `D²f(x)[v, v] ≥ 0` for every `v`, it is
the norm dual to the local norm `|v|ₓ = √(D²f(x)[v, v])`: `|s v| ≤ |s|⋆ₓ |v|ₓ` for every `v`, with
equality at `v = D²f(x)⁻¹ s`. For `s = Df(x)` it is the Newton decrement
(`TauCeti.newtonDecrement_eq_dualLocalNorm`).

## Main definitions

* `TauCeti.dualLocalNorm f x s`: the dual local norm `√(s[D²f(x)⁻¹ s])`.

## Main results

The following hold at every point.

* `TauCeti.localNorm_inverse_fderiv_fderiv`: `|s|⋆ₓ` is the local norm of `D²f(x)⁻¹ s`.
* `TauCeti.dualLocalNorm_smul`: `|c • s|⋆ₓ = |c| |s|⋆ₓ`.
* `TauCeti.dualLocalNorm_le_of_forall_abs_le`: if `C ≥ 0` and `|s v| ≤ C |v|ₓ` for every `v`, then
  `|s|⋆ₓ ≤ C`.

The following are for a real normed space and assume that `D²f(x)[v, v] ≥ 0` for every `v`; all but
the first also assume that `D²f(x)` is invertible.

* `TauCeti.dualLocalNorm_add_le`: `|s + s'|⋆ₓ ≤ |s|⋆ₓ + |s'|⋆ₓ`.
* `TauCeti.abs_apply_le_dualLocalNorm_mul_localNorm`: `|s v| ≤ |s|⋆ₓ |v|ₓ`.
* `TauCeti.dualLocalNorm_le_iff`: for `C ≥ 0`, `|s|⋆ₓ ≤ C` if and only if `|s v| ≤ C |v|ₓ` for
  every `v`.
* `TauCeti.dualLocalNorm_eq_zero_iff`: `|s|⋆ₓ = 0` if and only if `s = 0`.
* `TauCeti.isGreatest_dualLocalNorm`, `TauCeti.dualLocalNorm_eq_iSup`: `|s|⋆ₓ` is the greatest
  value of `s v / |v|ₓ`.
* `TauCeti.dualLocalNorm_le_mul_of_localNorm_le`: an upper bound for one local norm by another
  gives the opposite bound for the dual local norms.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, §5.1.
-/

public section

namespace TauCeti

section TopologicalModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The *dual local norm* of a continuous linear functional `s` at a point `x` for a function `f`,
namely `|s|⋆ₓ = √(s[D²f(x)⁻¹ s])`. It is `0` where the second derivative is not invertible, and
where the number under the square root is negative. -/
noncomputable def dualLocalNorm (f : E → ℝ) (x : E) (s : E →L[ℝ] ℝ) : ℝ :=
  √(s ((fderiv ℝ (fderiv ℝ f) x).inverse s))

/-- The defining formula of `TauCeti.dualLocalNorm`. -/
theorem dualLocalNorm_def (f : E → ℝ) (x : E) (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x s = √(s ((fderiv ℝ (fderiv ℝ f) x).inverse s)) :=
  (rfl)

/-- The dual local norm is nonnegative. -/
@[simp]
theorem dualLocalNorm_nonneg (f : E → ℝ) (x : E) (s : E →L[ℝ] ℝ) : 0 ≤ dualLocalNorm f x s := by
  rw [dualLocalNorm_def]
  exact Real.sqrt_nonneg _

grind_pattern dualLocalNorm_nonneg => dualLocalNorm f x s

/-- The dual local norm of the zero functional is zero. -/
@[simp]
theorem dualLocalNorm_zero (f : E → ℝ) (x : E) : dualLocalNorm f x 0 = 0 := by
  simp [dualLocalNorm_def]

/-- The dual local norm is `0` where the second derivative is not invertible. -/
@[simp]
theorem dualLocalNorm_eq_zero_of_not_isInvertible {f : E → ℝ} {x : E}
    (h : ¬ (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (s : E →L[ℝ] ℝ) : dualLocalNorm f x s = 0 := by
  simp [dualLocalNorm_def, h]

/-- The dual local norm is absolutely homogeneous: `|c • s|⋆ₓ = |c| |s|⋆ₓ`. -/
@[simp]
theorem dualLocalNorm_smul (f : E → ℝ) (x : E) (c : ℝ) (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x (c • s) = |c| * dualLocalNorm f x s := by
  simp only [dualLocalNorm_def, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

/-- The dual local norm is invariant under negation. -/
@[simp]
theorem dualLocalNorm_neg (f : E → ℝ) (x : E) (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x (-s) = dualLocalNorm f x s := by
  rw [← neg_one_smul ℝ s, dualLocalNorm_smul, abs_neg, abs_one, one_mul]

/-- The dual local norm of `s - s'` equals that of `s' - s`. -/
theorem dualLocalNorm_sub_rev (f : E → ℝ) (x : E) (s s' : E →L[ℝ] ℝ) :
    dualLocalNorm f x (s - s') = dualLocalNorm f x (s' - s) := by
  rw [← dualLocalNorm_neg, neg_sub]

/-- The dual local norm of `s` is the local norm of `D²f(x)⁻¹ s`. This holds at every point: where
the second derivative is not invertible, both sides are `0`. -/
@[simp]
theorem localNorm_inverse_fderiv_fderiv (f : E → ℝ) (x : E) (s : E →L[ℝ] ℝ) :
    localNorm f x ((fderiv ℝ (fderiv ℝ f) x).inverse s) = dualLocalNorm f x s := by
  rw [localNorm_def, dualLocalNorm_def, ContinuousLinearMap.apply_inverse_apply_inverse]

/-- Where the second derivative is invertible, the dual local norm of the functional `D²f(x) v` is
the local norm of `v`. -/
theorem dualLocalNorm_fderiv_fderiv_apply {f : E → ℝ} {x : E}
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (v : E) :
    dualLocalNorm f x (fderiv ℝ (fderiv ℝ f) x v) = localNorm f x v := by
  rw [← localNorm_inverse_fderiv_fderiv, hH.inverse_apply_self]

/-- The dual local norm of `s` is the value of `s v / |v|ₓ` at `v = D²f(x)⁻¹ s`. This holds at every
point: where the local norm of `D²f(x)⁻¹ s` is `0`, both sides are `0`. -/
theorem apply_inverse_div_localNorm (f : E → ℝ) (x : E) (s : E →L[ℝ] ℝ) :
    s ((fderiv ℝ (fderiv ℝ f) x).inverse s) /
      localNorm f x ((fderiv ℝ (fderiv ℝ f) x).inverse s) = dualLocalNorm f x s := by
  rw [localNorm_inverse_fderiv_fderiv, dualLocalNorm_def, Real.div_sqrt]

/-- The square of the dual local norm is `s[D²f(x)⁻¹ s]`, where the latter is nonnegative. -/
theorem sq_dualLocalNorm_of_nonneg {f : E → ℝ} {x : E} {s : E →L[ℝ] ℝ}
    (hnn : 0 ≤ s ((fderiv ℝ (fderiv ℝ f) x).inverse s)) :
    dualLocalNorm f x s ^ 2 = s ((fderiv ℝ (fderiv ℝ f) x).inverse s) := by
  rw [dualLocalNorm_def, Real.sq_sqrt hnn]

/-- If `C ≥ 0` and `|s v| ≤ C |v|ₓ` for every `v`, then `|s|⋆ₓ ≤ C`. This holds at every point. -/
theorem dualLocalNorm_le_of_forall_abs_le {f : E → ℝ} {x : E} {s : E →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, |s v| ≤ C * localNorm f x v) : dualLocalNorm f x s ≤ C := by
  rw [← apply_inverse_div_localNorm]
  exact div_le_of_le_mul₀ (localNorm_nonneg _ _ _) hC ((le_abs_self _).trans (h _))

end TopologicalModule

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

/-- **Duality of the local norms.** `|s v| ≤ |s|⋆ₓ |v|ₓ`, where the second derivative is invertible
and `D²f(x)[v, v] ≥ 0` for every `v`. Equality holds for `v = D²f(x)⁻¹ s`
(`TauCeti.apply_inverse_div_localNorm`). -/
theorem abs_apply_le_dualLocalNorm_mul_localNorm
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    (s : E →L[ℝ] ℝ) (v : E) : |s v| ≤ dualLocalNorm f x s * localNorm f x v := by
  rw [← localNorm_inverse_fderiv_fderiv, localNorm_def, localNorm_def, ← Real.sqrt_mul (hnn _)]
  -- Cauchy-Schwarz for the second derivative, applied to `D²f(x)⁻¹ s` and `v`.
  apply Real.abs_le_sqrt
  simpa only [ContinuousLinearMap.toBilinForm_apply, hH.self_apply_inverse] using
    (fderiv ℝ (fderiv ℝ f) x).toBilinForm.apply_sq_le_of_symm
      (by simpa only [ContinuousLinearMap.toBilinForm_apply] using hnn)
      (LinearMap.BilinForm.isSymm_iff.1
        (ContinuousLinearMap.isSymm_toBilinForm_iff.2 (isSymmSndFDerivAt f x).eq))
      ((fderiv ℝ (fderiv ℝ f) x).inverse s) v

/-- For `C ≥ 0`, the dual local norm of `s` is at most `C` if and only if `|s v| ≤ C |v|ₓ` for every
`v`, where the second derivative is invertible and `D²f(x)[v, v] ≥ 0` for every `v`. -/
theorem dualLocalNorm_le_iff (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) {s : E →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C) :
    dualLocalNorm f x s ≤ C ↔ ∀ v, |s v| ≤ C * localNorm f x v :=
  ⟨fun h v ↦ (abs_apply_le_dualLocalNorm_mul_localNorm hH hnn s v).trans
    (mul_le_mul_of_nonneg_right h (localNorm_nonneg f x v)), dualLocalNorm_le_of_forall_abs_le hC⟩

/-- **The triangle inequality for the dual local norm.** If `D²f(x)[v, v] ≥ 0` for every `v`, then
`|s + s'|⋆ₓ ≤ |s|⋆ₓ + |s'|⋆ₓ`. -/
theorem dualLocalNorm_add_le (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) (s s' : E →L[ℝ] ℝ) :
    dualLocalNorm f x (s + s') ≤ dualLocalNorm f x s + dualLocalNorm f x s' := by
  by_cases hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible
  · refine dualLocalNorm_le_of_forall_abs_le
      (add_nonneg (dualLocalNorm_nonneg f x s) (dualLocalNorm_nonneg f x s')) fun v ↦ ?_
    rw [add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_apply_le_dualLocalNorm_mul_localNorm hH hnn s v)
      (abs_apply_le_dualLocalNorm_mul_localNorm hH hnn s' v))
  · simp [hH]

/-- Where the second derivative is invertible and `D²f(x)[v, v] ≥ 0` for every `v`, the dual local
norm of `s` is `0` if and only if `s = 0`. -/
theorem dualLocalNorm_eq_zero_iff (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) {s : E →L[ℝ] ℝ} :
    dualLocalNorm f x s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext v
  simpa [h] using abs_apply_le_dualLocalNorm_mul_localNorm hH hnn s v

/-- The dual local norm of `s` is the greatest value of `s v / |v|ₓ`, where the second derivative is
invertible and `D²f(x)[v, v] ≥ 0` for every `v`. It is attained at `v = D²f(x)⁻¹ s`
(`TauCeti.apply_inverse_div_localNorm`). The direction `v = 0` contributes `0 / 0 = 0`. -/
theorem isGreatest_dualLocalNorm (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) (s : E →L[ℝ] ℝ) :
    IsGreatest (Set.range fun v ↦ s v / localNorm f x v) (dualLocalNorm f x s) := by
  refine ⟨⟨_, apply_inverse_div_localNorm f x s⟩, Set.forall_mem_range.2 fun v ↦ ?_⟩
  exact div_le_of_le_mul₀ (localNorm_nonneg f x v) (dualLocalNorm_nonneg f x s)
    ((le_abs_self _).trans (abs_apply_le_dualLocalNorm_mul_localNorm hH hnn s v))

/-- The dual local norm of `s` is the supremum of `s v / |v|ₓ` over the nonzero directions `v`,
where the second derivative is invertible and `D²f(x)[v, v] ≥ 0` for every `v`. If `E` is trivial,
there is no `v ≠ 0` and both sides are `0`. In finite dimension a positive definite second
derivative satisfies both hypotheses, invertibility by
`ContinuousLinearMap.isInvertible_of_pos`. -/
theorem dualLocalNorm_eq_iSup (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible)
    (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) (s : E →L[ℝ] ℝ) :
    dualLocalNorm f x s = ⨆ v : {v : E // v ≠ 0}, s v / localNorm f x v := by
  obtain ⟨⟨v, hv⟩, hle⟩ := isGreatest_dualLocalNorm hH hnn s
  by_cases hv0 : v = 0
  · -- The value is attained at `0` only if it is `0`, and then every quotient vanishes.
    have h0 : dualLocalNorm f x s = 0 := by simpa [hv0] using hv.symm
    simp [(dualLocalNorm_eq_zero_iff hH hnn).1 h0]
  · symm
    apply IsGreatest.csSup_eq
    exact ⟨⟨⟨v, hv0⟩, hv⟩, Set.forall_mem_range.2 fun w ↦ hle ⟨w, rfl⟩⟩

/-- **Comparison of dual local norms.** Let `D²f(x)` be invertible with `D²f(x)[v, v] ≥ 0` for every
`v`, and let the local norm for `f` at `x` be at most `C` times the local norm for `g` at `y`. Then
the dual local norm for `g` at `y` is at most `C` times the one for `f` at `x`. -/
theorem dualLocalNorm_le_mul_of_localNorm_le {g : E → ℝ} {y : E} {C : ℝ}
    (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)
    (h : ∀ v, localNorm f x v ≤ C * localNorm g y v) (s : E →L[ℝ] ℝ) :
    dualLocalNorm g y s ≤ C * dualLocalNorm f x s := by
  obtain hC | hC := lt_or_ge C 0
  · -- The local norm for `f` at `x` vanishes, so that `s = 0`.
    have hs : s = 0 := by
      ext v
      have h0 : localNorm f x v = 0 := le_antisymm
        ((h v).trans (mul_nonpos_of_nonpos_of_nonneg hC.le (localNorm_nonneg g y v)))
        (localNorm_nonneg f x v)
      simpa [h0] using abs_apply_le_dualLocalNorm_mul_localNorm hH hnn s v
    simp [hs]
  refine dualLocalNorm_le_of_forall_abs_le (mul_nonneg hC (dualLocalNorm_nonneg f x s)) fun v ↦ ?_
  calc |s v| ≤ dualLocalNorm f x s * localNorm f x v :=
        abs_apply_le_dualLocalNorm_mul_localNorm hH hnn s v
    _ ≤ dualLocalNorm f x s * (C * localNorm g y v) :=
        mul_le_mul_of_nonneg_left (h v) (dualLocalNorm_nonneg f x s)
    _ = C * dualLocalNorm f x s * localNorm g y v := by ring

end NormedSpace

end TauCeti
