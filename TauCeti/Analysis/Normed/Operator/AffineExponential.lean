/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Analytic
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral

/-!
# The exponential of an affine vector field

Let `Y` be a real Banach space, `T` a bounded operator on `Y` and `b ∈ Y`. The time-one flow of the
affine vector field `a ↦ b + T a` is

`affineExp T b a = exp T a + ψ(T) b = a + ψ(T) (b + T a)`, `ψ(T) = (exp T - 1) / T`,

where `ψ(T)` is the everywhere convergent series `∑ (n + 1)!⁻¹ Tⁿ`, in terms of
`oneSubExpNegDivSelf` the operator `oneSubExpNegDivSelf ℝ (-T)`. This file defines the map, shows
that it is this flow, and shows that it is analytic in `(T, b, a)` jointly, with derivative
`(T, b, a) ↦ a + (b + T a₀)` at `(0, 0, a₀)`.

An action of a Lie group on an affine space by affine maps has generators of this form. An example
is the action of a gauge group on connections, where `b` is the derivative of an infinitesimal gauge
transformation `ξ` and `T a = [a, ξ]`.

## Main definitions

* `ContinuousLinearMap.affineExp`: the time-one flow of `a ↦ b + T a`.

## Main results

* `ContinuousLinearMap.hasDerivAt_affineExp_smul`,
  `ContinuousLinearMap.eq_affineExp_smul_of_hasDerivAt`: it is the flow of the affine vector field.
* `ContinuousLinearMap.hasSum_affineExp_sub_self`: the power series of the displacement.
* `ContinuousLinearMap.affineExp_eq_exp_add_affineExp_zero`: it is an affine map with linear part
  `exp T`.
* `ContinuousLinearMap.map_affineExp`: naturality under intertwining operators.
* `ContinuousLinearMap.affineExp_add_zero_of_comm`: the exponential of a sum of commuting linear
  vector fields.
* `ContinuousLinearMap.affineExp_add_smul`: the one-parameter group law of the flow.
* `ContinuousLinearMap.affineExp_neg_neg_affineExp`,
  `ContinuousLinearMap.affineExp_affineExp_neg_neg`: the flow of the opposite vector field is the
  inverse.
* `ContinuousLinearMap.contDiff_affineExp`, `ContinuousLinearMap.hasFDerivAt_affineExp_zero`:
  joint analyticity, and the derivative at the zero vector field.
-/

public section

noncomputable section

open NormedSpace
open scoped ContDiff

namespace ContinuousLinearMap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The exponential of an affine vector field**: the time-one flow `exp T a + ψ(T) b`,
`ψ(T) = (exp T - 1) / T`, of the vector field `a ↦ b + T a` on a real Banach space. -/
def affineExp (T : Y →L[ℝ] Y) (b a : Y) : Y :=
  exp T a + oneSubExpNegDivSelf ℝ (-T) b

/-- Unfolding of `ContinuousLinearMap.affineExp`. -/
theorem affineExp_def (T : Y →L[ℝ] Y) (b a : Y) :
    affineExp T b a = exp T a + oneSubExpNegDivSelf ℝ (-T) b :=
  (rfl)

/-- The exponential of a constant vector field is a translation. -/
@[simp]
theorem affineExp_zero (b a : Y) : affineExp 0 b a = a + b := by
  simp [affineExp_def]

/-- The exponential of a linear vector field is the exponential of the operator. -/
@[simp]
theorem affineExp_zero_right (T : Y →L[ℝ] Y) (a : Y) : affineExp T 0 a = exp T a := by
  simp [affineExp_def]

/-- The exponential of an affine vector field is an affine map, whose linear part is the
exponential of the linear part of the vector field. -/
theorem affineExp_eq_exp_add_affineExp_zero (T : Y →L[ℝ] Y) (b a : Y) :
    affineExp T b a = exp T a + affineExp T b 0 := by
  rw [affineExp_def, affineExp_def, map_zero, zero_add]

variable [CompleteSpace Y]

/-- The exponential of the vector field `v a = b + T a` moves `a` by `ψ(T) (v a)`. -/
theorem affineExp_eq_add (T : Y →L[ℝ] Y) (b a : Y) :
    affineExp T b a = a + oneSubExpNegDivSelf ℝ (-T) (b + T a) := by
  have h := congrArg (fun R : Y →L[ℝ] Y ↦ R a) (oneSubExpNegDivSelf_mul (𝕂 := ℝ) (-T))
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, neg_neg, neg_apply, map_neg] at h
  rw [affineExp_def, map_add, neg_eq_iff_eq_neg.1 h]
  abel

/-- The displacement of `a` under the exponential of the vector field `v a = b + T a` is the sum of
the series `∑ (n + 1)!⁻¹ Tⁿ (v a)`. -/
theorem hasSum_affineExp_sub_self (T : Y →L[ℝ] Y) (b a : Y) :
    HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ • T^[n] (b + T a)) (affineExp T b a - a) := by
  rw [affineExp_eq_add, add_sub_cancel_left, oneSubExpNegDivSelf_eq_tsum]
  refine ((summable_oneSubExpNegDivSelf (𝕂 := ℝ) (-T)).hasSum.mapL
    (ContinuousLinearMap.apply ℝ Y (b + T a))).congr_fun fun n ↦ ?_
  rw [apply_apply, smul_apply, neg_neg, FunLike.coe_pow_eq_iterate]

/-- **Naturality.** A bounded operator which intertwines the linear parts of two affine vector
fields and maps the constant term of one to that of the other intertwines their exponentials. -/
theorem map_affineExp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (R : Y →L[ℝ] Z) {T : Y →L[ℝ] Y} {T' : Z →L[ℝ] Z} (h : ∀ y, R (T y) = T' (R y)) (b a : Y) :
    R (affineExp T b a) = affineExp T' (R b) (R a) := by
  have hR := (hasSum_affineExp_sub_self T b a).mapL R
  simp only [map_smul, map_sub, (Function.Semiconj.iterate_right (f := R) h _).eq, map_add, h] at hR
  exact sub_left_injective (hR.unique (hasSum_affineExp_sub_self T' (R b) (R a)))

/-- The exponentials of commuting linear vector fields compose to the exponential of the sum. -/
theorem affineExp_add_zero_of_comm {T R : Y →L[ℝ] Y} (h : ∀ a, T (R a) = R (T a)) (a : Y) :
    affineExp (T + R) 0 a = affineExp T 0 (affineExp R 0 a) := by
  let : NormedAlgebra ℚ (Y →L[ℝ] Y) := TauCeti.normedAlgebraRatOfReal
  have hc : Commute T R := ContinuousLinearMap.ext h
  simp only [affineExp_zero_right, exp_add_of_commute hc, mul_apply_eq_comp]

/-- A zero of the affine vector field is a fixed point of its exponential. -/
theorem affineExp_eq_self {T : Y →L[ℝ] Y} {b a : Y} (h : b + T a = 0) : affineExp T b a = a := by
  simp [affineExp_eq_add, h]

/-- The exponential of the opposite vector field is a left inverse. -/
@[simp]
theorem affineExp_neg_neg_affineExp (T : Y →L[ℝ] Y) (b a : Y) :
    affineExp (-T) (-b) (affineExp T b a) = a := by
  let : NormedAlgebra ℚ (Y →L[ℝ] Y) := TauCeti.normedAlgebraRatOfReal
  have h₁ : exp (-T) * exp T = 1 := by
    rw [← exp_add_of_commute (Commute.refl T).neg_left, neg_add_cancel, exp_zero]
  have h₂ := congrArg (fun R : Y →L[ℝ] Y ↦ R b) (exp_mul_oneSubExpNegDivSelf (𝕂 := ℝ) (-T))
  have h₃ := congrArg (fun R : Y →L[ℝ] Y ↦ R a) h₁
  simp only [mul_apply_eq_comp, one_apply_eq_self] at h₂ h₃
  simp [affineExp_def, h₂, h₃]

/-- The exponential of the opposite vector field is a right inverse. -/
@[simp]
theorem affineExp_affineExp_neg_neg (T : Y →L[ℝ] Y) (b a : Y) :
    affineExp T b (affineExp (-T) (-b) a) = a := by
  simpa only [neg_neg] using affineExp_neg_neg_affineExp (-T) (-b) a

/-- **The flow of an affine vector field.** The curve `t ↦ affineExp (t T) (t b) a` is an integral
curve of `x ↦ b + T x`. It starts at `a`. -/
theorem hasDerivAt_affineExp_smul (T : Y →L[ℝ] Y) (b a : Y) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ affineExp (t • T) (t • b) a)
      (b + T (affineExp (t • T) (t • b) a)) t := by
  let : NormedAlgebra ℚ (Y →L[ℝ] Y) := TauCeti.normedAlgebraRatOfReal
  -- `t ψ(t T) = ∫₀ᵗ exp (u T) du`.
  have hψ (t : ℝ) : t • oneSubExpNegDivSelf ℝ (-(t • T)) = ∫ u in (0 : ℝ)..t, exp (u • T) := by
    rw [oneSubExpNegDivSelf_eq_integral_exp]
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun u : ℝ ↦ exp (u • T)) t
    simpa [mul_smul, smul_comm t] using h
  have hd : HasDerivAt (fun t : ℝ ↦ t • oneSubExpNegDivSelf ℝ (-(t • T))) (exp (t • T)) t := by
    simp only [hψ]
    have hc : Continuous fun u : ℝ ↦ exp (u • T) := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hcurve (t : ℝ) : affineExp (t • T) (t • b) a =
      a + (t • oneSubExpNegDivSelf ℝ (-(t • T))) (b + T a) := by
    simp [affineExp_eq_add, smul_add]
  have hmul : T * (t • oneSubExpNegDivSelf ℝ (-(t • T))) = exp (t • T) - 1 := by
    have h := mul_oneSubExpNegDivSelf (𝕂 := ℝ) (-(t • T))
    rw [neg_neg, neg_mul, neg_eq_iff_eq_neg, neg_sub] at h
    rw [mul_smul_comm, ← smul_mul_assoc, h]
  have hval : b + T (affineExp (t • T) (t • b) a) = exp (t • T) (b + T a) := by
    have h := congrArg (fun R : Y →L[ℝ] Y ↦ R (b + T a)) hmul
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h
    rw [hcurve, map_add, h]
    abel
  rw [hval, funext hcurve]
  exact (hd.clm_apply (hasDerivAt_const t (b + T a))).const_add a |>.congr_deriv (by simp)

/-- **Uniqueness of the flow of an affine vector field.** An integral curve `y` of `x ↦ b + T x` is
`t ↦ affineExp (t T) (t b) (y 0)`. -/
theorem eq_affineExp_smul_of_hasDerivAt {T : Y →L[ℝ] Y} {b : Y} {y : ℝ → Y}
    (hy : ∀ t, HasDerivAt y (b + T (y t)) t) (t : ℝ) :
    y t = affineExp (t • T) (t • b) (y 0) :=
  congrFun (ODE_solution_unique_univ (s := fun _ ↦ Set.univ) (t₀ := 0) (v := fun _ x ↦ b + T x)
    (fun _ ↦ ((LipschitzWith.const b).add T.lipschitzWith).lipschitzOnWith)
    (fun t ↦ ⟨hy t, Set.mem_univ _⟩)
    (fun t ↦ ⟨hasDerivAt_affineExp_smul T b (y 0) t, Set.mem_univ _⟩) (by simp)) t

/-- **The one-parameter group law.** Flowing along an affine vector field for time `s + t` is
flowing for time `s` and then for time `t`. -/
theorem affineExp_add_smul (T : Y →L[ℝ] Y) (b a : Y) (s t : ℝ) :
    affineExp ((s + t) • T) ((s + t) • b) a =
      affineExp (t • T) (t • b) (affineExp (s • T) (s • b) a) := by
  simpa using eq_affineExp_smul_of_hasDerivAt
    (fun r ↦ (hasDerivAt_affineExp_smul T b a (s + r)).comp_const_add s r) t

/-- **Joint analyticity.** The exponential of an affine vector field is analytic, and in particular
smooth, in the vector field and the point. -/
theorem contDiff_affineExp {n : ℕ∞ω} :
    ContDiff ℝ n fun p : (Y →L[ℝ] Y) × Y × Y ↦ affineExp p.1 p.2.1 p.2.2 := by
  simp only [affineExp_eq_add]
  exact contDiff_snd.snd.add ((contDiff_oneSubExpNegDivSelf.comp contDiff_fst.neg).clm_apply
    (contDiff_snd.fst.add (contDiff_fst.clm_apply contDiff_snd.snd)))

/-- The derivative of `(T, b, a) ↦ affineExp T b a` at the zero vector field and a point `a₀` is
`(T, b, a) ↦ a + (b + T a₀)`. -/
theorem hasFDerivAt_affineExp_zero (a₀ : Y) :
    HasFDerivAt (fun p : (Y →L[ℝ] Y) × Y × Y ↦ affineExp p.1 p.2.1 p.2.2)
      (snd ℝ Y Y ∘L snd ℝ (Y →L[ℝ] Y) (Y × Y) +
        (fst ℝ Y Y ∘L snd ℝ (Y →L[ℝ] Y) (Y × Y) + apply ℝ Y a₀ ∘L fst ℝ (Y →L[ℝ] Y) (Y × Y)))
      (0, 0, a₀) := by
  simp only [affineExp_eq_add]
  have hψ := (((contDiff_oneSubExpNegDivSelf (𝕂 := ℝ) (A := Y →L[ℝ] Y) (n := 1)).comp
    contDiff_neg).differentiable one_ne_zero).differentiableAt (x := 0) |>.hasFDerivAt
  have h₁ : HasFDerivAt (fun p : (Y →L[ℝ] Y) × Y × Y ↦ p.1) (fst ℝ _ _) (0, 0, a₀) :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun p : (Y →L[ℝ] Y) × Y × Y ↦ p.2) (snd ℝ _ _) (0, 0, a₀) :=
    hasFDerivAt_snd
  have h₃ := HasFDerivAt.comp (g := oneSubExpNegDivSelf ℝ ∘ fun T : Y →L[ℝ] Y ↦ -T)
    ((0, 0, a₀) : (Y →L[ℝ] Y) × Y × Y) hψ h₁
  refine (h₂.snd.add (h₃.clm_apply (h₂.fst.add (h₁.clm_apply h₂.snd)))).congr_fderiv ?_
  ext p <;> simp

/-! ### Families of affine vector fields

Let the vector fields `a ↦ D ξ + L ξ a` depend linearly on a parameter `ξ` in a Banach space. The
lemmas below are about the composite of `(T, b, a) ↦ affineExp T b a` with
`(ξ, a) ↦ (L ξ, D ξ, a)`, hence the `comp` in their names. -/

section Family

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (D : X →L[ℝ] Y)
  (L : X →L[ℝ] Y →L[ℝ] Y)

/-- The point `affineExp (L ξ) (D ξ) a` is an analytic function of `ξ` and `a`. -/
theorem contDiff_affineExp_comp {n : ℕ∞ω} :
    ContDiff ℝ n fun p : X × Y ↦ affineExp (L p.1) (D p.1) p.2 :=
  contDiff_affineExp.comp ((L.contDiff.comp contDiff_fst).prodMk
    ((D.contDiff.comp contDiff_fst).prodMk contDiff_snd))

/-- Along the ray through `ξ`, the point `affineExp (L (t ξ)) (D (t ξ)) a` moves with velocity
`D_x ξ = D ξ + L ξ x` at the point `x`. -/
theorem hasDerivAt_affineExp_comp_smul (ξ : X) (a : Y) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ affineExp (L (t • ξ)) (D (t • ξ)) a)
      ((D + L.flip (affineExp (L (t • ξ)) (D (t • ξ)) a)) ξ) t := by
  simpa using hasDerivAt_affineExp_smul (L ξ) (D ξ) a t

/-- The derivative of `(ξ, a) ↦ affineExp (L ξ) (D ξ) a` at `(0, a₀)` is
`(ξ, a) ↦ (D ξ + L ξ a₀) + a`. -/
theorem hasFDerivAt_affineExp_comp_zero (a₀ : Y) :
    HasFDerivAt (fun p : X × Y ↦ affineExp (L p.1) (D p.1) p.2)
      ((D + L.flip a₀).coprod (.id ℝ Y)) (0, a₀) := by
  have hf : HasFDerivAt (fun p : X × Y ↦ (L p.1, D p.1, p.2))
      ((L ∘L fst ℝ X Y).prod ((D ∘L fst ℝ X Y).prod (snd ℝ X Y))) (0, a₀) :=
    ((L ∘L fst ℝ X Y).prod ((D ∘L fst ℝ X Y).prod (snd ℝ X Y))).hasFDerivAt
  have hg := hasFDerivAt_affineExp_zero a₀
  rw [show ((0 : Y →L[ℝ] Y), (0 : Y), a₀) = (L (0 : X), D (0 : X), a₀) by simp] at hg
  refine (HasFDerivAt.comp (g := fun p : (Y →L[ℝ] Y) × Y × Y ↦ affineExp p.1 p.2.1 p.2.2)
    ((0 : X), a₀) hg hf).congr_fderiv ?_
  ext p <;> simp

end Family

end ContinuousLinearMap
