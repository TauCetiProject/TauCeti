/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Splitting off a line along a functional, with the sum norm

Let `e` be a vector of a seminormed space `E` and `φ` a continuous linear functional with
`φ e = 1`. Then `E` is the topological direct sum of the line through `e` and `ker φ`, the
projections being `P a = φ a • e` and `1 - P`. `ContinuousLinearMap.sumNormEquiv` records this
splitting as a continuous linear equivalence `a ↦ (φ a, a - φ a • e)` with `WithLp 1 (𝕜 × ker φ)`.
Pulling back the `ℓ¹` norm gives the *sum norm* `‖φ a‖ + ‖a - φ a • e‖`
(`ContinuousLinearMap.norm_sumNormEquiv`), which is equivalent to the original norm: it is at most
`‖φ‖ + ‖1 - P‖` times it (`ContinuousLinearMap.norm_sumNormEquiv_le`), hence at most
`‖P‖ + ‖1 - P‖` times it when `1 ≤ ‖e‖`, and it dominates it when `‖e‖ ≤ 1`
(`ContinuousLinearMap.norm_le_norm_sumNormEquiv`). Over `ℝ` or `ℂ`, the Hahn–Banach theorem
provides, for every `e` of nonzero norm, a functional `φ` with `φ e = 1` and `‖φ‖ = ‖e‖⁻¹`
(`TauCeti.exists_dual_apply_eq_one_norm_eq_inv`).

For a unital normed algebra and `e = 1` this splits off the scalars, but the sum norm need not be
submultiplicative; `TauCeti/Analysis/Normed/Algebra/SumNormCounterexample.lean` gives an example.

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, §§1.3–1.5.
-/

public section

open WithLp

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For `φ e = 1`, the splitting `a ↦ (φ a, a - φ a • e)` of `E` into the scalars and `ker φ`,
with the `ℓ¹` norm on the pair. The norm of the image is the sum norm
`‖φ a‖ + ‖a - φ a • e‖` (`ContinuousLinearMap.norm_sumNormEquiv`). -/
noncomputable def sumNormEquiv (φ : StrongDual 𝕜 E) (e : E) (h : φ e = 1) :
    E ≃L[𝕜] WithLp 1 (𝕜 × φ.ker) :=
  (ContinuousLinearEquiv.equivOfRightInverse φ (toSpanSingleton 𝕜 e) fun c ↦ by
    simp [h]).trans (prodContinuousLinearEquiv 1 𝕜 𝕜 φ.ker).symm

variable (φ : StrongDual 𝕜 E) (e : E) (h : φ e = 1)

/-- The scalar coordinate of the splitting is the value of the functional. -/
@[simp]
theorem sumNormEquiv_fst (a : E) : (sumNormEquiv φ e h a).fst = φ a := (rfl)

/-- The kernel coordinate of the splitting is `a - φ a • e`. -/
@[simp]
theorem coe_sumNormEquiv_snd (a : E) : ((sumNormEquiv φ e h a).snd : E) = a - φ a • e := by
  simp [sumNormEquiv]

/-- The inverse of the splitting adds the scalar multiple of `e` to the kernel component. -/
@[simp]
theorem sumNormEquiv_symm_apply (x : WithLp 1 (𝕜 × φ.ker)) :
    (sumNormEquiv φ e h).symm x = x.fst • e + x.snd := by
  simp [sumNormEquiv]

/-- The norm transported by the splitting is the sum norm `‖φ a‖ + ‖a - φ a • e‖`. -/
theorem norm_sumNormEquiv (a : E) :
    ‖sumNormEquiv φ e h a‖ = ‖φ a‖ + ‖a - φ a • e‖ := by
  rw [prod_norm_eq_of_L1, sumNormEquiv_fst, ← Submodule.norm_coe, coe_sumNormEquiv_snd]

/-- When `‖e‖ ≤ 1`, the sum norm dominates the original norm. -/
theorem norm_le_norm_sumNormEquiv (he : ‖e‖ ≤ 1) (a : E) : ‖a‖ ≤ ‖sumNormEquiv φ e h a‖ := by
  rw [norm_sumNormEquiv]
  calc ‖a‖ = ‖φ a • e + (a - φ a • e)‖ := by rw [add_sub_cancel]
    _ ≤ ‖φ a‖ * ‖e‖ + ‖a - φ a • e‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
    _ ≤ ‖φ a‖ + ‖a - φ a • e‖ := by
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) he

/-- The sum norm is at most `‖φ‖ + ‖1 - P‖` times the original norm, where `P = φ.smulRight e`
is the projection `a ↦ φ a • e`. -/
theorem norm_sumNormEquiv_le (a : E) :
    ‖sumNormEquiv φ e h a‖ ≤ (‖φ‖ + ‖1 - φ.smulRight e‖) * ‖a‖ := by
  have h₂ : ‖a - φ a • e‖ ≤ ‖1 - φ.smulRight e‖ * ‖a‖ := by
    simpa using (1 - φ.smulRight e).le_opNorm a
  rw [norm_sumNormEquiv, add_mul]
  exact add_le_add (φ.le_opNorm a) h₂

/-- When `1 ≤ ‖e‖`, the sum norm is at most `‖P‖ + ‖1 - P‖` times the original norm, where
`P = φ.smulRight e` is the projection `a ↦ φ a • e` onto the line through `e`. -/
theorem norm_sumNormEquiv_le_norm_smulRight_add (he : 1 ≤ ‖e‖) (a : E) :
    ‖sumNormEquiv φ e h a‖ ≤ (‖φ.smulRight e‖ + ‖1 - φ.smulRight e‖) * ‖a‖ := by
  refine (norm_sumNormEquiv_le φ e h a).trans ?_
  gcongr
  rw [norm_smulRight_apply]
  exact le_mul_of_one_le_right (norm_nonneg _) he

end ContinuousLinearMap

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Hahn–Banach: a vector of nonzero norm is sent to `1` by a functional of norm `‖e‖⁻¹`. This
extends the functional `c • e ↦ c` on the line through `e` without increasing its norm. -/
theorem exists_dual_apply_eq_one_norm_eq_inv {e : E} (he : ‖e‖ ≠ 0) :
    ∃ φ : StrongDual 𝕜 E, φ e = 1 ∧ ‖φ‖ = ‖e‖⁻¹ := by
  obtain ⟨g, hg, hge⟩ := exists_dual_vector 𝕜 e he
  refine ⟨((‖e‖⁻¹ : ℝ) : 𝕜) • g, ?_, ?_⟩
  · rw [smul_apply, hge, smul_eq_mul, ← RCLike.ofReal_mul, inv_mul_cancel₀ he,
      RCLike.ofReal_one]
  · rw [norm_smul, hg, mul_one, RCLike.norm_ofReal, abs_inv, abs_norm]

end TauCeti
