/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.Complex.AppellHumbert.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# The invariant metric of Appell–Humbert data

Let `D = (B, χ)` be an Appell–Humbert datum for a subgroup `L` of a complex normed space `V`
(`TauCeti.AppellHumbertData`). Its factor of automorphy has absolute value

`|e_l (z)| = exp ((Re B (z + l, z + l) - Re B (z, z)) / 2)`

(`TauCeti.AppellHumbertData.norm_factor_eq_exp_sub`), since the real part of `B` is symmetric. So
for a function `f` with `f (z + l) = e_l (z) f (z)`, for instance a theta function, the function
`|f (z)|² exp (-Re B (z, z))` is `L`-periodic
(`TauCeti.AppellHumbertData.periodic_norm_sq_mul_exp`). In other words, `exp (-Re B (z, z))` is a
Hermitian metric on the trivial line bundle on `V` that is invariant under the action of `L` through
the factor of automorphy, and it defines a metric on the line bundle of `D` on `V ⧸ L`. This metric
is `TauCeti.AppellHumbertData.fiberMetric`; it is real smooth
(`TauCeti.AppellHumbertData.contDiff_fiberMetric`) and invariant
(`TauCeti.AppellHumbertData.fiberMetric_add_factor_mul_factor_mul`). For the datum of a Hermitian
form `H` (`TauCeti.AppellHumbertData.ofHermitian`), where `B (u, z) = π H (z, u)`, it is the
classical metric `exp (-π H (z, z))`.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, Chapter 2.
-/

public section

open Complex
open scoped ContDiff

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  (D : AppellHumbertData L)

/-- The absolute value of the factor of automorphy is a coboundary: it is
`exp ((Re B (z + l, z + l) - Re B (z, z)) / 2)`. -/
theorem norm_factor_eq_exp_sub (l : L) (z : V) :
    ‖D.factor l z‖ =
      Real.exp (((D.form (z + l) (z + l)).re - (D.form z z).re) / 2) := by
  rw [norm_factor]
  congr 1
  simp only [map_add, _root_.add_apply, add_re, D.re_form_comm z l]
  ring

/-- **The metric `exp (-Re B (z, z))` is invariant**: if `f (z + l) = e_l (z) f (z)`, then the
function `|f (z)|² exp (-Re B (z, z))` has the period `l`. -/
theorem periodic_norm_sq_mul_exp {f : V → ℂ} {l : L}
    (hf : ∀ z, f (z + l) = D.factor l z * f z) :
    Function.Periodic (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-(D.form z z).re)) l := fun z ↦ by
  simp only [hf, norm_mul, norm_factor_eq_exp_sub, mul_pow, ← Real.exp_natCast_mul]
  rw [mul_right_comm, ← Real.exp_add, mul_comm]
  congr 2
  push_cast
  ring

/-- The Hermitian metric `exp (-Re B (z, z)) Re (conj v w)` on the trivial line bundle on `V`, as a
family of real inner products on `ℂ`. -/
noncomputable def fiberMetric (z : V) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Real.exp (-(D.form z z).re) • (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

/-- The metric `exp (-Re B (z, z)) Re (conj v w)` on the trivial line bundle, evaluated. -/
@[simp]
theorem fiberMetric_apply (z : V) (v w : ℂ) :
    D.fiberMetric z v w = Real.exp (-(D.form z z).re) * inner ℝ v w := by
  simp only [fiberMetric, smul_apply, smul_eq_mul]
  -- `simp` does not apply this lemma, whose left side is conjugate-linear in `v`, over `ℝ`.
  exact congrArg _ (innerSL_apply_apply ℝ v w)

/-- The function `z ↦ B (z, z)` of an Appell–Humbert datum is real smooth. -/
theorem contDiff_form_apply_self {n : ℕ∞ω} : ContDiff ℝ n fun z ↦ D.form z z := by
  simpa using
    ((ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).comp D.form).contDiff_apply_self (n := n)

/-- The metric `exp (-Re B (z, z)) Re (conj v w)` depends smoothly on `z`. -/
theorem contDiff_fiberMetric : ContDiff ℝ ∞ D.fiberMetric := by
  refine contDiff_clm_apply_iff.2 fun v ↦ contDiff_clm_apply_iff.2 fun w ↦ ?_
  simp only [fiberMetric_apply]
  exact (reCLM.contDiff.comp D.contDiff_form_apply_self).neg.exp.mul contDiff_const

/-- The metric is invariant under the factor of automorphy. -/
theorem fiberMetric_add_factor_mul_factor_mul (l : L) (z : V) (v w : ℂ) :
    D.fiberMetric (z + l) (D.factor l z * v) (D.factor l z * w) = D.fiberMetric z v w := by
  have h := real_inner_smul_smul (D.factor l z) v w
  rw [smul_eq_mul, smul_eq_mul] at h
  rw [fiberMetric_apply, fiberMetric_apply, h, norm_factor_eq_exp_sub, ← mul_assoc,
    ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

end TauCeti.AppellHumbertData
