/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import TauCeti.Analysis.Complex.DividedDifference.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Complex.DividedDifference.Analytic
import TauCeti.Analysis.Complex.PartialDeriv.Degree

/-!
# Coordinate polynomial degree control for `partialDslope`

The coordinate divided difference `TauCeti.partialDslope i` at `ζ` agrees with Euclidean division
by `X - C ζ` along polynomial coordinate lines in direction `i`, lowers polynomial degree in `z i`
by one, and preserves polynomial degree bounds in every other coordinate `j ≠ i` for entire
functions (by commuting with iterated partial derivatives `∂ⱼ^n` via
`TauCeti.exists_degree_lt_of_comm_iterate_partialDeriv`).

## Main results

* `TauCeti.partialDslope_update_eq_eval_divByMonic`: exact polynomial division formula
  `partialDslope i f ζ (update z i w) = (P /ₘ (X - C ζ)).eval w`.
* `TauCeti.exists_degree_lt_and_partialDslope_eq_eval`: coordinate polynomial degree preservation
  under `partialDslope`.
-/

public section

open Function Polynomial

namespace TauCeti

variable {ι : Type*} [DecidableEq ι]

/-- If `f` agrees with a polynomial `P` along the `i`-th coordinate line through `z`, then
`partialDslope i f ζ` agrees with `P /ₘ (X - C ζ)` along that line. -/
theorem partialDslope_update_eq_eval_divByMonic {f : (ι → ℂ) → ℂ} {i : ι} {ζ : ℂ}
    {z : ι → ℂ} {P : ℂ[X]} (hP : ∀ w, f (update z i w) = P.eval w) (w : ℂ) :
    partialDslope i f ζ (update z i w) = (P /ₘ (X - C ζ)).eval w := by
  have hPdiv : P = C (P.eval ζ) + (X - C ζ) * (P /ₘ (X - C ζ)) := by
    conv_lhs => rw [← modByMonic_add_div P (X - C ζ), modByMonic_X_sub_C_eq_C_eval]
  have hfun : (fun u ↦ f (update (update z i w) i u)) =
      (fun _ ↦ P.eval ζ) + ((fun u ↦ u - ζ) * fun u ↦ (P /ₘ (X - C ζ)).eval u) := by
    ext u
    simp only [update_idem, hP, Pi.add_apply, Pi.mul_apply]
    conv_lhs => rw [hPdiv]
    simp
  rw [partialDslope_apply, update_self, hfun,
    dslope_add (differentiableAt_const _) (by fun_prop), Pi.add_apply, dslope_const,
    Pi.zero_apply, zero_add, dslope_mul (by fun_prop) (by fun_prop)]
  have hderiv : dslope (fun u : ℂ ↦ u - ζ) ζ w = 1 := by
    rcases eq_or_ne w ζ with rfl | hw
    · simp
    · simp [dslope_of_ne _ hw, slope_def_field, sub_ne_zero.mpr hw]
  simp [hderiv]

/-- **Coordinate degree preservation under `partialDslope`.** If `f` is entire and a polynomial of
degree strictly less than `d` in coordinate `j`, then so is `partialDslope i f ζ`. -/
theorem exists_degree_lt_and_partialDslope_eq_eval [Finite ι] {f : (ι → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (i j : ι) (ζ : ℂ) {d : WithBot ℕ}
    (hdeg : ∀ y, ∃ Q : ℂ[X], Q.degree < d ∧ ∀ w, f (update y j w) = Q.eval w) (z : ι → ℂ) :
    ∃ Q : ℂ[X], Q.degree < d ∧ ∀ w, partialDslope i f ζ (update z j w) = Q.eval w := by
  by_cases hij : j = i
  · subst hij
    obtain ⟨P, hPdeg, hP⟩ := hdeg z
    exact ⟨P /ₘ (X - C ζ), (degree_divByMonic_le P _).trans_lt hPdeg,
      partialDslope_update_eq_eval_divByMonic hP⟩
  · exact exists_degree_lt_of_comm_iterate_partialDeriv (fun g ↦ partialDslope i g ζ) hf
      (differentiable_partialDslope hf i ζ) (iterate_partialDeriv_partialDslope_of_ne hf hij ζ)
      (partialDslope_zero_fun i ζ) hdeg z

end TauCeti
