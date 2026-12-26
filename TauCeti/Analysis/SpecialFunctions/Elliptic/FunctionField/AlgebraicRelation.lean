/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Order
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.AlgebraicRelation
import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Degree

/-!
# The algebraic relation between two elliptic functions

Let `L` be a period pair and `X = ℂ / L` its torus. An elliptic function `f` descends to a
meromorphic function on `X` (`PeriodPair.IsEllipticFunction.toMeromorphicFunction`), whose degree as
a map to the Riemann sphere is the order of `f`
(`PeriodPair.IsEllipticFunction.degree_toMeromorphicFunction`).

Two meromorphic functions on a compact connected Riemann surface, one of them nonconstant, satisfy
a nonzero polynomial relation of degree at most the degree of the first in the second variable and
at most the degree of the second in the first
(`TauCeti.RiemannSurface.MeromorphicFunction.exists_aeval_eq_zero_degreeOf_le_degree`).
Read through the descent this is Whittaker and Watson's **algebraic relation between two elliptic
functions** (`PeriodPair.IsEllipticFunction.exists_mvPolynomial_eval_eq_zero`): elliptic functions
`f`, `g` of orders `m`, `n`, not both constant off a discrete set, satisfy `P(f, g) = 0` off a
discrete set for a nonzero polynomial `P` of degree at most `n` in the first variable and at most
`m` in the second. For instance `℘` and `℘'`, of orders `2` and `3`, satisfy
`Y² - 4X³ + g₂X + g₃ = 0`, which attains both bounds.

## Main results

* `PeriodPair.IsEllipticFunction.exists_mvPolynomial_eval_eq_zero`: two elliptic functions, one
  of them not constant off a discrete set, satisfy an algebraic relation with the degree bounds of
  Whittaker and Watson.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §20.54, p. 452.
-/

public section

open Filter TauCeti.RiemannSurface

namespace PeriodPair

variable {L : PeriodPair} {f g : ℂ → ℂ}

namespace IsEllipticFunction

/-- The descent of an elliptic function that is not constant off a discrete set takes two
distinct values on the torus. -/
private theorem exists_toMeromorphicFunction_ne (hf : L.IsEllipticFunction f)
    (hc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ∃ x₁ x₂, hf.toMeromorphicFunction x₁ ≠ hf.toMeromorphicFunction x₂ := by
  refine MeromorphicFunction.exists_apply_ne_of_notMem_range_algebraMap fun ⟨c, hc'⟩ ↦ hc ⟨c, ?_⟩
  rw [← toMeromorphicFunction_eq_iff hf (.const L c), toMeromorphicFunction_const, hc']

/-- A polynomial in two elliptic functions descends to the same polynomial in their descents, so
it vanishes off a discrete set when the latter vanishes. -/
private theorem eventuallyEq_eval_zero (hf : L.IsEllipticFunction f)
    (hg : L.IsEllipticFunction g) {P : MvPolynomial (Fin 2) ℂ}
    (hP : MvPolynomial.aeval ![hf.toMeromorphicFunction, hg.toMeromorphicFunction] P = 0) :
    (fun z ↦ MvPolynomial.eval ![f z, g z] P) =ᶠ[codiscrete ℂ] 0 := by
  let a : L.ellipticSubalgebra := ⟨f, mem_ellipticSubalgebra.2 hf⟩
  let b : L.ellipticSubalgebra := ⟨g, mem_ellipticSubalgebra.2 hg⟩
  -- The function `z ↦ P(f z, g z)` is the elliptic function `P(a, b)`.
  have hab : ((MvPolynomial.aeval ![a, b] P : L.ellipticSubalgebra) : ℂ → ℂ) =
      fun z ↦ MvPolynomial.eval ![f z, g z] P := funext fun z ↦ by
    have hz : (fun i ↦ ((Pi.evalAlgHom ℂ (fun _ ↦ ℂ) z).comp L.ellipticSubalgebra.val)
        (![a, b] i)) = ![f z, g z] := funext fun i ↦ by fin_cases i <;> simp [a, b]
    have h := MvPolynomial.comp_aeval_apply (f := ![a, b])
      ((Pi.evalAlgHom ℂ (fun _ ↦ ℂ) z).comp L.ellipticSubalgebra.val) P
    rw [hz, AlgHom.comp_apply, Pi.evalAlgHom_apply, Subalgebra.coe_val] at h
    simpa [MvPolynomial.coe_aeval_eq_eval] using h
  have h := (mem_ellipticSubalgebra.1 (MvPolynomial.aeval ![a, b] P).property)
  have hzero : h.toMeromorphicFunction = (IsEllipticFunction.const L 0).toMeromorphicFunction := by
    have hab' : (fun i ↦ L.toMeromorphicFunctionAlgHom (![a, b] i)) =
        ![hf.toMeromorphicFunction, hg.toMeromorphicFunction] := funext fun i ↦ by
      fin_cases i <;> simp [a, b]
    rw [toMeromorphicFunction_const, map_zero, ← toMeromorphicFunctionAlgHom_apply,
      MvPolynomial.comp_aeval_apply, hab', hP]
  have := (toMeromorphicFunction_eq_iff h _).1 hzero
  rwa [hab] at this

/-- **The algebraic relation between two elliptic functions** (Whittaker–Watson §20.54). Two
elliptic functions `f` and `g` for `L`, not both constant off a discrete set, satisfy
`P(f, g) = 0` off a discrete set for a nonzero polynomial `P` in two variables whose degree in the
second variable is at most the order of `f`, and whose degree in the first is at most the order of
`g`. -/
theorem exists_mvPolynomial_eval_eq_zero (hf : L.IsEllipticFunction f)
    (hg : L.IsEllipticFunction g)
    (hc : (¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) ∨ ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 1 ≤ L.ellipticOrder f ∧
      P.degreeOf 0 ≤ L.ellipticOrder g ∧
      (fun z ↦ MvPolynomial.eval ![f z, g z] P) =ᶠ[codiscrete ℂ] 0 := by
  obtain ⟨P, hP, hPfg, hP₁, hP₀⟩ := MeromorphicFunction.exists_aeval_eq_zero_degreeOf_le_degree
    (hc.imp hf.exists_toMeromorphicFunction_ne hg.exists_toMeromorphicFunction_ne)
  rw [degree_toMeromorphicFunction] at hP₁ hP₀
  exact ⟨P, hP, hP₁, hP₀, eventuallyEq_eval_zero hf hg hPfg⟩

end IsEllipticFunction

end PeriodPair
