/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Algebra.Polynomial.Roots

/-!
# Analytic roots with constant multiplicity

A continuous root of an analytic polynomial family is analytic if its positive multiplicity
is locally constant. This includes repeated roots: the derivative of order one less than that
multiplicity has a simple root, to which the analytic implicit-root theorem applies.

This supplies the analytic regularity of continuous root sections when delineability has
already established constant multiplicities. The polynomial degree need only be locally bounded;
no separability of the original family is required.

The reduction to a simple root does not depend on the regularity of the coefficients
(`isRoot_iterate_derivative_pred_and_eval_derivative_ne_zero_of_eventually_rootMultiplicity_eq`,
in `TauCeti.Algebra.Polynomial.Roots`): it serves the analytic theorem here and its smooth
counterpart `TauCeti.Polynomial.contDiffAt_of_eventually_rootMultiplicity_eq`.

## References

S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*,
Springer (1998), 242–268 (analytic delineability).
-/

public section

open Filter Polynomial Topology

namespace TauCeti.Polynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : E → 𝕜[X]} {r : E → 𝕜} {x₀ : E} {d m : ℕ}

/-- A continuous root of an analytic polynomial family is analytic wherever its positive
multiplicity is locally constant. The degrees of the fibers need only be locally bounded. -/
theorem analyticAt_of_eventually_rootMultiplicity_eq
    (hF : ∀ i ≤ d, AnalyticAt 𝕜 (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) (hr : ContinuousAt r x₀)
    (hm : 0 < m) (hmult : ∀ᶠ x in 𝓝 x₀, (F x).rootMultiplicity (r x) = m) :
    AnalyticAt 𝕜 r x₀ := by
  obtain ⟨hmd, hdegree, hroot, hsimple⟩ :=
    isRoot_iterate_derivative_pred_and_eval_derivative_ne_zero_of_eventually_rootMultiplicity_eq
      (pure_le_nhds x₀) hdeg hm hmult
  refine analyticAt_of_eventually_isRoot (fun i hi ↦ ?_) hdegree hr hroot hsimple
  simp only [coeff_iterate_derivative, nsmul_eq_mul]
  exact (hF _ (by omega)).const_smul (c := ((i + (m - 1)).descFactorial (m - 1) : 𝕜))

end TauCeti.Polynomial
