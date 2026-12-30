/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.RiemannFan

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Scalar conservation laws as hyperbolic systems

A scalar conservation law `∂ₜu + ∂ₓf(u) = 0` is the system with `m = 1`, with states
`Fin 1 → ℝ`. Its only characteristic speed is `f'(u)` and its eigenvector is the constant `1`.
A scalar flux is strictly hyperbolic as soon as it is `C²`, since its speed is then `C¹`, a single
speed is trivially increasing in the family index, and `1` is an eigenvector of every
one-dimensional linear map.

## Main definitions

* `TauCeti.scalarEigenvector`: the eigenvector `1` of a scalar law.

## Main statements

* `TauCeti.isStrictlyHyperbolicOn_scalar`: a `C²` scalar flux whose Jacobian is multiplication
  by `lam` is strictly hyperbolic with speed `lam`.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Applied Mathematical Sciences 152, Springer, 2015, Chapter 5.
-/

public section

namespace TauCeti

/-- The eigenvector `1` of a scalar conservation law. -/
def scalarEigenvector (_ : Fin 1) (_ : Fin 1 → ℝ) : Fin 1 → ℝ := 1

/-- Unfolds `TauCeti.scalarEigenvector`. -/
@[simp]
theorem scalarEigenvector_apply (k : Fin 1) (u : Fin 1 → ℝ) : scalarEigenvector k u = 1 :=
  (rfl)

/-- **A scalar flux is strictly hyperbolic** on an open set `U`, with speed `lam` and eigenvector
`1`, when it is `C²` on `U` and the Jacobian maps `1` to `lam u • 1`; the speed is then `C¹`. -/
theorem isStrictlyHyperbolicOn_scalar {f : (Fin 1 → ℝ) → Fin 1 → ℝ} {U : Set (Fin 1 → ℝ)}
    {lam : Fin 1 → (Fin 1 → ℝ) → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hfd : ∀ u ∈ U, ∀ k, fderiv ℝ f u 1 = lam k u • 1) :
    IsStrictlyHyperbolicOn f U lam scalarEigenvector where
  isOpen := hU
  contDiffOn_flux := hf
  contDiffOn_speed k :=
    (contDiffOn_pi.1 ((hf.fderiv_of_isOpen hU (by norm_num)).clm_apply
      (contDiffOn_const (c := (1 : Fin 1 → ℝ)))) 0).congr fun u hu ↦ by simp [hfd u hu k]
  contDiffOn_eigenvector _ := contDiffOn_const
  strictMono_speed _ _ := Subsingleton.strictMono _
  hasEigenvector u hu k :=
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hfd u hu k), one_ne_zero⟩

end TauCeti
