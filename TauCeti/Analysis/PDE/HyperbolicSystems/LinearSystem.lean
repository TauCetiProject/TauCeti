/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HyperbolicSystems.RiemannFan

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linear hyperbolic systems

A linear system `∂ₜu + ∂ₓ(A u) = 0`, for a linear map `A` of `Fin m → ℝ` with strictly increasing
eigenvalues `c 0 < ⋯ < c (m - 1)` and eigenvectors `v k`, is strictly hyperbolic with the constant
speeds `c k` and eigenvectors `v k`, since the Jacobian of `A` is `A` at every state. A field with
constant speed is linearly degenerate, so a linear system has no rarefaction fans: this is the
negative control of the classification of characteristic fields. Scalar linear transport
`∂ₜu + c ∂ₓu = 0` is the case `m = 1`, `A = c • id`.

## Main statements

* `TauCeti.isStrictlyHyperbolicOn_linear`: a linear system with strictly increasing eigenvalues
  is strictly hyperbolic.
* `TauCeti.isLinearlyDegenerateOn_const`: a field with constant speed is linearly degenerate.
* `TauCeti.not_isRarefactionFan_const`: a field with constant speed has no rarefaction fans.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, § 2.1 and § 7.3.
-/

public section

open Set

namespace TauCeti

variable {m : ℕ}

/-- **Linear systems are strictly hyperbolic.** A linear map `A` of `Fin m → ℝ` with eigenvectors
`v k` for the strictly increasing eigenvalues `c k` is a strictly hyperbolic flux on all states,
with the constant speeds `c k` and eigenvectors `v k`. -/
theorem isStrictlyHyperbolicOn_linear (A : (Fin m → ℝ) →L[ℝ] Fin m → ℝ) {c : Fin m → ℝ}
    {v : Fin m → Fin m → ℝ} (hc : StrictMono c)
    (hv : ∀ k, Module.End.HasEigenvector A.toLinearMap (c k) (v k)) :
    IsStrictlyHyperbolicOn A univ (fun k _ ↦ c k) (fun k _ ↦ v k) where
  isOpen := isOpen_univ
  contDiffOn_flux := A.contDiff.contDiffOn
  contDiffOn_speed _ := contDiffOn_const
  contDiffOn_eigenvector _ := contDiffOn_const
  strictMono_speed _ _ := hc
  hasEigenvector u _ k := by
    rw [A.fderiv]
    exact hv k

/-- **A field with constant speed is linearly degenerate**, on every set of states. -/
theorem isLinearlyDegenerateOn_const (c : Fin m → ℝ) (r : Fin m → (Fin m → ℝ) → Fin m → ℝ)
    (k : Fin m) (U : Set (Fin m → ℝ)) : IsLinearlyDegenerateOn (fun k _ ↦ c k) r k U :=
  isLinearlyDegenerateOn_iff.2 fun _ _ ↦ by simp

/-- **A field with constant speed has no rarefaction fans**; in particular a linear system has
none. -/
theorem not_isRarefactionFan_const (c : Fin m → ℝ) (r : Fin m → (Fin m → ℝ) → Fin m → ℝ)
    (k : Fin m) (W : ℝ → Fin m → ℝ) (σ τ : ℝ) :
    ¬IsRarefactionFan (fun k _ ↦ c k) r k W σ τ := fun hR ↦
  (isLinearlyDegenerateOn_const c r k univ).not_isRarefactionFan (left_mem_Icc.2 hR.lt.le)
    (mem_univ _) (differentiableAt_const _) hR

/-- Scalar linear transport `∂ₜu + c ∂ₓu = 0` is strictly hyperbolic with speed `c` and
eigenvector `1`. -/
example (c : ℝ) :
    IsStrictlyHyperbolicOn (c • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) univ (fun _ _ ↦ c)
      (fun _ _ ↦ 1) :=
  isStrictlyHyperbolicOn_linear _ (c := fun _ ↦ c) (Subsingleton.strictMono _) fun _ ↦
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by simp), one_ne_zero⟩

end TauCeti
