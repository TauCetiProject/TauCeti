/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

/-!
# Hamilton's equations on a linear cotangent space

On the normed linear cotangent space `T*V = V × V'`, with tautological one-form `λ = p dq`
(`TauCeti.cotangentLiouvilleForm`), the canonical symplectic form `ω = dλ`
(`TauCeti.strongDualCotangentSymplecticForm`) and Hamiltonian vector fields with
`ω(X_H, ·) = -dH` (`TauCeti.SymplecticForm.hamiltonianVectorField`) give the Hamilton equations
of classical mechanics. If `dH(x)(δq, δp) = α(δq) + δp(b)`, so that `α = ∂H/∂q` and
`b = ∂H/∂p`, then `X_H(x) = (b, -α)`, that is `q' = ∂H/∂p` and `p' = -∂H/∂q`
(`TauCeti.strongDualCotangentSymplecticForm_hamiltonianVectorField`).

## References

* C. Wendl, *Signs (or how to annoy a symplectic topologist)*, 2015, for the sign conventions.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1 (Hamiltonian vector fields) and Section 3.2 (cotangent bundles).
-/

public section

noncomputable section

namespace TauCeti

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Hamilton's equations on the cotangent space.** If the derivative of `H` at `x` is
`(δq, δp) ↦ α(δq) + δp(b)`, so that `α = ∂H/∂q` and `b = ∂H/∂p`, then the Hamiltonian vector
field of `H` at `x` is `(b, -α)`. -/
theorem strongDualCotangentSymplecticForm_hamiltonianVectorField
    {H : V × StrongDual ℝ V → ℝ} {x : V × StrongDual ℝ V} {α : StrongDual ℝ V} {b : V}
    (hH : HasFDerivAt H (α.comp (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V)) +
      (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.snd ℝ V (StrongDual ℝ V))) x) :
    strongDualCotangentSymplecticForm.hamiltonianVectorField H x = (b, -α) := by
  rw [eq_comm, eq_hamiltonianVectorField_iff, hH.fderiv]
  intro v
  simp only [strongDualCotangentSymplecticForm_apply, add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply, neg_apply]
  ring

end TauCeti
