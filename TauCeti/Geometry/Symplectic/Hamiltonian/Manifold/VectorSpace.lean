/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Hamiltonian flows of a symplectic vector space as manifold flows

Let `(V, ω)` be a finite-dimensional symplectic vector space and `H : V → ℝ` a Hamiltonian whose
vector field `X_H`, `ω(X_H, ·) = dH` (`TauCeti.SymplecticForm.hamiltonianVectorField`), is globally
Lipschitz, with flow `φ_t` (`TauCeti.SymplecticForm.hamiltonianFlow`). The same data read on `V` as
a manifold modelled on itself, with the constant symplectic form `ω.constSmooth`, have the
Hamiltonian vector field of the manifold theory
(`TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth`). This file identifies the two flows:

* the orbits of `φ_t` are integral curves of the Hamiltonian vector field of `ω.constSmooth`
  (`TauCeti.SymplecticForm.isMIntegralCurve_hamiltonianFlow_constSmooth`);
* the Hamiltonian vector field of `ω.constSmooth` is complete as soon as `X_H` is globally
  Lipschitz (`TauCeti.SymplecticForm.isCompleteVectorField_hamiltonianVectorField_constSmooth`);
* under the same Lipschitz assumption its flow is `φ_t`
  (`TauCeti.SymplecticForm.flowOf_hamiltonianVectorField_constSmooth`).

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, §3.1 (Hamiltonian flows).
-/

public section

noncomputable section

open Set
open scoped Manifold NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {H : V → ℝ} {L : ℝ≥0}

/-- The orbits of the Hamiltonian flow of the linear theory are integral curves of the Hamiltonian
vector field of the constant symplectic form. -/
theorem isMIntegralCurve_hamiltonianFlow_constSmooth
    (hX : LipschitzWith L (ω.hamiltonianVectorField H)) (x : V) :
    IsMIntegralCurve (fun t ↦ ω.hamiltonianFlow H hX t x)
      (ω.constSmooth.hamiltonianVectorField H) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, isMIntegralCurveOn_iff_isIntegralCurveOn,
    hamiltonianVectorField_constSmooth]
  exact fun t _ ↦ (ω.hasDerivAt_hamiltonianFlow H hX x t).hasDerivWithinAt

/-- The Hamiltonian vector field of a constant symplectic form is complete when the Hamiltonian
vector field of the linear theory is globally Lipschitz. -/
theorem isCompleteVectorField_hamiltonianVectorField_constSmooth
    (hX : LipschitzWith L (ω.hamiltonianVectorField H)) :
    IsCompleteVectorField (ω.constSmooth.hamiltonianVectorField H) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨_, by simp, ω.isMIntegralCurve_hamiltonianFlow_constSmooth hX x⟩

/-- **The two Hamiltonian flows agree.** For a Hamiltonian with globally Lipschitz vector
field, the flow of the Hamiltonian vector field of the constant symplectic form `ω.constSmooth` is
the Hamiltonian flow of the linear theory. -/
theorem flowOf_hamiltonianVectorField_constSmooth
    (hX : LipschitzWith L (ω.hamiltonianVectorField H)) (t : ℝ) :
    flowOf (ω.constSmooth.hamiltonianVectorField H) t = ω.hamiltonianFlow H hX t := by
  funext x
  have hc := ω.isCompleteVectorField_hamiltonianVectorField_constSmooth hX
  obtain ⟨γ, a, b, hγ, hx, h0, ht, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp (hc.mem_flowDomain t x))
  rw [isMIntegralCurveOn_iff_isIntegralCurveOn, hamiltonianVectorField_constSmooth] at hγ
  rw [flowOf_apply, heq, hamiltonianFlow_eq, ← hx]
  exact eq_flowOfLipschitz_of_isIntegralCurveOn hX hγ (ordConnected_Ioo.uIcc_subset h0 ht)

end TauCeti.SymplecticForm
