/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Geometry.Symplectic.ConleyZehnder.Rotation

/-!
# Rotating the time origin of a Hamiltonian orbit

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H : ℝ → V → ℝ` a time-dependent
Hamiltonian of period one in time and `x` a one-periodic orbit of `H`. Moving the time origin by
`a`, the Hamiltonian `H_a(t) = H(t + a)` has the rotated orbit `x_a(t) = x(t + a)`. This is how an
end of a Floer solution reads when its asymptotic marker is rotated: for instance the input
exchange `w ↦ 1 - w` of a pair of pants turns its output end by half a period, so that the
exchanged end Hamiltonian is `H_∞(t + 1/2)`. This file shows that the nondegeneracy and the
Conley–Zehnder index of the orbit, which decide whether it generates the Floer complex and in which
degree, do not see the rotation.

The nondegeneracy, and the Lipschitz suspension of `H_a` it is stated with, are in
`TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent`
(`TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_comp_add_right` and
`TauCeti.SymplecticForm.lipschitzWith_timeDependentHamiltonianSuspension_comp_add_right`): the
return map of the linearized equation along `x_a` is `Ψ(a) Ψ(1) Ψ(a)⁻¹`, for the propagator `Ψ`
of the linearized equation along `x` (`TauCeti.dysonSeriesLeft_comp_const_add_of_periodic`).
This file proves the Conley–Zehnder index identity `CZ(H_a, x_a) = CZ(H, x)`
(`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_add_right`), whether or not `x` is
nondegenerate. The propagator of the rotated equation is the propagator `Ψ` started at the
time `a`, and the index of a path of linear symplectic maps with `Ψ(t + 1) = Ψ(t) Ψ(1)` does not
depend on the time origin
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_of_forall_apply_eq_apply_add`).

On a manifold, the corresponding statements on one-periodic orbits and their nondegeneracy are in
`TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit`, the invariance of the capped action in
`TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped`, and the invariance of the
action and the index of an orbit with a cap class in
`TauCeti.Geometry.Symplectic.Floer.Cap.Rotation.Orbit`.

## Main results

* `TauCeti.SymplecticForm.periodicOrbitsIn.rotate`: the bijection `x ↦ x(· + a)` from the
  one-periodic orbits of `H` in a set `K` to those of `H_a`.
* `TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_add_right`: the rotation identity
  `CZ(H_a, x_a) = CZ(H, x)`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index of a periodic orbit).
* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Section 2 (the homotopy and zero axioms).
-/

public section

noncomputable section

open Function
open scoped unitInterval NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {K : Set V} {x : ℝ → V}

/-- Moving the time origin by `a` turns the one-periodic orbits of `H` in `K` into those of
`t ↦ H (t + a)`. -/
theorem comp_add_right_mem_periodicOrbitsIn (hx : x ∈ ω.periodicOrbitsIn H K)
    (a : ℝ) : (fun t ↦ x (t + a)) ∈ ω.periodicOrbitsIn (fun t ↦ H (t + a)) K := by
  obtain ⟨hp, hd, hm⟩ := mem_periodicOrbitsIn.1 hx
  exact mem_periodicOrbitsIn.2 ⟨fun t ↦ by simp only [add_right_comm t 1 a, hp (t + a)],
    fun t ↦ (hd (t + a)).comp_add_const t a, fun t ↦ hm (t + a)⟩

/-- **The rotation of the one-periodic orbits**: the bijection `x ↦ x(· + a)` from the one-periodic
orbits of `H` in `K` to those of the Hamiltonian `t ↦ H (t + a)`. -/
def periodicOrbitsIn.rotate (a : ℝ) :
    ω.periodicOrbitsIn H K ≃ ω.periodicOrbitsIn (fun t ↦ H (t + a)) K where
  toFun x := ⟨fun t ↦ x.val (t + a), comp_add_right_mem_periodicOrbitsIn x.property a⟩
  invFun y := ⟨fun t ↦ y.val (t + -a), by
    simpa only [neg_add_cancel_right] using comp_add_right_mem_periodicOrbitsIn y.property (-a)⟩
  left_inv x := by simp
  right_inv y := by simp

/-- The rotated orbit is `t ↦ x (t + a)`. -/
@[simp]
theorem periodicOrbitsIn.coe_rotate (a : ℝ) (x : ω.periodicOrbitsIn H K) :
    (periodicOrbitsIn.rotate a x).val = fun t ↦ x.val (t + a) :=
  (rfl)

/-- The inverse of the rotation by `a` is the rotation by `-a`. -/
@[simp]
theorem periodicOrbitsIn.coe_rotate_symm (a : ℝ)
    (y : ω.periodicOrbitsIn (fun t ↦ H (t + a)) K) :
    ((periodicOrbitsIn.rotate a).symm y).val = fun t ↦ y.val (t + -a) :=
  (rfl)

variable (ω) in
/-- **The rotation identity for Hamiltonian orbits.** Let `H` be a jointly `C²` Hamiltonian of
period one in time on a finite-dimensional symplectic vector space and `x` a continuous path of
period one, for instance a one-periodic orbit of `H`. Moving the time origin by `a`, the
Hamiltonian `t ↦ H (t + a)` along the rotated path `t ↦ x (t + a)` has the same Conley–Zehnder
index: `CZ(H_a, x_a) = CZ(H, x)`. So the grading of a generator of the Floer complex does not
depend on where its asymptotic marker starts the orbit. -/
theorem orbitConleyZehnderIndex_comp_add_right (hH : ContDiff ℝ 2 (uncurry H))
    (hHp : Periodic H 1) (hx : Continuous x) (hxp : Periodic x 1) (a : ℝ) :
    ω.orbitConleyZehnderIndex (H := fun t ↦ H (t + a)) (hH.uncurry_comp_add_right a)
        (hx.comp (continuous_add_const a)) =
      ω.orbitConleyZehnderIndex hH hx := by
  set S : ℝ → V →L[ℝ] V := fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) with hS
  have hSc : Continuous S := ω.continuous_fderiv_hamiltonianVectorField_comp hH hx
  have hper : Periodic S 1 := fun t ↦ by simp only [hS, hHp t, hxp t]
  rw [orbitConleyZehnderIndex_def, orbitConleyZehnderIndex_def]
  -- The propagator `Ψ_a` of the rotated equation is `Ψ` started at the time `a`.
  refine ω.conleyZehnderIndex_eq_of_forall_apply_eq_apply_add (Ψ := dysonSeriesLeft S)
    (continuous_dysonSeriesLeft hSc)
    (fun t u v ↦ by
      simpa using ω.apply_dysonSeriesLeft_fderiv_hamiltonianVectorField hH hx 0 t u v)
    (fun v ↦ by simp)
    (fun t v ↦ by rw [dysonSeriesLeft_add_of_periodic hSc hper, mul_apply_eq_comp]) a
    (fun t v ↦ by rw [linearizedFlowPath_apply]) (fun t v ↦ ?_) _ _
  rw [linearizedFlowPath_apply, add_comm (t : ℝ), dysonSeriesLeft_add hSc, mul_apply_eq_comp]
  simp only [hS, add_comm a, comp_apply]

end TauCeti.SymplecticForm
