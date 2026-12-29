/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Geometry.Symplectic.ConleyZehnder.Homotopy
import TauCeti.LinearAlgebra.Eigenspace.Comp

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
nondegenerate. The propagators `Ψ_{s a}` of the rotations by `s a`, `0 ≤ s ≤ 1`, form a square
of linear symplectic maps from the identity, so the index of `Ψ_a` is that of `Ψ` plus the index
of the path `s ↦ Ψ_{s a}(1)` of their return maps
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_add_of_forall_eq_one`). These return maps are the
conjugates `Ψ(s a) Ψ(1) Ψ(s a)⁻¹` of `Ψ(1)`, so the eigenvalue `1` keeps its multiplicity along
that path (`Module.End.finrank_eigenspace_comp_comp_of_comp_eq_id`), and its index vanishes
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq`).

On a manifold, the corresponding statements on one-periodic orbits and their nondegeneracy are in
`TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit`, and the invariance of the capped action in
`TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped`.

## Main results

* `TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_add_right`: the rotation identity
  `CZ(H_a, x_a) = CZ(H, x)`.
* `TauCeti.SymplecticForm.periodicOrbitsIn.rotate`: the bijection `x ↦ x_a` from the one-periodic
  orbits of `H` with values in a set to those of `H_a`.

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
  (ω : SymplecticForm V) {H : ℝ → V → ℝ} {x : ℝ → V}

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
  -- The square of the propagators `F (s, t) = Ψ_{s a}(t)` of the rotations by `s a`.
  have hFc : Continuous fun p : I × I ↦ dysonSeriesLeft (fun r ↦ S ((p.1 : ℝ) * a + r)) p.2 :=
    (continuous_parametric_dysonSeriesLeft (p := fun c r ↦ S (c + r))
      (hSc.comp continuous_add)).comp
      (by fun_prop : Continuous fun p : I × I ↦ ((p.1 : ℝ) * a, (p.2 : ℝ)))
  let F : C(I × I, V →L[ℝ] V) := ⟨_, hFc⟩
  have hF (p : I × I) (u v : V) : ω (F p u) (F p v) = ω u v :=
    ω.apply_dysonSeriesLeft_fderiv_hamiltonianVectorField hH hx _ _ u v
  have h₀ (t : I) : F (0, t) = ω.linearizedFlowPath hH hx t := by
    simp [F, hS]
  have h₁ (t : I) : F (1, t) = ω.linearizedFlowPath (H := fun t ↦ H (t + a))
      (hH.uncurry_comp_add_right a) (hx.comp (continuous_add_const a)) t :=
    (by simp [F, hS, add_comm a] : F (1, t) = dysonSeriesLeft
      (fun r ↦ fderiv ℝ (ω.hamiltonianVectorField (H (r + a))) (x (r + a))) t).trans
      (ω.linearizedFlowPath_apply _ _ t).symm
  -- The path `s ↦ Ψ_{s a}(1)` of the return maps of the rotations.
  let β : Path (dysonSeriesLeft S 1) (dysonSeriesLeft (fun r ↦ S (r + a)) 1) :=
    { toFun := fun s ↦ F (s, 1)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by simpa using h₀ 1
      target' := by simpa [hS] using h₁ 1 }
  -- Each return map `Ψ_c(1) = Ψ(c) Ψ(1) Ψ(c)⁻¹` is conjugate to `Ψ(1)`, so the eigenvalue `1`
  -- keeps its multiplicity along `β`, and `β` has index zero.
  have hβ : ω.conleyZehnderIndex β (fun s ↦ hF (s, 1)) = 0 := by
    refine ω.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq β _
      (k := Module.finrank ℝ
        (Module.End.eigenspace ((dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) 1))
      fun s ↦ ?_
    have hs : β s = dysonSeriesLeft S (s * a) * (dysonSeriesLeft S 1 * dysonSeries (-S) (s * a)) :=
      dysonSeriesLeft_comp_const_add_of_periodic hSc hper _
    rw [hs]
    exact Module.End.finrank_eigenspace_comp_comp_of_comp_eq_id _
      (LinearMap.ext <| dysonSeries_neg_apply_dysonSeriesLeft_apply hSc _) isUnit_one
  have key := ω.conleyZehnderIndex_eq_add_of_forall_eq_one (ω.linearizedFlowPath hH hx)
    (ω.linearizedFlowPath (H := fun t ↦ H (t + a)) (hH.uncurry_comp_add_right a)
      (hx.comp (continuous_add_const a))) β F hF h₀ h₁ (fun _ ↦ rfl)
    fun s ↦ dysonSeriesLeft_zero _
  refine (ω.orbitConleyZehnderIndex_def _ _).trans ?_
  rw [orbitConleyZehnderIndex_def]
  exact key.trans (by rw [hβ, add_zero])

/-! ### The rotation as a bijection on orbits -/

variable {ω} {C : Set V}

/-- **The rotation of an orbit.** If `x` is a one-periodic orbit of `H` with values in `C`, then
`t ↦ x (t + a)` is a one-periodic orbit of `t ↦ H (t + a)` with values in `C`. -/
theorem comp_add_right_mem_periodicOrbitsIn {x : ℝ → V} (hx : x ∈ ω.periodicOrbitsIn H C)
    (a : ℝ) : (fun t ↦ x (t + a)) ∈ ω.periodicOrbitsIn (fun t ↦ H (t + a)) C := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_periodicOrbitsIn.1 hx
  exact mem_periodicOrbitsIn.2
    ⟨h₁.add_const a, fun t ↦ (h₂ (t + a)).comp_add_const t a, fun t ↦ h₃ (t + a)⟩

namespace periodicOrbitsIn

/-- **Rotating the one-periodic orbits.** Moving the time origin by `a` is a bijection
`x ↦ x (· + a)` from the one-periodic orbits of `H` with values in `C` to those of `t ↦ H (t + a)`.
The Hamiltonian need not be periodic in time. -/
def rotate (a : ℝ) :
    ω.periodicOrbitsIn H C ≃ ω.periodicOrbitsIn (fun t ↦ H (t + a)) C where
  toFun x := ⟨fun t ↦ x.val (t + a), comp_add_right_mem_periodicOrbitsIn x.property a⟩
  invFun y := ⟨fun t ↦ y.val (t - a), by
    simpa only [← sub_eq_add_neg, sub_add_cancel] using
      comp_add_right_mem_periodicOrbitsIn y.property (-a)⟩
  left_inv x := Subtype.ext <| funext fun t ↦ congrArg x.val (sub_add_cancel t a)
  right_inv y := Subtype.ext <| funext fun t ↦ congrArg y.val (add_sub_cancel_right t a)

/-- The rotated orbit is `t ↦ x (t + a)`. -/
@[simp]
theorem coe_rotate (a : ℝ) (x : ω.periodicOrbitsIn H C) :
    (rotate a x).val = fun t ↦ x.val (t + a) :=
  (rfl)

/-- The inverse rotation is `y ↦ y (· - a)`. -/
@[simp]
theorem coe_rotate_symm (a : ℝ) (y : ω.periodicOrbitsIn (fun t ↦ H (t + a)) C) :
    ((rotate a).symm y).val = fun t ↦ y.val (t - a) :=
  (rfl)

end periodicOrbitsIn

end TauCeti.SymplecticForm
