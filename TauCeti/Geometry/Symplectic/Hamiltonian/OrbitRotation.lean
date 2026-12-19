/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import Mathlib.Analysis.Calculus.Deriv.Shift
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

* **The suspension.** If the suspended vector field of `H` is `K`-Lipschitz, so is that of `H_a`
  (`TauCeti.SymplecticForm.lipschitzWith_timeDependentHamiltonianSuspension_comp_add_right`): it is
  the suspended field of `H` read after a translation of the time.
* **Nondegeneracy.** If `x(0)` is a nondegenerate fixed point of the time-one map of `H`, then
  `x(a)` is a nondegenerate fixed point of the time-one map of `H_a`
  (`TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_comp_add_right`).
  The two time-one maps differ, but their derivatives along the orbit are conjugate: the return
  map of the linearized equation along `x_a` is `Ψ(a) Ψ(1) Ψ(a)⁻¹`, for the propagator `Ψ` of the
  linearized equation along `x`, by periodicity.
* **The Conley–Zehnder index.** `CZ(H_a, x_a) = CZ(H, x)`
  (`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_add_right`), whether or not `x` is
  nondegenerate. The propagators `Ψ_{s a}` of the rotations by `s a`, `0 ≤ s ≤ 1`, form a square
  of linear symplectic maps from the identity, so the index of `Ψ_a` is that of `Ψ` plus the index
  of the path `s ↦ Ψ_{s a}(1)` of their return maps
  (`TauCeti.SymplecticForm.conleyZehnderIndex_eq_add_of_forall_eq_one`). These return maps are the
  conjugates `Ψ(s a) Ψ(1) Ψ(s a)⁻¹` of `Ψ(1)`, so the eigenvalue `1` keeps its multiplicity along
  that path (`Module.End.finrank_eigenspace_comp_comm`), and its index vanishes
  (`TauCeti.SymplecticForm.conleyZehnderIndex_eq_zero_of_finrank_eigenspace_eq`).

On a manifold, the corresponding statements on one-periodic orbits and their nondegeneracy are in
`TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit`, and the invariance of the capped action in
`TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped`.

## Main results

* `TauCeti.SymplecticForm.lipschitzWith_timeDependentHamiltonianSuspension_comp_add_right`: the
  rotated Hamiltonian has a Lipschitz suspension when `H` does.
* `TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_comp_add_right`:
  rotated nondegenerate orbits are nondegenerate.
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
  (ω : SymplecticForm V) {H : ℝ → V → ℝ} {x : ℝ → V}

/-- **The rotated Hamiltonian has a Lipschitz suspension.** If the suspended vector field of a
time-dependent Hamiltonian `H` is `K`-Lipschitz, so is that of the Hamiltonian `t ↦ H (t + a)`
whose time origin is moved by `a`: it is the suspended field of `H` after the translation
`(t, y) ↦ (t + a, y)`, an isometry. -/
theorem lipschitzWith_timeDependentHamiltonianSuspension_comp_add_right {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H)) (a : ℝ) :
    LipschitzWith K (ω.timeDependentHamiltonianSuspension fun t ↦ H (t + a)) := by
  refine LipschitzWith.of_dist_le_mul fun ⟨s, y⟩ ⟨t, z⟩ ↦ ?_
  have h := hX.dist_le_mul (s + a, y) (t + a, z)
  simp only [timeDependentHamiltonianSuspension_apply, Prod.dist_eq, dist_add_right] at h ⊢
  exact h

/-- **Rotated nondegenerate orbits are nondegenerate.** Let `x` be a one-periodic orbit of a
jointly `C²` Hamiltonian `H` of period one in time, whose suspended vector field is Lipschitz,
with `x(0)` a nondegenerate fixed point of the time-one map. Then for every `a`, the point `x(a)`
is a nondegenerate fixed point of the time-one map of the Hamiltonian `t ↦ H (t + a)`, for any
Lipschitz witness of its suspension (for instance
`TauCeti.SymplecticForm.lipschitzWith_timeDependentHamiltonianSuspension_comp_add_right`): the
rotated orbit `t ↦ x (t + a)` is nondegenerate. -/
theorem isNondegenerateFixedPt_timeDependentHamiltonianFlow_comp_add_right {K K' : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H)) {a : ℝ}
    (hX' : LipschitzWith K' (ω.timeDependentHamiltonianSuspension fun t ↦ H (t + a)))
    (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1) (hxp : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t ↦ H (t + a)) hX' 0 1) (x a) := by
  have hH' : ContDiff ℝ 2 (uncurry fun t ↦ H (t + a)) :=
    hH.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hy (t : ℝ) : HasDerivAt (fun t ↦ x (t + a))
      (ω.hamiltonianVectorField (H (t + a)) (x (t + a))) t := (hx (t + a)).comp_add_const t a
  set S : ℝ → V →L[ℝ] V := fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) with hS
  have hSc : Continuous S := ω.continuous_fderiv_hamiltonianVectorField_comp hH
    (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)
  have hper : Periodic S 1 := fun t ↦ by simp only [hS, hHp t, hxp t]
  have hd := ω.differentiable_timeDependentHamiltonianFlow hX' hH' 0 1 (x a)
  -- Along the rotated orbit the derivative of the time-one map is `Ψ(a) Ψ(1) Ψ(a)⁻¹`.
  have hfd := ω.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft hX' hH' hy 0 1
  simp only [zero_add, sub_zero] at hfd
  have hΨ : dysonSeriesLeft (fun r ↦ S (r + a)) 1 =
      dysonSeriesLeft S a * (dysonSeriesLeft S 1 * dysonSeries (-S) a) := by
    simp_rw [add_comm _ a]
    rw [dysonSeriesLeft_comp_const_add hSc, dysonSeriesLeft_add_of_periodic hSc hper, mul_assoc]
  refine isNondegenerateFixedPt_iff.2 ⟨?_, hd.mdifferentiableAt, fun v hv ↦ ?_⟩
  · -- The rotated orbit returns to `x(a)` at time one.
    have h := ω.eq_timeDependentHamiltonianFlow _ hX' hy 0 1
    simp only [zero_add] at h
    rw [IsFixedPt, ← h, add_comm, hxp a]
  · rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv, hfd] at hv
    -- Read in `V`, the vector `v` is fixed by `Ψ(a) Ψ(1) Ψ(a)⁻¹`.
    suffices h : ∀ w : V,
        (dysonSeriesLeft S a * (dysonSeriesLeft S 1 * dysonSeries (-S) a)) w = w → w = 0 from
      h v (hΨ ▸ hv)
    intro w hw
    -- So `Ψ(1)` fixes `Ψ(a)⁻¹ w`, which vanishes since `x` is nondegenerate.
    have hw' : dysonSeriesLeft S 1 (dysonSeries (-S) a w) = dysonSeries (-S) a w := by
      have h := congrArg (dysonSeries (-S) a : V →L[ℝ] V) hw
      rwa [← mul_apply_eq_comp, ← mul_assoc, dysonSeries_neg_mul_dysonSeriesLeft hSc, one_mul,
        mul_apply_eq_comp] at h
    have h0 := ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hX hH hx hnd hw'
    rw [← one_apply_eq_self (F := V →L[ℝ] V) w, ← dysonSeriesLeft_mul_dysonSeries_neg hSc a,
      mul_apply_eq_comp, h0, map_zero]

/-- **The rotation identity for Hamiltonian orbits.** Let `H` be a jointly `C²` Hamiltonian of
period one in time on a finite-dimensional symplectic vector space and `x` a continuous path of
period one, for instance a one-periodic orbit of `H`. Moving the time origin by `a`, the
Hamiltonian `t ↦ H (t + a)` along the rotated path `t ↦ x (t + a)` has the same Conley–Zehnder
index: `CZ(H_a, x_a) = CZ(H, x)`. So the grading of a generator of the Floer complex does not
depend on where its asymptotic marker starts the orbit. -/
theorem orbitConleyZehnderIndex_comp_add_right (hH : ContDiff ℝ 2 (uncurry H))
    (hHp : Periodic H 1) (hx : Continuous x) (hxp : Periodic x 1) (a : ℝ) :
    ω.orbitConleyZehnderIndex (H := fun t ↦ H (t + a))
        (hH.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))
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
      (hH.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))
      (hx.comp (continuous_add_const a)) t :=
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
      (dysonSeriesLeft_comp_const_add hSc _ 1).trans
        (by rw [dysonSeriesLeft_add_of_periodic hSc hper, mul_assoc])
    rw [hs, ContinuousLinearMap.toLinearMap_mul, Module.End.mul_eq_comp,
      ← Module.End.finrank_eigenspace_comp_comm _ _ isUnit_one, ← Module.End.mul_eq_comp,
      ← ContinuousLinearMap.toLinearMap_mul, mul_assoc, dysonSeries_neg_mul_dysonSeriesLeft hSc,
      mul_one]
  have key := ω.conleyZehnderIndex_eq_add_of_forall_eq_one (ω.linearizedFlowPath hH hx)
    (ω.linearizedFlowPath (H := fun t ↦ H (t + a))
      (hH.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))
      (hx.comp (continuous_add_const a))) β F hF h₀ h₁ (fun _ ↦ rfl)
    fun s ↦ dysonSeriesLeft_zero _
  refine (ω.orbitConleyZehnderIndex_def _ _).trans ?_
  rw [orbitConleyZehnderIndex_def]
  exact key.trans (by rw [hβ, add_zero])

end TauCeti.SymplecticForm
