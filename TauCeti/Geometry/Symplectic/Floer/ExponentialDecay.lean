/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Periodic
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic
public import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecificLimits.DiscreteGronwall
import TauCeti.Analysis.SpecificLimits.ShiftDoubling
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Exponential decay and exponential convergence at a nondegenerate end

Let `(V, ω)` be a symplectic vector space and `H : ℝ → V → ℝ` a `C²` Hamiltonian, and let `x` be a
`1`-periodic orbit of its Hamiltonian vector field `X_{H_t}` which is *nondegenerate*: the
linearized return map `Ψ(1)`, where `Ψ = TauCeti.dysonSeriesLeft S` is the propagator of
`ζ' = S_t ζ` for `S_t = dX_{H_t}(x(t))`, has no nonzero fixed vector. Equivalently, `x(0)` is a
nondegenerate fixed point of the time-one map
(`TauCeti.SymplecticForm.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft`), and the
asymptotic operator of `x` has no nonzero one-periodic kernel element
(`TauCeti.SymplecticForm.isNondegenerateFixedPt_iff_forall_eq_zero_of_asymptoticOperator_eq_zero`).

**The action near a nondegenerate orbit.** A nondegenerate orbit is a critical point of the action
functional `A_H` at which the gradient `γ ↦ γ' - X_{H_t}(γ)` is nondegenerate. Accordingly, there
are `δ > 0` and `C ≥ 0` such that every `C¹` loop `γ` which is `δ`-close to `x` satisfies

`|A_H(γ) - A_H(x)| ≤ C ∫₀¹ ‖γ' - X_{H_t}(γ)‖² dt`

(`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_nondegenerate`). Write
`γ = x + ξ`. Since `x` is a critical point, the action difference is `½ ∫₀¹ ω(ξ, ξ') + ∫₀¹ R`,
with `R` the second-order Taylor remainder of `H_t` at `x(t)`
(`TauCeti.SymplecticForm.hamiltonianAction_sub_hamiltonianAction_eq_integral`), so it is quadratic
in `ξ` and the defect `η = γ' - X_{H_t}(γ)`. The loop `ξ` solves `ξ' = S_t ξ + η + r` with `r` of
size `o(‖ξ‖)`, and by nondegeneracy the a priori estimate for periodic solutions
(`TauCeti.exists_forall_norm_le_mul_integral_norm`) bounds `sup ‖ξ‖` by `∫₀¹ ‖η‖`
(`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_nondegenerate`).

**Exponential decay.** Let `u` be a finite-energy solution of the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the half-cylinder `s > a`, for uniformly tame almost complex
structures, whose loops `u(s, ·)` converge uniformly to the nondegenerate orbit `x` as `s → ∞`.
Then the energy of `u` over `[s, ∞) × [0, 1]` decays exponentially in `s`
(`TauCeti.SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp`). This
energy is `E(s) = A_H(x) - A_H(u(s, ·))`. By the estimate above and the coercivity of the energy
density, `E(s)` is at most a constant `K` times the energy `∫₀¹ e(s, t) dt` of the slice at `s`
(`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity`),
which is `-E'(s)`. Integrating over steps of length `K` halves `E`, and
`TauCeti.le_div_mul_exp_of_antitoneOn` turns this into exponential decay at the rate `log 2 / K`.
The limit of the actions need not be identified in advance: an excess `A_H(u(s, ·)) - A_H(x) > 0`
would double over every step (`TauCeti.le_of_forall_two_mul_sub_le_sub`), against the bound on the
actions given by the finite energy.

**Exponential convergence.** If moreover `∂_s u` is bounded on the half-cylinder, the loops
converge to `x` exponentially fast: eventually `‖u(s, t) - x(t)‖ ≤ C exp (-κ s)` for all `t`
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_le_exp`). A loop `u(σ, ·)` near `x` is
uniformly within a constant times the square root of the energy of its slice
(`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity`), by
the estimate for loops near a nondegenerate orbit and the Cauchy–Schwarz inequality. Over
`[s, s + h] × [0, 1]` the energy `W` is at most `C exp (-κ s)`, so some slice `σ ∈ [s, s + h]` has
energy at most `W / h`
(`TauCeti.SymplecticForm.exists_mem_Icc_mul_setIntegral_floerEnergyDensity_le`), and the bound on
`∂_s u` moves the estimate from `σ` back to `s` at a cost of `L h`
(`SymplecticForm.exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity`).
The step `h = exp (-κ s / 3)` balances the two terms and gives the rate `κ / 3`.

The constants in these slice estimates depend only on `ω`, `H`, `x` and the tameness constants, not
on the solution, and the estimates hold for solutions on any open set containing the relevant
lines, so they also apply on finite necks
(`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck`).

**Exponential decay of the derivatives.** For a `C³` Hamiltonian and a `C²` family `J_t(x)` tamed
on a compact set containing the image of `u`, `∂ₛu` decays exponentially too: eventually
`‖∂ₛu(s, t)‖ ≤ C exp (-κ s)` for every `t`
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_fderiv_apply_one_zero_le_exp`). On a
cylindrical end, `‖∂ₛu(s, t)‖²` is at most a constant times the energy of `u` over
`(s - 1, ∞) × [0, 1]`
(`SymplecticForm.exists_forall_ofReal_norm_fderiv_sq_le_mul_setLIntegral_floerEnergyDensity`),
so this follows from the exponential decay of the energy. With the equation
`∂ₜu - X_{H_t}(u) = J_t(u) ∂ₛu`, the Lipschitz bound of `X_{H_t}` near the orbit and the
exponential convergence of the loops, the full derivative of `u` then converges exponentially to
the derivative `(σ, τ) ↦ τ X_{H_t}(x(t))` of the stationary cylinder over `x`
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_fderiv_sub_smulRight_le_exp`): at each point the
equation bounds the distance between the two derivatives by `‖∂ₛu‖` and `‖u - x‖`
(`TauCeti.SymplecticForm.norm_fderiv_sub_smulRight_le_of_isComplexLinearMap`).

**Convergence at isolated nondegenerate orbits.** Each of these results assumes that the loops
converge. The assumption can be dropped: if the derivative of `u` is bounded and the `1`-periodic
orbits in a compact set containing the image of `u` are isolated, the loops converge to a single
orbit
(`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_atTop`), and on a cylindrical end the
derivative is bounded (`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_floer`). So a
finite-energy cylindrical end all of whose orbits in that compact set are isolated and nondegenerate
converges exponentially in `C¹` to the stationary cylinder over one of them
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`).
Isolation is stated separately so that the result applies to a Hamiltonian, such as the time
reversal of another one, whose evolution is not given as a flow.

Exponential convergence of a Floer solution to its asymptotic orbit, in `C¹`, is what places the
moduli spaces of Floer cylinders and pairs of pants in weighted Sobolev spaces. The optimal rate
given by the spectral gap of the asymptotic operator, and the decay of higher derivatives, are
not treated here.

Both estimates near an orbit hold for any linear boundary condition on paths for which the
linearized equation has an a priori estimate, and under which the endpoint terms of the action
expansion cancel (`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_forall_norm_le`,
`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_forall_norm_le`). Periodicity is one
such condition; boundary values in two isotropic subspaces, for strips, is another
(`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Strip`). So are the slice estimates, stated
with the suffix `_of_forall_norm_le` and specialized to loops here, the exponential decay of the
action and of the energy for solutions whose horizontal sides contribute equally to the area
(`SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le`), and the
passage from exponential decay of the energy to exponential convergence
(`TauCeti.SymplecticForm.exists_eventually_norm_sub_le_exp_of_forall_norm_le`).

## Main results

* `TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_forall_norm_le` and
  `TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_forall_norm_le`: the two estimates
  below, for a boundary condition with an a priori estimate for the linearized equation.
* `exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_forall_norm_le`,
  `exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le` and
  `exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le`:
  the slice estimates below, for such a boundary condition.
* `exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le` and
  `exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_forall_norm_le`: the actions
  of a finite-energy Floer solution converge exponentially and its energy decays exponentially, for
  such a boundary condition and horizontal sides contributing equally to the area.
* `TauCeti.SymplecticForm.exists_eventually_norm_sub_le_exp_of_forall_norm_le`: exponential decay
  of the energy gives exponential convergence of the paths, for such a boundary condition.
* `TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_nondegenerate`: a loop near a
  nondegenerate orbit is uniformly within a constant times the `L¹` norm of its defect.
* `TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_nondegenerate`: the action
  difference near a nondegenerate orbit is bounded by the squared `L²` norm of the defect.
* `TauCeti.SymplecticForm.integral_norm_sq_sub_le_mul_setIntegral_floerEnergyDensity`: the squared
  `L²` norm of the defect of a slice of a Floer solution is bounded by the energy of the slice.
* `TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity`:
  the action defect of a loop of a Floer solution near a nondegenerate orbit is bounded by the
  energy of its slice, with constants independent of the solution.
* `SymplecticForm.exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity`: a
  loop of a Floer solution near a nondegenerate orbit is close to it in terms of the energy of a
  window `[s, s + h]` and a bound on `∂_s u`.
* `TauCeti.SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp`: the
  energy of a finite-energy Floer half-cylinder asymptotic to a nondegenerate orbit decays
  exponentially.
* `TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity`: a
  loop of a Floer solution near a nondegenerate orbit is uniformly within a constant times the
  square root of the energy of its slice.
* `TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_le_exp`: a finite-energy Floer
  half-cylinder with bounded `∂_s u` converges exponentially to its nondegenerate asymptotic orbit.
* `TauCeti.SymplecticForm.exists_pos_eventually_norm_fderiv_apply_one_zero_le_exp`: `∂_s u`
  decays exponentially at a nondegenerate end.
* `TauCeti.SymplecticForm.exists_pos_eventually_norm_fderiv_sub_smulRight_le_exp`: the derivative
  of `u` converges exponentially to the derivative of the stationary cylinder.
* `TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`: a
  finite-energy cylindrical end whose orbits are isolated and nondegenerate converges
  exponentially in `C¹` to the stationary cylinder over one of them.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the exponential decay of finite-energy Floer trajectories
  at nondegenerate orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.3,
  on the mean-value inequality behind the pointwise derivative bounds.
* J. Robbin and D. Salamon, *Asymptotic behaviour of holomorphic strips*, Ann. Inst. H. Poincaré
  Anal. Non Linéaire 18 (2001), 573–612.
-/

public section

open Set Filter Topology MeasureTheory Function intervalIntegral Metric
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {x : ℝ → V}

/-- **Paths near an orbit, from a linear estimate.** Let `H` be a `C²` Hamiltonian, let `x` be an
orbit of its Hamiltonian vector field, and let `P` be a boundary condition on paths, such as
periodicity or boundary values in two subspaces, for which the linearized equation
`ξ' = S_t ξ + f`, `S_t = dX_{H_t}(x(t))`, satisfies the estimate `‖ξ t‖ ≤ C₀ ∫₀¹ ‖f‖` on
`[0, 1]`. Then there are `δ > 0` and `C ≥ 0` such that every path `γ` with continuous derivative
`γ'`, with `γ - x` satisfying `P` and `‖γ t - x t‖ ≤ δ` on `[0, 1]`, satisfies
`‖γ t - x t‖ ≤ C ∫₀¹ ‖γ' - X_{H_s}(γ)‖ ds` on `[0, 1]`. -/
theorem exists_forall_norm_sub_le_mul_integral_of_forall_norm_le {P : (ℝ → V) → Prop} {C₀ : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hC₀ : 0 ≤ C₀)
    (hA : ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      P w → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖) :
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ {γ γ' : ℝ → V}, Continuous γ' → (∀ t, HasDerivAt γ (γ' t) t) →
      P (fun t ↦ γ t - x t) → (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x t‖ ≤ δ) → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖γ t - x t‖ ≤ C * ∫ s in (0 : ℝ)..1, ‖γ' s - ω.hamiltonianVectorField (H s) (γ s)‖ := by
  set X : ℝ → V → V := fun t ↦ ω.hamiltonianVectorField (H t)
  set S : ℝ → V →L[ℝ] V := fun t ↦ fderiv ℝ (X t) (x t)
  have hXc : ContDiff ℝ 1 (uncurry X) := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hS : Continuous S := ω.continuous_fderiv_hamiltonianVectorField_comp hH hxc
  -- The linearization error `r` is at most `ε₁ ‖ξ‖`, small enough to be absorbed.
  set ε₁ : ℝ := 1 / (2 * (C₀ + 1))
  have hC₀ε₁ : C₀ * ε₁ ≤ 1 / 2 := by
    have hε₁ : C₀ * ε₁ = C₀ / (2 * (C₀ + 1)) := by ring
    rw [hε₁, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨δ, hδ, hlin⟩ := IsCompact.exists_pos_forall_norm_sub_sub_fderiv_le
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (fun _ _ ↦ hXc.contDiffAt) hxc.continuousOn (ε := ε₁)
    (by positivity)
  refine ⟨δ, hδ, 2 * C₀, by positivity, fun {γ γ'} hγ' hγ hγP hγx ↦ ?_⟩
  set ξ : ℝ → V := fun t ↦ γ t - x t with hξdef
  set η : ℝ → V := fun t ↦ γ' t - X t (γ t) with hηdef
  set r : ℝ → V := fun t ↦ X t (γ t) - X t (x t) - S t (ξ t) with hrdef
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  have hXcomp {p : ℝ → V} (hp : Continuous p) : Continuous fun t ↦ X t (p t) :=
    hXc.continuous.comp (continuous_id.prodMk hp)
  have hξc : Continuous ξ := hγc.sub hxc
  have hηc : Continuous η := hγ'.sub (hXcomp hγc)
  have hrc : Continuous r := ((hXcomp hγc).sub (hXcomp hxc)).sub (hS.clm_apply hξc)
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖r t‖ ≤ ε₁ * ‖ξ t‖ := by
    simpa [hrdef, hξdef, add_sub_cancel] using hlin t ht (ξ t) (hγx t ht)
  -- `ξ` solves `ξ' = S ξ + (η + r)` under the condition `P`; bound it where it is maximal.
  have hξd (t : ℝ) : HasDerivAt ξ (S t (ξ t) + (η t + r t)) t :=
    ((hγ t).sub (hx t)).congr_deriv (by simp only [hηdef, hrdef]; abel)
  have hbound := hA (hηc.add hrc) hξd hγP
  obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) hξc.norm.continuousOn
  set m := ‖ξ t₀‖
  set N := ∫ t in (0 : ℝ)..1, ‖η t‖
  have hfm : ∫ t in (0 : ℝ)..1, ‖η t + r t‖ ≤ N + ε₁ * m := by
    calc _ ≤ ∫ t in (0 : ℝ)..1, (‖η t‖ + ε₁ * m) :=
          integral_mono_on zero_le_one ((hηc.add hrc).norm.intervalIntegrable _ _)
            ((hηc.norm.add continuous_const).intervalIntegrable _ _) fun t ht ↦
            (norm_add_le _ _).trans (add_le_add le_rfl
              ((hr t ht).trans (mul_le_mul_of_nonneg_left (hmax ht) (by positivity))))
      _ = N + ε₁ * m := by
          rw [integral_add (hηc.norm.intervalIntegrable _ _) intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, one_smul]
  have hm : m ≤ 2 * C₀ * N := by
    have h := (hbound t₀ ht₀).trans (mul_le_mul_of_nonneg_left hfm hC₀)
    have h' := mul_le_mul_of_nonneg_right hC₀ε₁ (norm_nonneg (ξ t₀))
    nlinarith
  exact fun t ht ↦ (hmax ht).trans hm

/-- At an orbit `x` of `X_{H_t}` which is nondegenerate as a `1`-periodic orbit, the linearized
equation `ξ' = S_t ξ + f`, `S_t = dX_{H_t}(x(t))`, satisfies `‖ξ t‖ ≤ C₀ ∫₀¹ ‖f‖` on `[0, 1]` for
its solutions with `ξ 1 = ξ 0`. -/
private theorem exists_forall_norm_le_mul_integral_norm_of_nondegenerate
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      w 1 = w 0 → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖ := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hunit : IsUnit ((1 : ℝ) • (1 : V →L[ℝ] V) -
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) :=
    ContinuousLinearMap.isUnit_smul_one_sub fun v hv ↦ hnd v (by simpa using hv)
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm
    (ω.continuous_fderiv_hamiltonianVectorField_comp hH hxc) zero_le_one hunit
  exact ⟨C₀, hC₀, fun w f hf hw hw1 ↦ hA hf hw (by rw [one_smul, hw1])⟩

/-- **Loops near a nondegenerate orbit.** Let `H` be a `C²` Hamiltonian and let `x` be an orbit of
its Hamiltonian vector field with `x 1 = x 0`, nondegenerate in the sense that the propagator `Ψ`
of the linearized equation `ζ' = dX_{H_t}(x(t)) ζ` has no nonzero fixed vector at time `1`. Then
there are `δ > 0` and `C ≥ 0` such that every loop `γ` with continuous derivative `γ'`,
`γ 1 = γ 0` and `‖γ t - x t‖ ≤ δ` on `[0, 1]` satisfies
`‖γ t - x t‖ ≤ C ∫₀¹ ‖γ' - X_{H_s}(γ)‖ ds` on `[0, 1]`. In particular `x` is the only orbit in this
neighbourhood. -/
theorem exists_forall_norm_sub_le_mul_integral_of_nondegenerate (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) :
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ {γ γ' : ℝ → V}, Continuous γ' → (∀ t, HasDerivAt γ (γ' t) t) →
      γ 1 = γ 0 → (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x t‖ ≤ δ) → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖γ t - x t‖ ≤ C * ∫ s in (0 : ℝ)..1, ‖γ' s - ω.hamiltonianVectorField (H s) (γ s)‖ := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_nondegenerate hH hx hnd
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_forall_norm_sub_le_mul_integral_of_forall_norm_le hH hx hC₀ hA
  exact ⟨δ, hδ, C, hC, fun hγ' hγ hγ1 ↦ h hγ' hγ (by simp only [hγ1, hx1])⟩

/-- Near an orbit `x` of `X_{H_t}`, the integrand of the action expansion
`TauCeti.SymplecticForm.hamiltonianAction_sub_hamiltonianAction_eq_integral_of_apply_eq`, at a
point `y` within `m` of `x t` and a velocity `v`, is at most `D (m ‖v - X_{H_t}(y)‖ + m²)`. -/
private theorem exists_abs_half_mul_apply_add_sub_sub_fderiv_le (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) :
    ∃ δ > 0, ∃ D, 0 ≤ D ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (y v : V) (m : ℝ), ‖y - x t‖ ≤ m → m ≤ δ →
      |(1 / 2 : ℝ) * ω (y - x t) (v - ω.hamiltonianVectorField (H t) (x t)) +
        (H t y - H t (x t) - fderiv ℝ (H t) (x t) (y - x t))| ≤
        D * (m * ‖v - ω.hamiltonianVectorField (H t) y‖ + m ^ 2) := by
  set X : ℝ → V → V := fun t ↦ ω.hamiltonianVectorField (H t)
  have hXc : ContDiff ℝ 1 (uncurry X) := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- Near `x`, the vector field is Lipschitz at `x t` with constant `|L|`.
  obtain ⟨δ, hδ, L, hlip⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_pos_forall_norm_sub_le_mul
      (fun _ _ ↦ hXc.contDiffAt) hxc.continuousOn
  have hXlip (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : V) (hy : ‖y - x t‖ ≤ δ) :
      ‖X t y - X t (x t)‖ ≤ |L| * ‖y - x t‖ :=
    (hlip t ht y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  set B := ‖ω.toBilinForm.toContinuousBilinearMap‖
  refine ⟨δ, hδ, B / 2 + 3 / 2 * B * |L|, by positivity, fun t ht y v m hym hmδ ↦ ?_⟩
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hym
  -- Both terms are quadratic in `y - x t` and the defect `v - X_t(y)`.
  have hv : ‖v - X t (x t)‖ ≤ ‖v - X t y‖ + |L| * m := by
    rw [show v - X t (x t) = (v - X t y) + (X t y - X t (x t)) by abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((hXlip t ht y (hym.trans hmδ)).trans
      (mul_le_mul_of_nonneg_left hym (abs_nonneg _))))
  have hR : |H t y - H t (x t) - fderiv ℝ (H t) (x t) (y - x t)| ≤ B * |L| * m ^ 2 :=
    (ω.abs_sub_sub_fderiv_le_of_norm_hamiltonianVectorField_sub_le
      (fun y ↦ (hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) y)
      (by positivity) (fun z hz ↦ hXlip t ht z (by simpa [dist_eq_norm] using hz))
      (hym.trans hmδ)).trans (by gcongr)
  have h1 : |ω (y - x t) (v - X t (x t))| ≤ B * m * (‖v - X t y‖ + |L| * m) :=
    (ω.abs_apply_le_opNorm_mul_norm_mul_norm _ _).trans (by gcongr)
  have h2 : 0 ≤ B * |L| * (m * ‖v - X t y‖) := by positivity
  have h3 : 0 ≤ B * m ^ 2 := by positivity
  calc _ ≤ |(1 / 2 : ℝ) * ω (y - x t) (v - X t (x t))| +
        |H t y - H t (x t) - fderiv ℝ (H t) (x t) (y - x t)| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * |ω (y - x t) (v - X t (x t))| +
        |H t y - H t (x t) - fderiv ℝ (H t) (x t) (y - x t)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * (B * m * (‖v - X t y‖ + |L| * m)) + B * |L| * m ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) hR
    _ ≤ _ := by nlinarith

/-- **The action near an orbit, from a linear estimate.** Let `H` be a `C²` Hamiltonian, let `x` be
an orbit of its Hamiltonian vector field, and let `P` be a boundary condition on paths for which the
linearized equation `ξ' = S_t ξ + f`, `S_t = dX_{H_t}(x(t))`, satisfies the estimate
`‖ξ t‖ ≤ C₀ ∫₀¹ ‖f‖` on `[0, 1]`, and under which the endpoint terms `ω(x, ξ)` at `t = 0` and
`t = 1` agree. Then there are `δ > 0` and `C ≥ 0` such that every path `γ` with continuous
derivative `γ'`, with `γ - x` satisfying `P` and `‖γ t - x t‖ ≤ δ` on `[0, 1]`, satisfies
`|A_H(γ) - A_H(x)| ≤ C ∫₀¹ ‖γ' - X_{H_t}(γ)‖² dt`. -/
theorem exists_abs_hamiltonianAction_sub_le_of_forall_norm_le {P : (ℝ → V) → Prop} {C₀ : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hC₀ : 0 ≤ C₀)
    (hA : ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      P w → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖)
    (hP : ∀ ⦃w : ℝ → V⦄, P w → ω (x 1) (w 1) = ω (x 0) (w 0)) :
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ {γ γ' : ℝ → V}, Continuous γ' → (∀ t, HasDerivAt γ (γ' t) t) →
      P (fun t ↦ γ t - x t) → (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x t‖ ≤ δ) →
      |ω.hamiltonianAction H γ - ω.hamiltonianAction H x| ≤
        C * ∫ t in (0 : ℝ)..1, ‖γ' t - ω.hamiltonianVectorField (H t) (γ t)‖ ^ 2 := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hiso⟩ :=
    exists_forall_norm_sub_le_mul_integral_of_forall_norm_le hH hx hC₀ hA
  obtain ⟨δ₂, hδ₂, D, hD, hpt⟩ := exists_abs_half_mul_apply_add_sub_sub_fderiv_le hH hx
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, D * C₁ + D * C₁ ^ 2, by positivity,
    fun {γ γ'} hγ' hγ hγP hγx ↦ ?_⟩
  set X : ℝ → V → V := fun t ↦ ω.hamiltonianVectorField (H t)
  have hXc : Continuous (uncurry X) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  have hXcomp {p : ℝ → V} (hp : Continuous p) : Continuous fun t ↦ X t (p t) :=
    hXc.comp (continuous_id.prodMk hp)
  set η : ℝ → V := fun t ↦ γ' t - X t (γ t)
  have hηc : Continuous η := hγ'.sub (hXcomp hγc)
  -- `sup ‖γ - x‖ ≤ C₁ N` with `N = ∫ ‖η‖`, by the linear estimate.
  set N := ∫ t in (0 : ℝ)..1, ‖η t‖
  obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) (hγc.sub hxc).norm.continuousOn
  set m := ‖γ t₀ - x t₀‖
  have hm : m ≤ C₁ * N :=
    hiso hγ' hγ hγP (fun t ht ↦ (hγx t ht).trans (min_le_left _ _)) t₀ ht₀
  have hmδ : m ≤ δ₂ := (hγx t₀ ht₀).trans (min_le_right _ _)
  have hN0 : 0 ≤ N := integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  -- Integrate the pointwise bound on the integrand of the action expansion.
  have hint : |∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * ω (γ t - x t) (γ' t - X t (x t)) +
      (H t (γ t) - H t (x t) - fderiv ℝ (H t) (x t) (γ t - x t)))| ≤ D * (m * N + m ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (g := fun t ↦ D * (m * ‖η t‖ + m ^ 2)) (Eventually.of_forall fun t ht ↦ ?_)
      ((continuous_const.mul ((continuous_const.mul hηc.norm).add
        continuous_const)).intervalIntegrable _ _)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact hpt t (Ioc_subset_Icc_self ht) (γ t) (γ' t) m (hmax (Ioc_subset_Icc_self ht)) hmδ
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hηc.norm.intervalIntegrable 0 1).const_mul m) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
  -- The `L¹` norm of the defect is at most its `L²` norm.
  have hN2 : N ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖η t‖ ^ 2 := by
    have h := integral_le_sqrt_mul_sqrt_integral_sq zero_le_one
      ((hηc.norm.pow 2).intervalIntegrable _ _)
    rw [sub_zero, Real.sqrt_one, one_mul] at h
    exact (pow_le_pow_left₀ hN0 h 2).trans_eq
      (Real.sq_sqrt (integral_nonneg zero_le_one fun _ _ ↦ by positivity))
  rw [ω.hamiltonianAction_sub_hamiltonianAction_eq_integral_of_apply_eq (hH.of_le (by norm_num)) hx
    hγ' hγ (hP hγP)]
  calc _ ≤ D * (m * N + m ^ 2) := hint
    _ ≤ D * (C₁ * N * N + (C₁ * N) ^ 2) := by gcongr
    _ = (D * C₁ + D * C₁ ^ 2) * N ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN2 (by positivity)

/-- **The action near a nondegenerate orbit.** Let `H` be a `C²` Hamiltonian and let `x` be an
orbit of its Hamiltonian vector field with `x 1 = x 0`, nondegenerate in the sense that the
propagator `Ψ` of the linearized equation `ζ' = dX_{H_t}(x(t)) ζ` has no nonzero fixed vector at
time `1`. Then there are `δ > 0` and `C ≥ 0` such that every loop `γ` with continuous derivative
`γ'`, `γ 1 = γ 0` and `‖γ t - x t‖ ≤ δ` on `[0, 1]` satisfies
`|A_H(γ) - A_H(x)| ≤ C ∫₀¹ ‖γ' - X_{H_t}(γ)‖² dt`. -/
theorem exists_abs_hamiltonianAction_sub_le_of_nondegenerate (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) :
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ {γ γ' : ℝ → V}, Continuous γ' → (∀ t, HasDerivAt γ (γ' t) t) →
      γ 1 = γ 0 → (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x t‖ ≤ δ) →
      |ω.hamiltonianAction H γ - ω.hamiltonianAction H x| ≤
        C * ∫ t in (0 : ℝ)..1, ‖γ' t - ω.hamiltonianVectorField (H t) (γ t)‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_nondegenerate hH hx hnd
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_abs_hamiltonianAction_sub_le_of_forall_norm_le hH hx hC₀ hA
    fun w (hw : w 1 = w 0) ↦ by rw [hw, hx1]
  exact ⟨δ, hδ, C, hC, fun hγ' hγ hγ1 ↦ h hγ' hγ (by simp only [hγ1, hx1])⟩

variable {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V} {U : Set (ℝ × ℝ)} {a c M s : ℝ}

/-- On the slice at `s` of a `C¹` Floer solution with uniformly tame `J`, defined on an open set
containing the line `{s} × ℝ`, the squared `L²` norm of the defect `∂_t u - X_{H_t}(u)` is at most
`(1 + M²) / c` times the energy of the slice. No boundary condition is imposed on the slice. -/
theorem integral_norm_sq_sub_le_mul_setIntegral_floerEnergyDensity
    (hH : ContDiff ℝ 2 (uncurry H)) (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hsU : ∀ t, (s, t) ∈ U) (hc : 0 < c)
    (hJc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (s, t) v))
    (hJM : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖J (s, t) v‖ ≤ M * ‖v‖)
    (hfloer : ∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (s, t))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) : ℝ × ℝ →ₗ[ℝ] V)) :
    ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (s, t) (0, 1) -
      ω.hamiltonianVectorField (H t) (u (s, t))‖ ^ 2 ≤
      (1 + M ^ 2) / c *
        ∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  -- The energy density controls the defect of the loop pointwise.
  have hdef (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ u (s, t) (0, 1) - ω.hamiltonianVectorField (H t) (u (s, t))‖ ^ 2 ≤
        (1 + M ^ 2) / c * e (s, t) := by
    have h := ω.mul_norm_sq_add_norm_sq_perturbedFDeriv_le_mul_floerEnergyDensity hc.le
      (hJc t ht) (hJM t ht) (hfloer t ht)
    rw [← sliceDefect_hamiltonianVectorField, sliceDefect_def] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  have hslicec : Continuous fun t ↦ e (s, t) :=
    continuous_slice_of_continuousOn (ω.continuousOn_floerEnergyDensity hU hu contDiffOn_const
      (contDiff_uncurry_cylindrical (hH.of_le (by norm_num))).contDiffOn) hsU
  have hdefc : Continuous fun t ↦
      ‖fderiv ℝ u (s, t) (0, 1) - ω.hamiltonianVectorField (H t) (u (s, t))‖ ^ 2 :=
    (continuous_norm_sliceDefect_sq (X := fun t ↦ ω.hamiltonianVectorField (H t)) hU hu
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous hsU).congr fun t ↦ by
        rw [sliceDefect_def]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_const_mul]
  exact integral_mono_on zero_le_one (hdefc.intervalIntegrable _ _)
    ((continuous_const.mul hslicec).intervalIntegrable _ _) hdef

omit [FiniteDimensional ℝ V] in
/-- The slice `t ↦ u (s, t)` of a `C¹` map on an open set containing the line `{s} × ℝ` has the
continuous derivative `t ↦ ∂_t u (s, t)`. -/
private theorem continuous_and_hasDerivAt_slice (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hsU : ∀ t, (s, t) ∈ U) :
    (Continuous fun t ↦ fderiv ℝ u (s, t) (0, 1)) ∧
      ∀ t, HasDerivAt (fun t ↦ u (s, t)) (fderiv ℝ u (s, t) (0, 1)) t :=
  ⟨continuous_slice_of_continuousOn
      ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const) hsU,
    fun t ↦ hasDerivAt_slice_right ((hu.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hsU t)))⟩

/-- **The action defect of a Floer slice, from a linear estimate.** Let `H` be a `C²`
Hamiltonian, `x` an orbit of its Hamiltonian vector field, and `P` a boundary condition on paths
with the linear estimate and the matching endpoint terms of
`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_forall_norm_le`, and let `c > 0` and
`M` be tameness constants. Then there are `δ > 0` and `K > 0` with the following property. Let
`u` be `C¹` on an open set containing the line `{s} × ℝ`, with `u(s, ·) - x` satisfying `P`,
solving the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` along the slice at `s` for almost
complex structures satisfying `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` there. If the path
`u(s, ·)` is `δ`-close to `x` on `[0, 1]`, its action is within `K` times the energy of its slice:
`|A_H(u(s, ·)) - A_H(x)| ≤ K ∫₀¹ e(s, t) dt`. The constants do not depend on `u`, `J` or `s`. -/
theorem exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_forall_norm_le
    {P : (ℝ → V) → Prop} {C₀ : ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hC₀ : 0 ≤ C₀)
    (hA : ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      P w → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖)
    (hP : ∀ ⦃w : ℝ → V⦄, P w → ω (x 1) (w 1) = ω (x 0) (w 0)) (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 < K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U → (∀ t, (s, t) ∈ U) →
      P (fun t ↦ u (s, t) - x t) → (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (s, t) v)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖J (s, t) v‖ ≤ M * ‖v‖) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (s, t))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ) →
      |ω.hamiltonianAction H (fun t ↦ u (s, t)) - ω.hamiltonianAction H x| ≤
        K * ∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  obtain ⟨δ, hδ, C₁, hC₁, hB⟩ :=
    exists_abs_hamiltonianAction_sub_le_of_forall_norm_le hH hx hC₀ hA hP
  refine ⟨δ, hδ, C₁ * ((1 + M ^ 2) / c) + 1, by positivity,
    fun {u J U s} hU hu hsU huP hJc hJM hfloer hclose ↦ ?_⟩
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  obtain ⟨hγ', hγ⟩ := continuous_and_hasDerivAt_slice hU hu hsU
  have hact := hB hγ' hγ huP hclose
  have hint := integral_norm_sq_sub_le_mul_setIntegral_floerEnergyDensity hH hU hu hsU hc hJc hJM
    hfloer
  have hg0 : 0 ≤ ∫ t in Icc (0 : ℝ) 1, e (s, t) :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦
      ω.floerEnergyDensity_nonneg (tames_of_mul_norm_sq_le hc (hJc t ht)) (hfloer t ht)
  calc _ ≤ C₁ * ((1 + M ^ 2) / c * ∫ t in Icc (0 : ℝ) 1, e (s, t)) :=
        hact.trans (mul_le_mul_of_nonneg_left hint hC₁)
    _ ≤ (C₁ * ((1 + M ^ 2) / c) + 1) * ∫ t in Icc (0 : ℝ) 1, e (s, t) := by
        rw [← mul_assoc, add_mul, one_mul]
        exact le_add_of_nonneg_right hg0

/-- **The action defect of a Floer slice near a nondegenerate orbit.** Let `H` be a `C²`
Hamiltonian and let `x` be a nondegenerate orbit as in
`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_nondegenerate`, and let `c > 0` and
`M` be tameness constants. Then there are `δ > 0` and `K > 0` with the following property. Let
`u` be `C¹` on an open set containing the line `{s} × ℝ`, with `u(s, 1) = u(s, 0)`, solving the
Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` along the loop at `s` for almost complex
structures satisfying `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` there. If the loop `u(s, ·)` is
`δ`-close to `x` on `[0, 1]`, its action is within `K` times the energy of its slice:
`|A_H(u(s, ·)) - A_H(x)| ≤ K ∫₀¹ e(s, t) dt`. The constants depend only on `ω`, `H`, `x`, `c` and
`M`, not on `u`, `J` or `s`. -/
theorem exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 < K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U → (∀ t, (s, t) ∈ U) →
      u (s, 1) = u (s, 0) → (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (s, t) v)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖J (s, t) v‖ ≤ M * ‖v‖) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (s, t))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ) →
      |ω.hamiltonianAction H (fun t ↦ u (s, t)) - ω.hamiltonianAction H x| ≤
        K * ∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_nondegenerate hH hx hnd
  obtain ⟨δ, hδ, K, hK, h⟩ :=
    exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_forall_norm_le hH hx
      hC₀ hA (fun w (hw : w 1 = w 0) ↦ by rw [hw, hx1]) c M hc
  exact ⟨δ, hδ, K, hK, fun hU hu hsU hu1 ↦ h hU hu hsU (by simp only [hu1, hx1])⟩

/-- **A Floer slice near an orbit, from a linear estimate.** Let `H` be a `C²` Hamiltonian, `x` an
orbit of its Hamiltonian vector field, and `P` a boundary condition on paths with the linear
estimate of `TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_forall_norm_le`, and
let `c > 0` and `M` be tameness constants. There are `δ > 0` and `K ≥ 0`, not depending on the
solution, such that every path `u(s, ·)` of a Floer solution with `u(s, ·) - x` satisfying `P`
which is `δ`-close to `x` on `[0, 1]` is uniformly within `K` times the square root of the energy
of its slice: `‖u(s, t) - x(t)‖ ≤ K √(∫₀¹ e(s, t) dt)` for `t ∈ [0, 1]`. -/
theorem exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le
    {P : (ℝ → V) → Prop} {C₀ : ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hC₀ : 0 ≤ C₀)
    (hA : ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      P w → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖)
    (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 ≤ K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U → (∀ t, (s, t) ∈ U) →
      P (fun t ↦ u (s, t) - x t) → (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (s, t) v)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖J (s, t) v‖ ≤ M * ‖v‖) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (s, t))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ K *
        √(∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) := by
  obtain ⟨δ, hδ, C, hC, hB⟩ := exists_forall_norm_sub_le_mul_integral_of_forall_norm_le hH hx hC₀ hA
  refine ⟨δ, hδ, C * √((1 + M ^ 2) / c), by positivity,
    fun {u J U s} hU hu hsU huP hJc hJM hfloer hclose t ht ↦ ?_⟩
  set η : ℝ → ℝ := fun t ↦ ‖fderiv ℝ u (s, t) (0, 1) - ω.hamiltonianVectorField (H t) (u (s, t))‖
  obtain ⟨hγ', hγ⟩ := continuous_and_hasDerivAt_slice hU hu hsU
  have hηc : Continuous η :=
    (continuous_sliceDefect_slice (X := fun t ↦ ω.hamiltonianVectorField (H t)) hU hu
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous hsU).norm.congr fun t ↦ by
        rw [sliceDefect_def]
  -- By Cauchy–Schwarz, the `L¹` norm of the defect is at most its `L²` norm.
  have hCS := integral_le_sqrt_mul_sqrt_integral_sq zero_le_one
    ((hηc.pow 2).intervalIntegrable 0 1)
  rw [sub_zero, Real.sqrt_one, one_mul] at hCS
  have hint := integral_norm_sq_sub_le_mul_setIntegral_floerEnergyDensity hH hU hu hsU hc hJc hJM
    hfloer
  calc ‖u (s, t) - x t‖ ≤ C * ∫ t in (0 : ℝ)..1, η t := hB hγ' hγ huP hclose t ht
    _ ≤ C * √((1 + M ^ 2) / c * ∫ t in Icc (0 : ℝ) 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) :=
        mul_le_mul_of_nonneg_left (hCS.trans (Real.sqrt_le_sqrt hint)) hC
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), mul_assoc]

/-- **A Floer slice near a nondegenerate orbit.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity`,
there are `δ > 0` and `K ≥ 0`, depending only on `ω`, `H`, `x`, `c` and `M`, such that every loop
`u(s, ·)` of a Floer solution which is `δ`-close to `x` on `[0, 1]` is uniformly within `K` times
the square root of the energy of its slice: `‖u(s, t) - x(t)‖ ≤ K √(∫₀¹ e(s, t) dt)` for
`t ∈ [0, 1]`. -/
theorem exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 ≤ K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U → (∀ t, (s, t) ∈ U) →
      u (s, 1) = u (s, 0) → (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (s, t) v)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖J (s, t) v‖ ≤ M * ‖v‖) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (s, t))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ K *
        √(∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_nondegenerate hH hx hnd
  obtain ⟨δ, hδ, K, hK, h⟩ :=
    exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le hH hx hC₀
      hA c M hc
  exact ⟨δ, hδ, K, hK, fun hU hu hsU hu1 ↦ h hU hu hsU (by simp only [hu1, hx1])⟩

/-- **A path near an orbit from the energy of a window, from a linear estimate.** Let `H` be a
`C²` Hamiltonian, `x` an orbit of its Hamiltonian vector field, and `P` a boundary condition on
paths with the linear estimate of
`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_forall_norm_le`, and let `c > 0`
and `M` be tameness constants. There are `δ > 0` and `K ≥ 0`, not depending on the solution, with
the following property. Let `u` be `C¹` on an open set containing `[s, s + h] × ℝ`, `h > 0`, with
`u(r, ·) - x` satisfying `P` for `r ∈ [s, s + h]`, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[s, s + h] × [0, 1]` for almost complex structures
satisfying `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` there, `δ`-close to `x` there, and with
`‖∂_s u‖ ≤ L` there. Then for `t ∈ [0, 1]`, `‖u(s, t) - x(t)‖ ≤ L h + K √(W / h)`, where `W` is the
energy of `u` over `[s, s + h] × [0, 1]`. -/
theorem exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le
    {P : (ℝ → V) → Prop} {C₀ : ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hC₀ : 0 ≤ C₀)
    (hA : ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      P w → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖)
    (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 ≤ K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s h L : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U →
      Icc s (s + h) ×ˢ univ ⊆ U → 0 < h → (∀ r ∈ Icc s (s + h), P (fun t ↦ u (r, t) - x t)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ‖fderiv ℝ u z (1, 0)‖ ≤ L) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ L * h + K * √((∫ z in Icc s (s + h) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) / h) := by
  obtain ⟨δ, hδ, K, hK, hnear⟩ :=
    exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le hH hx hC₀
      hA c M hc
  refine ⟨δ, hδ, K, hK, fun {u J U s h L} hU hu hR hh huP hJc hJM hfloer hclose hL t ht ↦ ?_⟩
  have hRU : Icc s (s + h) ×ˢ Icc (0 : ℝ) 1 ⊆ U :=
    fun z hz ↦ hR ⟨hz.1, mem_univ _⟩
  obtain ⟨σ, hσ, hσle⟩ := ω.exists_mem_Icc_mul_setIntegral_floerEnergyDensity_le
    (Ks := fun _ _ ↦ 0) hU hu contDiffOn_const
    (contDiff_uncurry_cylindrical (hH.of_le (by norm_num))).contDiffOn hh hRU
  -- The slice at `σ` has energy at most `W / h`, so it is uniformly close to `x`.
  have hσx := hnear hU hu (fun t ↦ hR ⟨hσ, mem_univ t⟩) (huP σ hσ)
    (fun t ht ↦ hJc _ ⟨hσ, ht⟩) (fun t ht ↦ hJM _ ⟨hσ, ht⟩) (fun t ht ↦ hfloer _ ⟨hσ, ht⟩)
    (fun t ht ↦ hclose _ ⟨hσ, ht⟩) t ht
  -- Along `[s, σ]` the path moves by at most `L (σ - s) ≤ L h`.
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (s, t) ⟨⟨le_rfl, by linarith⟩, ht⟩)
  have hmv : ‖u (σ, t) - u (s, t)‖ ≤ L * h := by
    have hd (r : ℝ) (hr : r ∈ Icc s σ) :
        HasDerivAt (fun r ↦ u (r, t)) (fderiv ℝ u (r, t) (1, 0)) r :=
      hasDerivAt_slice_left ((hu.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hR ⟨⟨hr.1, hr.2.trans hσ.2⟩, mem_univ t⟩)))
    have h' := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r ↦ u (r, t))
      (fun r hr ↦ (hd r hr).hasDerivWithinAt)
      (fun r hr ↦ hL (r, t) ⟨⟨hr.1, hr.2.le.trans hσ.2⟩, ht⟩) σ ⟨hσ.1, le_rfl⟩
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [hσ.2]) hL0)
  calc ‖u (s, t) - x t‖ ≤ ‖u (s, t) - u (σ, t)‖ + ‖u (σ, t) - x t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * h + K * √((∫ z in Icc s (s + h) ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) / h) :=
        add_le_add (by rwa [norm_sub_rev]) (hσx.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((le_div_iff₀' hh).2 hσle)) hK))

/-- **A loop near a nondegenerate orbit from the energy of a window.** Let `H` be a `C²`
Hamiltonian, `x` a nondegenerate orbit as in
`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_nondegenerate`, and `c > 0` and `M`
tameness constants. There are `δ > 0` and `K ≥ 0`, depending only on `ω`, `H`, `x`, `c` and `M`,
with the following property. Let `u` be `C¹` on an open set containing `[s, s + h] × ℝ`, `h > 0`,
with `u(r, 1) = u(r, 0)` for `r ∈ [s, s + h]`, solving the Floer equation
`∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[s, s + h] × [0, 1]` for almost complex structures
satisfying `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` there, `δ`-close to `x` there, and with
`‖∂_s u‖ ≤ L` there. Then for `t ∈ [0, 1]`, `‖u(s, t) - x(t)‖ ≤ L h + K √(W / h)`, where `W` is the
energy of `u` over `[s, s + h] × [0, 1]`. -/
theorem exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0) (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 ≤ K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s h L : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U →
      Icc s (s + h) ×ˢ univ ⊆ U → 0 < h → (∀ r ∈ Icc s (s + h), u (r, 1) = u (r, 0)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ‖fderiv ℝ u z (1, 0)‖ ≤ L) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ L * h + K * √((∫ z in Icc s (s + h) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) / h) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_nondegenerate hH hx hnd
  obtain ⟨δ, hδ, K, hK, hwin⟩ :=
    exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le hH
      hx hC₀ hA c M hc
  exact ⟨δ, hδ, K, hK, fun hU hu hR hh hper ↦
    hwin hU hu hR hh fun r hr ↦ by simp only [hper r hr, hx1]⟩

/-- Under the hypotheses of
`TauCeti.SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le`,
there are `s₀ > a` and `K > 0` such that beyond `s₀` the distance of the action `A_H(u(s, ·))` to
`A_H(x)` is at most `K` times the energy of the slice at `s`. -/
private theorem exists_forall_abs_hamiltonianAction_sub_le_mul_setIntegral_of_forall_norm_le
    {P : (ℝ → V) → Prop} {C₀ : ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hC₀ : 0 ≤ C₀)
    (hA : ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      P w → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖)
    (hP : ∀ ⦃w : ℝ → V⦄, P w → ω (x 1) (w 1) = ω (x 0) (w 0))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (huP : ∀ s, a < s → P (fun t ↦ u (s, t) - x t))
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ s₀, a < s₀ ∧ ∃ K, 0 < K ∧ ∀ s, s₀ ≤ s →
      |ω.hamiltonianAction H (fun t ↦ u (s, t)) - ω.hamiltonianAction H x| ≤
        K * ∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  obtain ⟨δ, hδ, K, hKpos, hslice⟩ :=
    exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_forall_norm_le hH hx
      hC₀ hA hP c M hc
  -- Eventually the paths are `δ`-close to `x`.
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hux δ hδ)
  refine ⟨max s₁ (a + 1), (lt_add_one a).trans_le (le_max_right _ _), K, hKpos, fun s hs ↦ ?_⟩
  have hsa : a < s := (lt_add_one a).trans_le ((le_max_right _ _).trans hs)
  refine hslice (isOpen_Ioi.prod isOpen_univ) (hu.of_le (by norm_num))
    (fun t ↦ ⟨hsa, mem_univ t⟩) (huP s hsa) (fun t ht ↦ hJc _ ⟨hsa, ht⟩)
    (fun t ht ↦ hJM _ ⟨hsa, ht⟩) (fun t ht ↦ hfloer _ ⟨hsa, ht⟩) fun t ht ↦ ?_
  have h := hs₁ s ((le_max_left _ _).trans hs) t ht
  rw [dist_comm, dist_eq_norm] at h
  exact h.le

/-- Along a Floer solution of finite energy on `(a, ∞) × [0, 1]` whose horizontal sides contribute
equally to the area, the action of the paths beyond `s₀ > a` exceeds that at `s₀` by at most the
energy of the half-strip. -/
private theorem hamiltonianAction_le_add_toReal_of_integral_eq (hH : ContDiff ℝ 1 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ))
    (hside : ∀ s₁ s₂, a < s₁ → s₁ ≤ s₂ →
      ∫ s in s₁..s₂, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
        ∫ s in s₁..s₂, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s))
    (hJ : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {s₀ b : ℝ} (hs₀ : a < s₀) (hb : s₀ ≤ b) :
    ω.hamiltonianAction H (fun t ↦ u (b, t)) ≤ ω.hamiltonianAction H (fun t ↦ u (s₀, t)) +
      (∫⁻ z in Ioi a ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)).toReal := by
  have hsub : Icc s₀ b ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi a ×ˢ Icc 0 1 :=
    prod_mono (fun r hr ↦ hs₀.trans_le hr.1) le_rfl
  have h := ω.setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub_of_integral_eq
    (fun z hz ↦ hJ z (hsub hz)) hH (isOpen_Ioi.prod isOpen_univ) hu hb
    (hsub.trans (prod_mono le_rfl (subset_univ _))) (hside s₀ b hs₀ hb)
    fun z hz ↦ hfloer z (hsub hz)
  have h' := (ENNReal.ofReal_le_iff_le_toReal hE).1 (h.symm.trans_le (lintegral_mono_set hsub))
  linarith

/-- **Exponential convergence of the action, from a linear estimate.** Let `H` be a `C²`
Hamiltonian, `x` an orbit of its Hamiltonian vector field, and `P` a boundary condition on paths
with the linear estimate and the matching endpoint terms of
`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_forall_norm_le`. Let `u` be a `C²`
solution of the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(a, ∞) × [0, 1]`, with
`u(s, ·) - x` satisfying `P` for `s > a`, such that over every interval `[s₁, s₂] ⊆ (a, ∞)` the
integrals of the primitive `ω(γ, γ')` along the two horizontal sides agree, for almost complex
structures satisfying `c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` with `c > 0`, and with finite
energy. If the paths `u(s, ·)` converge uniformly on `[0, 1]` to `x`, their actions converge
exponentially fast to the action of `x`: eventually `|A_H(x) - A_H(u(s, ·))| ≤ C exp (-κ s)`, for
some `κ > 0`.

The action `A(s)` increases in `s`, and near `x` its distance to `A_H(x)` is at most `K` times the
energy of the slice at `s`, which is `A'(s)`; this makes the deficit `A_H(x) - A(s)` halve over
every step of length `K`. No limit of the actions is needed in advance: an excess
`A(s) - A_H(x) > 0` would double over every step (`TauCeti.le_of_forall_two_mul_sub_le_sub`),
against the bound on `A` given by the finite energy. -/
theorem exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le
    {P : (ℝ → V) → Prop} {C₀ : ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hC₀ : 0 ≤ C₀)
    (hA : ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      P w → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖)
    (hP : ∀ ⦃w : ℝ → V⦄, P w → ω (x 1) (w 1) = ω (x 0) (w 0))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (huP : ∀ s, a < s → P (fun t ↦ u (s, t) - x t))
    (hside : ∀ s₁ s₂, a < s₁ → s₁ ≤ s₂ →
      ∫ s in s₁..s₂, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
        ∫ s in s₁..s₂, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s))
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop,
      |ω.hamiltonianAction H x - ω.hamiltonianAction H (fun t ↦ u (s, t))| ≤
        C * Real.exp (-(κ * s)) := by
  set A : ℝ → ℝ := fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))
  set a₀ := ω.hamiltonianAction H x
  have hH1 : ContDiff ℝ 1 (uncurry H) := hH.of_le (by norm_num)
  have hJ : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ω.Tames (J z) := fun z hz ↦
    tames_of_mul_norm_sq_le hc (hJc z hz)
  obtain ⟨s₀, hs₀a, K, hKpos, hfle⟩ :=
    exists_forall_abs_hamiltonianAction_sub_le_mul_setIntegral_of_forall_norm_le hH hx hC₀ hA hP
      hu huP hc hJc hJM hfloer hux
  have hmono : MonotoneOn A (Ioi a) :=
    ω.monotoneOn_hamiltonianAction_of_floer_of_integral_eq isOpen_Ioi hH1 hu
      (fun s₁ hs₁ s₂ _ h ↦ hside s₁ s₂ hs₁ h) hJ hfloer
  -- Over a step of length `K` the excess `A - a₀` at least doubles forwards and the deficit
  -- `a₀ - A` at least halves.
  have hdbl (s : ℝ) (hs : s₀ ≤ s) :
      2 * (A s - a₀) ≤ A (s + K) - a₀ ∧ A s - a₀ ≤ 2 * (A (s + K) - a₀) := by
    have hIcc : Icc s (s + K) ⊆ Ioi a := fun r hr ↦ (hs₀a.trans_le hs).trans_le hr.1
    have hsK : s ≤ s + K := by linarith
    obtain ⟨hint, heq⟩ :=
      ω.integrableOn_and_integral_setIntegral_floerEnergyDensity_eq_of_integral_eq hH1
        (isOpen_Ioi.prod isOpen_univ) hu hsK (prod_mono hIcc (subset_univ _))
        (hside s (s + K) (hs₀a.trans_le hs) hsK)
    exact two_mul_sub_le_and_sub_le_two_mul_of_abs_sub_le_mul hKpos (hmono.mono hIcc)
      (fun r hr ↦ hfle r (hs.trans hr.1)) hint heq
  -- By the finite energy, `A` is bounded above beyond `s₀`, so the excess vanishes.
  have hle (s : ℝ) (hs : s₀ ≤ s) : A s ≤ a₀ :=
    le_of_forall_two_mul_sub_le_sub hKpos (hmono.mono fun r hr ↦ hs₀a.trans_le hr)
      (fun b hb ↦ hamiltonianAction_le_add_toReal_of_integral_eq hH1 hu hside hJ hfloer hE hs₀a hb)
      (fun r hr ↦ (hdbl r hr).1) hs
  -- The deficit halves over every step of length `K`, so it decays exponentially.
  have hdecay (s : ℝ) (hs : s₀ ≤ s) :=
    le_div_mul_exp_of_antitoneOn (E := fun s ↦ a₀ - A s) (q := 1 / 2) (T := K) (by norm_num)
      (by norm_num)
      (fun s hs s' hs' h ↦ sub_le_sub_left (hmono (hs₀a.trans_le hs) (hs₀a.trans_le hs') h) _)
      (sub_nonneg.2 (hle s₀ le_rfl)) (fun s hs ↦ by linarith [(hdbl s hs).2]) hs
  refine ⟨Real.log 2 / K, div_pos (Real.log_pos one_lt_two) hKpos,
    2 * (a₀ - A s₀) * Real.exp (Real.log 2 / K * s₀),
    (eventually_ge_atTop s₀).mono fun s hs ↦ ?_⟩
  have hexp : Real.log (1 / 2) / K * (s - s₀) = Real.log 2 / K * s₀ + -(Real.log 2 / K * s) := by
    rw [one_div, Real.log_inv]
    ring
  rw [abs_of_nonneg (sub_nonneg.2 (hle s hs))]
  refine (hdecay s hs).trans_eq ?_
  rw [hexp, Real.exp_add]
  ring

/-- **Exponential decay of the energy, from a linear estimate.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le`,
the energy of `u` over `[s, ∞) × [0, 1]`, which is `A_H(x) - A_H(u(s, ·))`, is eventually at most
`C exp (-κ s)`, for some `κ > 0`. -/
theorem exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_forall_norm_le
    {P : (ℝ → V) → Prop} {C₀ : ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hC₀ : 0 ≤ C₀)
    (hA : ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      P w → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖)
    (hP : ∀ ⦃w : ℝ → V⦄, P w → ω (x 1) (w 1) = ω (x 0) (w 0))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (huP : ∀ s, a < s → P (fun t ↦ u (s, t) - x t))
    (hside : ∀ s₁ s₂, a < s₁ → s₁ ≤ s₂ →
      ∫ s in s₁..s₂, ω (u (s, 1)) (deriv (fun s ↦ u (s, 1)) s) =
        ∫ s in s₁..s₂, ω (u (s, 0)) (deriv (fun s ↦ u (s, 0)) s))
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∫⁻ z in Ici s ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        ENNReal.ofReal (C * Real.exp (-(κ * s))) := by
  obtain ⟨κ, hκ, C, hdecay⟩ :=
    exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le hH hx hC₀ hA hP hu huP
      hside hc hJc hJM hfloer hE hux
  -- The actions converge to the action of `x`, and the energy beyond `s` is their increase.
  have hlim : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)) := by
    have hup : Tendsto (fun s ↦ C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hκ))).const_mul C
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
      fun _ ↦ norm_nonneg _) (hdecay.mono fun s hs ↦ ?_) hup)
    rwa [Real.norm_eq_abs, abs_sub_comm]
  refine ⟨κ, hκ, C, (hdecay.and (eventually_gt_atTop a)).mono fun s hs ↦ ?_⟩
  rw [ω.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction_of_integral_eq
    (hH.of_le (by norm_num)) hu hside (fun z hz ↦ tames_of_mul_norm_sq_le hc (hJc z hz)) hfloer
    hs.2 hlim]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hs.1)

/-- **Exponential decay of the energy at a nondegenerate end.** Let `H` be a `C²` Hamiltonian,
and let `u` be a `C²` solution of the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the
half-cylinder `s > a`, with `1`-periodic loops, almost complex structures satisfying
`c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` with `c > 0`, and finite energy. Suppose that the loops
`u(s, ·)` converge uniformly as `s → ∞` to a `1`-periodic orbit `x` which is nondegenerate: the
propagator of `ζ' = dX_{H_t}(x(t)) ζ` has no nonzero fixed vector at time `1`. Then the energy of
`u` over `[s, ∞) × [0, 1]` is eventually at most `C exp (-κ s)`, for some `κ > 0`. -/
theorem exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp
    (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∫⁻ z in Ici s ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        ENNReal.ofReal (C * Real.exp (-(κ * s))) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_nondegenerate hH hx hnd
  have hx1 : x 1 = x 0 := by simpa using hxper 0
  -- The two horizontal sides of the half-cylinder are glued.
  exact exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_forall_norm_le hH hx
    hC₀ hA (fun w (hw : w 1 = w 0) ↦ by rw [hw, hx1]) hu
    (fun s hs ↦ by simp only [show u (s, 1) = u (s, 0) by simpa using hper s hs 0, hx1])
    (fun _ _ hs₁ h ↦ ω.integral_symplecticForm_deriv_eq_of_eqOn h fun s hs ↦ by
      simpa using hper s (hs₁.trans_le hs.1) 0)
    hc hJc hJM hfloer hE hux.tendstoUniformlyOn

/-- On a half-strip `(a, ∞) × [0, 1]` on which `u` solves the Floer equation for tame almost complex
structures, the energy over a window `[s, s + h] × [0, 1]`, `s > a`, is at most the energy over
`[s, ∞) × [0, 1]`. -/
private theorem ofReal_setIntegral_floerEnergyDensity_le (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hc : 0 < c)
    (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {h : ℝ} (hsa : a < s) :
    ENNReal.ofReal (∫ z in Icc s (s + h) ×ˢ Icc (0 : ℝ) 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
      ∫⁻ z in Ici s ×ˢ Icc (0 : ℝ) 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  have hmem (z : ℝ × ℝ) (hz : z ∈ Icc s (s + h) ×ˢ Icc 0 1) : z ∈ Ioi a ×ˢ Icc 0 1 :=
    ⟨hsa.trans_le hz.1.1, hz.2⟩
  rw [ofReal_integral_eq_lintegral_ofReal (ω.integrableOn_floerEnergyDensity
      (isOpen_Ioi.prod isOpen_univ) hu contDiffOn_const
      (contDiff_uncurry_cylindrical (hH.of_le (by norm_num))).contDiffOn
      (isCompact_Icc.prod isCompact_Icc) fun z hz ↦ ⟨(hmem z hz).1, mem_univ _⟩)
    ((ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2 (Eventually.of_forall
      fun z hz ↦ ω.floerEnergyDensity_nonneg (tames_of_mul_norm_sq_le hc (hJc z (hmem z hz)))
        (hfloer z (hmem z hz))))]
  exact lintegral_mono_set (prod_mono Icc_subset_Ici_self le_rfl)

/-- **Exponential convergence from exponential decay of the energy, from a linear estimate.** Let
`H` be a `C²` Hamiltonian, `x` an orbit of its Hamiltonian vector field, and `P` a boundary
condition on paths with the linear estimate of
`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_forall_norm_le`. Let `u` be a
`C¹` solution of the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `(a, ∞) × [0, 1]`, with
`u(s, ·) - x` satisfying `P` for `s > a`, almost complex structures satisfying
`c ‖v‖² ≤ ω(v, J z v)` and `‖J z v‖ ≤ M ‖v‖` with `c > 0`, and `‖∂_s u‖ ≤ L`, whose paths `u(s, ·)`
converge uniformly on `[0, 1]` to `x`. If the energy of `u` over `[s, ∞) × [0, 1]` is eventually at
most `C exp (-κ s)`, then eventually `‖u(s, t) - x(t)‖ ≤ C' exp (-κ s / 3)` for `t ∈ [0, 1]`. -/
theorem exists_eventually_norm_sub_le_exp_of_forall_norm_le {P : (ℝ → V) → Prop} {C₀ κ C L : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hC₀ : 0 ≤ C₀)
    (hA : ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      P w → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖)
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hP : ∀ s, a < s → P (fun t ↦ u (s, t) - x t))
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hL : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ‖fderiv ℝ u z (1, 0)‖ ≤ L)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1))
    (hdecay : ∀ᶠ s in atTop, ∫⁻ z in Ici s ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        ENNReal.ofReal (C * Real.exp (-(κ * s)))) :
    ∃ C', ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x t‖ ≤ C' * Real.exp (-(κ / 3 * s)) := by
  set e : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  obtain ⟨δ, hδ, K, hK, hwin⟩ :=
    exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le hH
      hx hC₀ hA c M hc
  have hclose : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ :=
    (Metric.tendstoUniformlyOn_iff.1 hux δ hδ).mono fun s hs t ht ↦ by
      rw [← dist_eq_norm, dist_comm]
      exact (hs t ht).le
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hdecay.and (hclose.and (eventually_gt_atTop a)))
  set C₁ := max C 0
  refine ⟨K * √C₁ + L, (eventually_ge_atTop s₀).mono fun s hs t ht ↦ ?_⟩
  obtain ⟨hdec, -, hsa⟩ := hs₀ s hs
  -- Compare with the energy of the window `[s, s + h]`, for the step `h = exp (-κ s / 3)`.
  set h := Real.exp (-(κ / 3 * s)) with hhdef
  have hh : 0 < h := Real.exp_pos _
  have hh3 : Real.exp (-(κ * s)) = h * h ^ 2 := by
    rw [hhdef, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hmem (z : ℝ × ℝ) (hz : z ∈ Icc s (s + h) ×ˢ Icc 0 1) : z ∈ Ioi a ×ˢ Icc 0 1 :=
    ⟨hsa.trans_le hz.1.1, hz.2⟩
  -- The energy over `[s, s + h] × [0, 1]` is at most the energy beyond `s`.
  have hRle : ∫ z in Icc s (s + h) ×ˢ Icc (0 : ℝ) 1, e z ≤ C₁ * Real.exp (-(κ * s)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      ((ofReal_setIntegral_floerEnergyDensity_le hH hu hc hJc hfloer hsa).trans
        (hdec.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))))
  have hWh : (∫ z in Icc s (s + h) ×ˢ Icc (0 : ℝ) 1, e z) / h ≤ C₁ * h ^ 2 :=
    (div_le_iff₀ hh).2 (hRle.trans_eq (by rw [hh3]; ring))
  refine (hwin (isOpen_Ioi.prod isOpen_univ) hu (prod_mono (fun r hr ↦ hsa.trans_le hr.1) le_rfl)
    hh (fun r hr ↦ hP r (hsa.trans_le hr.1)) (fun z hz ↦ hJc z (hmem z hz))
    (fun z hz ↦ hJM z (hmem z hz)) (fun z hz ↦ hfloer z (hmem z hz))
    (fun z hz ↦ (hs₀ z.1 (hs.trans hz.1.1)).2.1 z.2 hz.2) (fun z hz ↦ hL z (hmem z hz)) t
    ht).trans ?_
  calc L * h + K * √((∫ z in Icc s (s + h) ×ˢ Icc (0 : ℝ) 1, e z) / h) ≤
        L * h + K * √(C₁ * h ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWh) hK) _
    _ = (K * √C₁ + L) * Real.exp (-(κ / 3 * s)) := by
        rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_sq hh.le]
        ring

/-- **Exponential convergence at a nondegenerate end.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp`, suppose
moreover that `∂_s u` is bounded by `L` on the half-cylinder. Then the loops `u(s, ·)` converge to
the nondegenerate orbit `x` exponentially fast: for some `κ > 0` and `C`, eventually
`‖u(s, t) - x(t)‖ ≤ C exp (-κ s)` for every `t`. -/
theorem exists_pos_eventually_norm_sub_le_exp {L : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hL : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ‖fderiv ℝ u z (1, 0)‖ ≤ L)
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)) := by
  obtain ⟨κ₀, hκ₀, C₀, hdecay⟩ := exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp
    hH hu hper hc hJc hJM hfloer hE hxper hx hnd hux
  obtain ⟨C₁, hC₁, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_nondegenerate hH hx hnd
  have hx1 : x 1 = x 0 := by simpa using hxper 0
  obtain ⟨C, hC⟩ := exists_eventually_norm_sub_le_exp_of_forall_norm_le hH hx hC₁ hA
    (hu.of_le (by norm_num))
    (fun s hs ↦ by simp only [show u (s, 1) = u (s, 0) by simpa using hper s hs 0, hx1]) hc hJc
    hJM hfloer hL hux.tendstoUniformlyOn hdecay
  refine ⟨κ₀ / 3, by positivity, C, (hC.and (eventually_gt_atTop a)).mono fun s hs t ↦ ?_⟩
  -- Reduce to `t ∈ [0, 1)` by periodicity.
  obtain ⟨t', ht', heq⟩ := ((hper s hs.2).sub hxper).exists_mem_Ico₀ one_pos t
  simp only [Pi.sub_apply] at heq
  rw [heq]
  exact hs.1 t' (Ico_subset_Icc_self ht')

/-- **The Floer equation bounds the distance of `du` from a stationary cylinder.** Let `u` solve
the Floer equation `∂ₛu + j (∂ₜu - X_{H_t}(u)) = 0` at `z = (s, t)` for an almost complex
structure `j` with `‖j v‖ ≤ m ‖v‖`, and let `X_{H_t}` be `L`-Lipschitz on a set containing `u(z)`
and a point `y`. Then the derivative of `u` at `z` is within
`(1 + m) ‖∂ₛu(z)‖ + L ‖u(z) - y‖` of the derivative `(σ, τ) ↦ τ X_{H_t}(y)` of the stationary
cylinder through `y`. -/
theorem norm_fderiv_sub_smulRight_le_of_isComplexLinearMap {u : ℝ × ℝ → V} {z : ℝ × ℝ}
    {j : AlmostComplexStructure V} {m : ℝ} {L : NNReal} {A : Set V} {y : V}
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) j
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hj : ∀ v, ‖j v‖ ≤ m * ‖v‖) (hL : LipschitzOnWith L (ω.hamiltonianVectorField (H z.2)) A)
    (huA : u z ∈ A) (hyA : y ∈ A) :
    ‖fderiv ℝ u z -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) y)‖ ≤
        (1 + m) * ‖fderiv ℝ u z (1, 0)‖ + L * ‖u z - y‖ := by
  set D := fderiv ℝ u z -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) y)
  -- The Floer equation: `∂ₜu - X_{H_t}(u) = j ∂ₛu`.
  have hdef : fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (H z.2) (u z) =
      j (fderiv ℝ u z (1, 0)) := by
    have h := hfloer.apply_stdComplexLineImag
    simp only [ContinuousLinearMap.coe_coe, perturbedFDeriv_apply_stdComplexLineImag,
      perturbedFDeriv_apply_stdComplexLineReal] at h
    simpa [stdComplexLineReal_eq, stdComplexLineImag_eq, hamiltonianVectorField_const] using h
  have hD₁ : D (1, 0) = fderiv ℝ u z (1, 0) := by simp [D]
  have hD₂ : D (0, 1) = j (fderiv ℝ u z (1, 0)) +
      (ω.hamiltonianVectorField (H z.2) (u z) - ω.hamiltonianVectorField (H z.2) y) := by
    rw [← hdef]
    simp [D]
  calc ‖D‖ ≤ ‖D (1, 0)‖ + ‖D (0, 1)‖ := D.opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one
    _ ≤ ‖fderiv ℝ u z (1, 0)‖ + (m * ‖fderiv ℝ u z (1, 0)‖ + L * ‖u z - y‖) := by
        rw [hD₁, hD₂]
        exact add_le_add le_rfl (norm_add_le_of_le (hj _) (hL.norm_sub_le huA hyA))
    _ = (1 + m) * ‖fderiv ℝ u z (1, 0)‖ + L * ‖u z - y‖ := by ring

end TauCeti.SymplecticForm

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V} {u : ℝ × ℝ → V} {a : ℝ} {x : ℝ → V}

/-- **Exponential decay of `∂ₛu` at a nondegenerate end.** Let `H` be a `C³`, `1`-periodic
Hamiltonian and `J_t(x)` a `1`-periodic family of almost complex structures, `C²` on an open set
`W ⊆ ℝ × V` containing `ℝ × K` for a compact `K ⊆ V`, and tamed by `ω` on `ℝ × K`. Let `u` be a
`C³` solution of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` on the half-cylinder
`s > a`, with `1`-periodic loops in `K` and finite energy, whose loops `u(s, ·)` converge uniformly
to a `1`-periodic orbit `x` that is nondegenerate: the propagator of `ζ' = dX_{H_t}(x(t)) ζ` has no
nonzero fixed vector at time `1`. Then `∂ₛu` decays exponentially: for some `κ > 0` and `C`,
eventually `‖∂ₛu(s, t)‖ ≤ C exp (-κ s)` for every `t`. -/
theorem exists_pos_eventually_norm_fderiv_apply_one_zero_le_exp (hH : ContDiff ℝ 3 (uncurry H))
    (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hu : ContDiffOn ℝ 3 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t, ‖fderiv ℝ u (s, t) (1, 0)‖ ≤ C * Real.exp (-(κ * s)) := by
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hK
    (hJ.continuousOn.mono hKW) hJper hJt
  -- The energy of the end beyond `s` decays exponentially.
  obtain ⟨κ, hκ, C₀, hdecay⟩ := exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp
    (J := fun z ↦ J z.2 (u z)) (hH.of_le (by norm_num)) (hu.of_le (by norm_num)) hper hc
    (fun z hz v ↦ (hcM z.2 _ (huK z.1 hz.1 z.2) v).1)
    (fun z hz v ↦ (hcM z.2 _ (huK z.1 hz.1 z.2) v).2) hfloer hE hxper hx hnd hux
  -- `‖∂ₛu(z)‖²` is bounded by the energy beyond `z.1 - 1`.
  obtain ⟨C₁, hC₁⟩ := exists_forall_ofReal_norm_fderiv_sq_le_mul_setLIntegral_floerEnergyDensity
    hH hHper hW hJ hJper hK hKW hJt hu hper huK hfloer hE (lt_add_one a)
  set B := max C₁ 0 * (max C₀ 0 * Real.exp κ)
  have hB : 0 ≤ B := by positivity
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hdecay
  refine ⟨κ / 2, by positivity, √B, (eventually_ge_atTop (max (s₀ + 1) (a + 1))).mono
    fun s hs t ↦ ?_⟩
  have hs1 : s₀ ≤ s - 1 := by linarith [le_max_left (s₀ + 1) (a + 1)]
  have hsa : a + 1 ≤ s := (le_max_right _ _).trans hs
  have hsq : ‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 ≤ B * Real.exp (-(κ * s)) := by
    have h := (hC₁ (s, t) hsa).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C₁ 0))
      ((lintegral_mono_set (Set.prod_mono Ioi_subset_Ici_self le_rfl)).trans
        ((hs₀ (s - 1) hs1).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.exp_pos _).le)))))
    rw [← ENNReal.ofReal_mul (le_max_right _ _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    refine h.trans_eq ?_
    rw [show -(κ * (s - 1)) = κ + -(κ * s) by ring, Real.exp_add]
    ring
  have hexp : (√B * Real.exp (-(κ / 2 * s))) ^ 2 = B * Real.exp (-(κ * s)) := by
    rw [mul_pow, Real.sq_sqrt hB, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    (hsq.trans_eq hexp.symm)


/-- **Exponential `C¹` convergence at a nondegenerate end.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_pos_eventually_norm_fderiv_apply_one_zero_le_exp`, the derivative of
`u` converges exponentially to the derivative `(σ, τ) ↦ τ X_{H_t}(x(t))` of the stationary cylinder
`(s, t) ↦ x(t)`: for some `κ > 0` and `C`, eventually

`‖du(s, t) - dt ⊗ X_{H_t}(x(t))‖ ≤ C exp (-κ s)` for every `t`.

Together with the exponential convergence of the loops
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_le_exp`), `u` converges to `x` in `C¹`
at an exponential rate along the end. -/
theorem exists_pos_eventually_norm_fderiv_sub_smulRight_le_exp (hH : ContDiff ℝ 3 (uncurry H))
    (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hu : ContDiffOn ℝ 3 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t, ‖fderiv ℝ u (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)) := by
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hK
    (hJ.continuousOn.mono hKW) hJper hJt
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  -- `∂ₛu` decays exponentially.
  obtain ⟨κ₁, hκ₁, C₁, h₁⟩ := exists_pos_eventually_norm_fderiv_apply_one_zero_le_exp hH hHper hW
    hJ hJper hK hKW hJt hu hper huK hfloer hE hxper hx hnd hux
  -- The loops converge exponentially, since `du` is bounded beyond `a + 1`.
  obtain ⟨L, hL⟩ := exists_forall_norm_fderiv_le_of_floer hH hHper hW hJ hJper hK hKW hJt hu hper
    huK hfloer hE (lt_add_one a)
  have hsub : Ioi (a + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi a ×ˢ Icc 0 1 :=
    Set.prod_mono (Ioi_subset_Ioi (by linarith)) le_rfl
  obtain ⟨κ₂, hκ₂, C₂, h₂⟩ := exists_pos_eventually_norm_sub_le_exp (a := a + 1)
    (J := fun z ↦ J z.2 (u z)) (L := L) hH2
    ((hu.of_le (by norm_num)).mono (Set.prod_mono (Ioi_subset_Ioi (by linarith)) le_rfl))
    (fun s hs ↦ hper s (by linarith)) hc
    (fun z hz v ↦ (hcM z.2 _ (huK z.1 (hsub hz).1 z.2) v).1)
    (fun z hz v ↦ (hcM z.2 _ (huK z.1 (hsub hz).1 z.2) v).2)
    (fun z hz ↦ hfloer z (hsub hz)) (ne_top_of_le_ne_top hE (lintegral_mono_set hsub))
    (fun z hz ↦ ((fderiv ℝ u z).unit_le_opNorm _ (by simp)).trans
      (hL z (mem_Ioi.1 hz.1).le))
    hxper hx hnd hux
  -- A Lipschitz constant for every `X_{H_t}` on `K` and the orbit.
  obtain ⟨Lx, hLx⟩ := ω.exists_forall_lipschitzOnWith_hamiltonianVectorField hH2 hHper
    (hK.union (hxper.compact_of_continuous one_ne_zero hxc)).isBounded
  set M' := max M 0
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, (1 + M') * max C₁ 0 + Lx * max C₂ 0,
    (h₁.and (h₂.and (eventually_ge_atTop (max (a + 1) 0)))).mono fun s ⟨hs₁, hs₂, hs⟩ t ↦ ?_⟩
  have hsa : a < s := by linarith [le_max_left (a + 1) 0]
  have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
  -- The Floer equation bounds `du - dt ⊗ X_{H_t}(x(t))` by `∂ₛu` and `u - x`.
  have hD := norm_fderiv_sub_smulRight_le_of_isComplexLinearMap (z := (s, t))
    (isComplexLinearMap_perturbedFDeriv_of_periodic hHper hJper isOpen_Ioi hper hfloer
      ⟨hsa, mem_univ _⟩) (fun v ↦ (hcM t _ (huK s hsa t) v).2) (hLx t)
    (Or.inl (huK s hsa t)) (Or.inr (mem_range_self t))
  have he₁ : Real.exp (-(κ₁ * s)) ≤ Real.exp (-(min κ₁ κ₂ * s)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs0))
  have he₂ : Real.exp (-(κ₂ * s)) ≤ Real.exp (-(min κ₁ κ₂ * s)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs0))
  have hu₁ : ‖fderiv ℝ u (s, t) (1, 0)‖ ≤ max C₁ 0 * Real.exp (-(min κ₁ κ₂ * s)) :=
    (hs₁ t).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left he₁ (le_max_right _ _)))
  have hu₂ : ‖u (s, t) - x t‖ ≤ max C₂ 0 * Real.exp (-(min κ₁ κ₂ * s)) :=
    (hs₂ t).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left he₂ (le_max_right _ _)))
  have : 0 ≤ M' := le_max_right _ _
  have : (0 : ℝ) ≤ Lx := Lx.coe_nonneg
  calc _ ≤ (1 + M) * ‖fderiv ℝ u (s, t) (1, 0)‖ + Lx * ‖u (s, t) - x t‖ := hD
    _ ≤ (1 + M') * ‖fderiv ℝ u (s, t) (1, 0)‖ + Lx * ‖u (s, t) - x t‖ := by
        gcongr
        exact le_max_left _ _
    _ ≤ (1 + M') * (max C₁ 0 * Real.exp (-(min κ₁ κ₂ * s))) +
        Lx * (max C₂ 0 * Real.exp (-(min κ₁ κ₂ * s))) := by gcongr
    _ = _ := by ring

/-- **Exponential `C¹` convergence at isolated nondegenerate orbits.** Let `H` be a `C³`,
`1`-periodic Hamiltonian and `J_t(x)` a `1`-periodic family of almost complex structures, `C²` on an
open set `W ⊆ ℝ × V` containing `ℝ × K` for a compact `K ⊆ V`, and tamed by `ω` on `ℝ × K`. Let `u`
be a `C³` solution of the Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` on the
half-cylinder `s > a`, with `1`-periodic loops in `K` and finite energy. Suppose that every
`1`-periodic orbit `x` of the Hamiltonian vector field in `K` is isolated, that is, it is the only
`1`-periodic orbit `y` with `y(0)` close to `x(0)`, and nondegenerate: the propagator of
`ζ' = dX_{H_t}(x(t)) ζ` has no nonzero fixed vector at time `1`. Then the loops `u(s, ·)` converge
to a `1`-periodic orbit `x`, exponentially fast in `C¹`: for some `κ > 0` and `C`, eventually

`‖u(s, t) - x(t)‖ + ‖du(s, t) - dt ⊗ X_{H_t}(x(t))‖ ≤ C exp (-κ s)` for every `t`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hu : ContDiffOn ℝ 3 u (Ioi a ×ˢ univ)) (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (huK : ∀ s, a < s → ∀ t, u (s, t) ∈ K)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hiso : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      ∃ ε > 0, ∀ y : ℝ → V, Periodic y 1 →
        (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) →
        dist (y 0) (x 0) < ε → y = x)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
        v = 0) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖u (s, t) - x t‖ + ‖fderiv ℝ u (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
            C * Real.exp (-(κ * s)) := by
  obtain ⟨c, hc, M, hcM⟩ := exists_pos_forall_mul_norm_sq_le_and_norm_le hK
    (hJ.continuousOn.mono hKW) hJper hJt
  have hsub : Ioi (a + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi a ×ˢ Icc 0 1 :=
    prod_mono (Ioi_subset_Ioi (by linarith)) le_rfl
  have hJc (z : ℝ × ℝ) (hz : z ∈ Ioi (a + 1) ×ˢ Icc 0 1) (w : V) :
      c * ‖w‖ ^ 2 ≤ ω w (J z.2 (u z) w) := (hcM _ _ (huK z.1 (hsub hz).1 z.2) w).1
  have hJM (z : ℝ × ℝ) (hz : z ∈ Ioi (a + 1) ×ˢ Icc 0 1) (w : V) :
      ‖J z.2 (u z) w‖ ≤ M * ‖w‖ := (hcM _ _ (huK z.1 (hsub hz).1 z.2) w).2
  have hu₁ : ContDiffOn ℝ 2 u (Ioi (a + 1) ×ˢ univ) :=
    (hu.of_le (by norm_num)).mono (prod_mono (Ioi_subset_Ioi (by linarith)) le_rfl)
  have hE₁ := ne_top_of_le_ne_top hE (lintegral_mono_set hsub)
  -- Beyond `a + 1` the derivative of `u` is bounded, since the structure is cylindrical.
  obtain ⟨L, hL⟩ := exists_forall_norm_fderiv_le_of_floer hH hHper hW hJ hJper hK hKW hJt hu hper
    huK hfloer hE (lt_add_one a)
  -- The loops converge to a single orbit, since the orbits in `K` are isolated.
  obtain ⟨x, hxper, hx, hux⟩ := exists_periodic_hasDerivAt_tendstoUniformly_atTop (a := a + 1)
    (hu₁.of_le (by norm_num)) (fun s hs ↦ hper s (by linarith)) hK
    (fun s hs ↦ huK s (by linarith))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0)
      (by simpa using hH.of_le (by norm_num))).continuous
    (fun w t ↦ by simp only [hHper t])
    (lintegral_norm_sq_sliceDefect_ne_top (measurableSet_Ioi.prod measurableSet_Icc) hc hJc hJM
      (fun z hz ↦ hfloer z (hsub hz)) hE₁)
    (fun z hz ↦ hL z (mem_Ioi.1 hz.1).le) fun x hxper hx hxK ↦ by
      obtain ⟨ε, hε, h⟩ := hiso x hxper hx hxK
      exact ⟨ε, hε, fun y hyper hy _ hyx ↦ h y hyper hy (hyx 0)⟩
  -- The limit orbit lies in `K`, so it is nondegenerate.
  have hdy := hnd x hxper hx fun t ↦ hK.isClosed.mem_of_tendsto (hux.tendsto_at t)
    ((eventually_gt_atTop (a + 1)).mono fun s hs ↦ huK s (by linarith) t)
  -- The loops and the derivative converge exponentially, at possibly different rates.
  obtain ⟨κ₀, hκ₀, C₀, h₀⟩ := exists_pos_eventually_norm_sub_le_exp (a := a + 1)
    (J := fun z ↦ J z.2 (u z)) (L := L) (hH.of_le (by norm_num)) hu₁
    (fun s hs ↦ hper s (by linarith)) hc hJc hJM (fun z hz ↦ hfloer z (hsub hz)) hE₁
    (fun z hz ↦ ((fderiv ℝ u z).unit_le_opNorm _ (by simp)).trans (hL z (mem_Ioi.1 hz.1).le))
    hxper hx hdy hux
  obtain ⟨κ₁, hκ₁, C₁, h₁⟩ := exists_pos_eventually_norm_fderiv_sub_smulRight_le_exp hH hHper hW
    hJ hJper hK hKW hJt hu hper huK hfloer hE hxper hx hdy hux
  -- Both bounds hold with one rate and one constant, so their sum is bounded by twice it.
  obtain ⟨κ, hκ, C, h⟩ := exists_pos_eventually_forall_le_mul_exp (ι := Bool)
    (f := fun b s t ↦ bif b then ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖
      else ‖u (s, t) - x t‖)
    (Bool.forall_bool.2 ⟨⟨κ₀, hκ₀, C₀, h₀⟩, ⟨κ₁, hκ₁, C₁, h₁⟩⟩)
  refine ⟨x, hxper, hx, κ, hκ, C + C, h.mono fun s hs t ↦ ?_⟩
  rw [add_mul]
  exact add_le_add (hs false t) (hs true t)

end TauCeti.SymplecticForm
