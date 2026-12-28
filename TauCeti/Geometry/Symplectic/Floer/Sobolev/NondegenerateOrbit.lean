/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The stationary cylinder over a nondegenerate orbit as a Floer cylinder

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`), let `y` be a nondegenerate one-periodic orbit of
a period-one Hamiltonian `H`, and let `J_t` be a period-one family of almost complex structures
compatible with `ω` along `y`. This file collects, in the namespace `TauCeti.SymplecticForm`, the
three facts about the stationary cylinder `v(s, t) = y(t)` that make it the trivial piece of a
gluing construction, stated together as
`floerOperator_comp_snd_eq_zero_and_exists_forall_norm_floerJetCoeff_comp_snd_le_and_isInvertible`:
it solves the Floer equation of the cylinder datum `(J_t, 0, H_t)`, the coefficient field of its
linearized operator is bounded, and the realization `W^{1,2} → L²` of that operator
(`TauCeti.SymplecticForm.floerSobolevOperator 2`) is invertible, hence Fredholm of index `0`.

Gluing `v` into an end of a map whose end converges to `y` therefore does not change the index of
the linearized operator, and turns the end into the orbit `y` beyond the neck. This is how ends
converging to nondegenerate orbits are closed up, for the pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.EndStructure`) and for spheres with
moving input ends
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.Exp`).

The ends that are closed up this way are those converging to the stationary cylinder in `C¹` at
an exponential rate (`TauCeti.SymplecticForm.ConvergesExpAlong`, in
`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Along`).
-/

public section

noncomputable section

open Function
open scoped Manifold NNReal

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

/-- **The stationary cylinder over a nondegenerate orbit.** For a solution `y` of
`y' = X_{H_t}(y)` through a nondegenerate fixed point `y(0)` of the time-one map, that is, a
nondegenerate one-periodic orbit of a period-one, jointly `C³` Hamiltonian `H` with globally
Lipschitz suspended vector field,
and a period-one family of structures `J_t`, compatible with `ω = Im ⟪·, ·⟫` and `C²` along `y`, the
stationary cylinder `v(s, t) = y(t)` solves the Floer equation of the cylinder datum
`(J_t, 0, H_t)`, the coefficient field of its linearized operator is bounded, and the realization
`W^{1,2} → L²` of that operator (`floerSobolevOperator 2`) is invertible. -/
theorem
    floerOperator_comp_snd_eq_zero_and_exists_forall_norm_floerJetCoeff_comp_snd_le_and_isInvertible
    {H : ℝ → F → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H)) {Λ : ℝ≥0}
    (hX : LipschitzWith Λ ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H hX 0 1) (y 0))
    {J : ℝ → F → AlmostComplexStructure F} (hJp : Periodic J 1)
    (hJc : ∀ t, (imInnerSymplecticForm F).Compatible (J t (y t)))
    (hJx : ContDiff ℝ 2 fun t ↦ (J t (y t)).toLinearMap.toContinuousLinearMap) :
    (∀ z, (imInnerSymplecticForm F).floerOperator
      (fun p x ↦ (J p.2 x).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) (fun ζ ↦ y ζ.2) z = 0) ∧
    (∃ B, ∀ ζ, ‖(imInnerSymplecticForm F).floerJetCoeff
      (fun p x ↦ (J p.2 x).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) (fun ζ ↦ y ζ.2) ζ‖ ≤ B) ∧
    ((imInnerSymplecticForm F).floerSobolevOperator 2
      (fun p x ↦ (J p.2 x).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) (fun ζ ↦ y ζ.2)).IsInvertible := by
  have hyp : Periodic y 1 :=
    ((imInnerSymplecticForm F).periodic_iff_isFixedPt_timeDependentHamiltonianFlow hH hX hy).2
      hnd.isFixedPt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt
  refine ⟨fun z ↦ ((imInnerSymplecticForm F).floerOperator_eq_zero_iff (fun p x ↦ J p.2 x) _ _ _
    _).2 (((imInnerSymplecticForm F).isComplexLinearMap_perturbedFDeriv_comp_snd_iff
      (hy _).differentiableAt).2 (hy _).deriv), ?_, ?_⟩
  · exact exists_forall_norm_floerJetCoeff_comp_snd_le _ hH hy hyp hJp hJx.continuous
      ((imInnerSymplecticForm F).continuous_fderiv_hamiltonianVectorField_comp
        (hHs.of_le (by norm_num)) hyc)
  · exact isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_compatible
      (imInnerSymplecticForm F) hX hHs hH hy hyp (J := J)
      (J₀ := AlmostComplexStructure.ofComplexModule F)
      imInnerSymplecticForm_apply_ofComplexModule_eq_inner (Φ := ContinuousLinearEquiv.refl ℝ F)
      (fun v ↦ by simp) (fun v w ↦ imInnerSymplecticForm_apply v w) hJc hJx
      (fun t ↦ by simp only [hJp t, hyp t]) le_rfl ENNReal.ofNat_ne_top hnd

end TauCeti.SymplecticForm
