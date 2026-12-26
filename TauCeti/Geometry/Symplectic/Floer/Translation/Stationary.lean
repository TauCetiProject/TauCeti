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
gluing construction
(`floerOperator_eq_zero_and_exists_norm_floerJetCoeff_le_and_isInvertible_floerSobolevOperator`):
it solves the Floer equation of the cylinder datum `(J_t, 0, H_t)`, the coefficient field of its
linearized operator is bounded, and the realization `W^{1,2} → L²` of that operator is invertible,
hence Fredholm of index `0`.

Gluing `v` into an end of a map whose end converges to `y` therefore does not change the index of
the linearized operator, and turns the end into the orbit `y` beyond the neck. This is how ends
converging to nondegenerate orbits are closed up, for the pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.EndStructure`) and for spheres with
moving input ends
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder.Exp`).

The ends that are closed up this way are those converging to the stationary cylinder in `C¹` at
an exponential rate, read in a chart `ψ` of the end (`TauCeti.SymplecticForm.ConvergesExpAlong`,
for any symplectic form `ω`). This only depends on the map far out on the end
(`TauCeti.SymplecticForm.ConvergesExpAlong.congr`), and an end that is an orbit beyond some height
converges (`TauCeti.SymplecticForm.convergesExpAlong_of_eq_orbit`); so once the stationary cylinder
is glued into one end, the glued map still converges on every end.
-/

public section

noncomputable section

open Function Filter Set
open scoped Manifold NNReal Topology

namespace TauCeti.SymplecticForm

/-! ### Exponential convergence to the stationary cylinder -/

section ConvergesExpAlong

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A map `u` converges along the chart `ψ` of an end, to the loop `x` in `C¹` at an exponential
rate, for the end Hamiltonian `G` and the symplectic form `ω`: `‖u(ψ(s, t)) - x(t)‖` and the
distance from `d(u ∘ ψ)(s, t)` to the derivative `(σ, τ) ↦ τ X_{G(t)}(x(t))` of the stationary
cylinder `(s, t) ↦ x(t)` are at most `C e^{-κ s}` for `t ∈ [0, 1]` and all large `s`. -/
@[expose] def ConvergesExpAlong (ω : SymplecticForm V) (ψ : ℝ × ℝ → ℝ × ℝ) (G : ℝ → V → ℝ)
    (x : ℝ → V) (u : ℝ × ℝ → V) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧
    (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ ψ) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s))) ∧
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ ψ) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (G t) (x t))‖ ≤ C * Real.exp (-(κ * s))

/-- **Convergence only depends on the map far out on the end.** If `w' ∘ ψ` agrees with `w ∘ ψ`
near every point `(s, t)` with `s > S`, and `w` converges exponentially along `ψ`, so does `w'`. -/
theorem ConvergesExpAlong.congr {ω : SymplecticForm V} {ψ : ℝ × ℝ → ℝ × ℝ} {G : ℝ → V → ℝ}
    {x : ℝ → V} {w w' : ℝ × ℝ → V} (hw : ω.ConvergesExpAlong ψ G x w) {S : ℝ}
    (heq : ∀ ζ : ℝ × ℝ, S < ζ.1 → w' ∘ ψ =ᶠ[𝓝 ζ] w ∘ ψ) : ω.ConvergesExpAlong ψ G x w' := by
  obtain ⟨C, κ, hκ, h₁, h₂⟩ := hw
  refine ⟨C, κ, hκ, ?_, ?_⟩
  · filter_upwards [h₁, eventually_gt_atTop S] with s hs hsS t ht
    rw [(heq (s, t) hsS).eq_of_nhds]
    exact hs t ht
  · filter_upwards [h₂, eventually_gt_atTop S] with s hs hsS t ht
    rw [(heq (s, t) hsS).fderiv_eq]
    exact hs t ht

/-- **An end that is an orbit converges.** If `w ∘ ψ` is the stationary cylinder over an orbit `x`
of `G` beyond the height `S`, then `w` converges exponentially to `x` along `ψ`. -/
theorem convergesExpAlong_of_eq_orbit {ω : SymplecticForm V} {ψ : ℝ × ℝ → ℝ × ℝ}
    {G : ℝ → V → ℝ} {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    {w : ℝ × ℝ → V} {S : ℝ} (hw : ∀ ζ : ℝ × ℝ, S < ζ.1 → w (ψ ζ) = x ζ.2) :
    ω.ConvergesExpAlong ψ G x w := by
  refine ⟨0, 1, one_pos, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop S] with s hs t _
    rw [Function.comp_apply, hw (s, t) hs]
    simp
  · filter_upwards [eventually_gt_atTop S] with s hs t _
    have heq : w ∘ ψ =ᶠ[𝓝 (s, t)] fun ζ : ℝ × ℝ ↦ x ζ.2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (s, t) ∈ {ζ : ℝ × ℝ | S < ζ.1} from hs)] with ζ hζ using hw ζ hζ
    rw [heq.fderiv_eq, ((hx t).hasFDerivAt_comp_snd (z := (s, t))).fderiv]
    simp

end ConvergesExpAlong

/-! ### The stationary cylinder is a Floer cylinder with invertible linearization -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

/-- **The stationary cylinder over a nondegenerate orbit.** For a nondegenerate one-periodic orbit
`y` of a period-one, jointly `C³` Hamiltonian `H` with globally Lipschitz suspended vector field,
and a period-one family of structures `J_t`, compatible with `ω = Im ⟪·, ·⟫` and `C²` along `y`, the
stationary cylinder `v(s, t) = y(t)` solves the Floer equation of the cylinder datum
`(J_t, 0, H_t)`, the coefficient field of its linearized operator is bounded, and the realization
`W^{1,2} → L²` of that operator is invertible. -/
theorem floerOperator_eq_zero_and_exists_norm_floerJetCoeff_le_and_isInvertible_floerSobolevOperator
    {H : ℝ → F → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H)) {Λ : ℝ≥0}
    (hX : LipschitzWith Λ ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (hyp : Periodic y 1)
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
