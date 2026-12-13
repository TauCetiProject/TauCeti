/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Energy
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# The energy of the pair of pants capped at `1` in terms of Hamiltonian actions

Plumbing the negative PSS plane with Hamiltonian `H_1` into the input end at `1` of the pair of
pants `ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the
capping datum `K = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_1) H 1 L` on the capped plane
`ℂ ∖ {0}`. Pulling `K` back along the end lift `φ_0` of the end at `0` puts it on the standard
cylinder `ℝ × ℝ/ℤ`, with components `TauCeti.Floer.cappedCylinderComponent H L v`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`). This file proves the curvature
bound, the energy identity in terms of Hamiltonian actions, the action bounds and the uniform
energy bounds on the cylinder and on compact windows of the capped plane, for a symplectic vector
space target `(V, ω)`. The manifold counterpart is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Energy`.

For bounds `|H_r| ≤ B_r` and neck length `L > 4`, the integrated curvature `∫ |R_K(u)|` over one
period `ℝ × [t₀, t₀ + 1)` of the cylinder is at most `B_1 + (B_0 + B_1 + B_∞)` along every map `u`,
uniformly in `L`
(`TauCeti.SymplecticForm.lintegral_enorm_hamiltonianCurvature_cappedCylinderComponent_le`), deduced
from the manifold bound via `TauCeti.SymplecticForm.constSmooth`. For a `C²` map `u` with
`u(s, 1) = u(s, 0)`, and `a ≤ -3`, `2 ≤ b`, the Floer energy over `[a, b] × [0, 1]` is

`∫ E = A_{H_0}(u(b, ·)) - A_{H_∞}(u(a, ·)) - ∫ R_K(u)`

(`TauCeti.SymplecticForm.integral_floerEnergyDensity_cappedCylinderComponent`), within
`B_1 + (B_0 + B_1 + B_∞)` of the change of action
(`TauCeti.SymplecticForm.abs_integral_floerEnergyDensity_cappedCylinderComponent_sub_le`). For a
Floer solution with tame almost complex structures the energy is nonnegative, so the action of the
output loop is at most the action of the input loop plus this constant
(`TauCeti.SymplecticForm.hamiltonianAction_le_add_add_sum_of_cappedCylinderComponent`), and the
same holds for the limiting actions at the two ends
(`TauCeti.SymplecticForm.le_add_add_sum_of_tendsto_hamiltonianAction_cappedCylinderComponent`).
This is the action filtration shift of the capping family, the same at every neck length.
Letting the rectangle grow, the energy over every rectangle is at most `a₀ - a_∞ + B_1 + (B_0 +
B_1 + B_∞)` for the limiting actions `a₀` and `a_∞` of the loops at the two ends
(`TauCeti.SymplecticForm.setIntegral_floerEnergyDensity_cappedCylinderComponent_le`), hence so is
the energy over one period `ℝ × [0, 1]` of the cylinder
(`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_cappedCylinderComponent_le`); for `u` of
period one in `t` the energy over `N` periods is at most `N` times this bound
(`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_cappedCylinderComponent_le`). This is the
energy bound for compactness of the family on the cylinder.

On the capped plane `ℂ ∖ {0}` itself the end chart `φ_0` is holomorphic, so a solution `u` on the
capped plane gives the solution `u ∘ φ_0` on the cylinder
(`SymplecticForm.isComplexLinearMap_perturbedFDeriv_cappedCylinderComponent_comp_endChart`) with
the same energy over corresponding regions
(`SymplecticForm.integral_floerEnergyDensity_image_endChart_zero_plumbedPerturbation`). A compact
subset `D` of the capped plane lies in the image of a finite band of the cylinder, so the energy of
`u` over `D` is at most `a₀ - a_∞ + B_1 + (B_0 + B_1 + B_∞)`, whatever the neck length
(`TauCeti.SymplecticForm.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le`). This
is the energy bound for compactness of the capping family. There the energy density is continuous
(`TauCeti.SymplecticForm.continuousOn_floerEnergyDensity_plumbedPerturbation_single_inf`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity of Hamiltonian perturbations.
-/

public noncomputable section

open Set Real Manifold Topology Function MeasureTheory Filter
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Hb : Puncture → ℝ → V → ℝ} {L : ℝ} {Bb : Puncture → ℝ}

/-- The capped datum at `1` is differentiable in the target point at every point of the image of
the end chart of `0`. -/
private theorem differentiableAt_plumbedPerturbation_endChart_zero
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    (v : ℂ) (ζ : ℝ × ℝ) (x : V) :
    DifferentiableAt ℝ (fun x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
      (Complex.equivRealProdCLM.symm (endChart zero ζ)) x v) x :=
  ((contDiffAt_uncurry_plumbedPerturbation_single_inf (by simp) hHb hHbs hL
    (eq_endCenter_one_or_of_ne_zero (equivRealProdCLM_symm_endChart_zero_ne_zero ζ)) x
    v).differentiableAt one_ne_zero).comp x
    (differentiableAt_const _ |>.prodMk differentiableAt_id)

variable [FiniteDimensional ℝ V]

/-- **The integrated curvature of the capped cylinder is bounded uniformly in the neck length.**
For period-one `C¹` Hamiltonians with `|Hb r| ≤ Bb r` and neck length `L > 4`, along every map `u`
the integral of `|R_K(z, u(z))|` over one period `ℝ × [t₀, t₀ + 1)` of the cylinder is at most
`Bb 1 + ∑ r, Bb r`. -/
theorem lintegral_enorm_hamiltonianCurvature_cappedCylinderComponent_le (ω : SymplecticForm V)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) (t₀ : ℝ) (u : ℝ × ℝ → V) :
    ∫⁻ z in univ ×ˢ Ico t₀ (t₀ + 1), ‖ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) z (u z)‖ₑ ≤
      ENNReal.ofReal (Bb one) + ∑ r, ENNReal.ofReal (Bb r) := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_cappedCylinderComponent_le hHb
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hL hBb t₀ u

/-- **The energy identity of the capped cylinder.** Let `Hb` be period-one `C¹` Hamiltonians and
`L > 4`, and let `u` be `C²` on an open neighbourhood `U` of `[a, b] × [0, 1]`, with
`u(s, 1) = u(s, 0)` for `s ∈ [a, b]`. If `a ≤ -3` and `2 ≤ b`, then the Floer energy of `u` over
the rectangle for the capped datum on the cylinder is the action of the input loop at `s = b` for
`Hb 0`, minus the action of the output loop at `s = a` for `Hb ∞`, minus the integrated
curvature:

`∫ E = A_{H_0}(u(b, ·)) - A_{H_∞}(u(a, ·)) - ∫ R_K(u)`. -/
theorem integral_floerEnergyDensity_cappedCylinderComponent (ω : SymplecticForm V)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u U) {a b : ℝ}
    (ha : a ≤ -3) (hb : 2 ≤ b) (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z =
      ω.hamiltonianAction (Hb zero) (fun t ↦ u (b, t)) -
        ω.hamiltonianAction (Hb inf) (fun t ↦ u (a, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, ω.hamiltonianCurvature (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) z (u z) :=
  ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub_sub_integral_hamiltonianCurvature hU hu
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1).contDiffOn
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I).contDiffOn (by linarith) hRU
    hper (fun s _ ↦ by simpa using periodic_cappedCylinderComponent Hb L 1 s 0)
    (fun t _ ↦ funext fun x ↦ by
      rw [cappedCylinderComponent_of_le_neg_three (hHb inf) (by linarith) ha]
      simp)
    (fun t _ ↦ funext fun x ↦ by
      rw [cappedCylinderComponent_of_two_le (hHb zero) (by linarith) hb]
      simp)

/-- **The energy bound of the capped cylinder.** Under the hypotheses of
`TauCeti.SymplecticForm.integral_floerEnergyDensity_cappedCylinderComponent`, if `|Hb r| ≤ Bb r`,
then the Floer energy over `[a, b] × [0, 1]` differs from the change of action
`A_{H_0}(u(b, ·)) - A_{H_∞}(u(a, ·))` by at most `Bb 1 + ∑ r, Bb r`, uniformly in the neck length
and in `a` and `b`. -/
theorem abs_integral_floerEnergyDensity_cappedCylinderComponent_sub_le (ω : SymplecticForm V)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u U) {a b : ℝ} (ha : a ≤ -3) (hb : 2 ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) :
    |(∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z) -
      (ω.hamiltonianAction (Hb zero) (fun t ↦ u (b, t)) -
        ω.hamiltonianAction (Hb inf) (fun t ↦ u (a, t)))| ≤ Bb one + ∑ r, Bb r := by
  have hsub (x y : ℝ) : x - y - x = -y := by ring
  rw [integral_floerEnergyDensity_cappedCylinderComponent ω hHb hHbs hL hU hu ha hb hRU hper,
    hsub, abs_neg]
  simpa using ω.constSmooth.abs_setIntegral_hamiltonianCurvature_cappedCylinderComponent_le hHb
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hL hBb u
    (s := Icc a b ×ˢ Icc 0 1) (prod_mono (subset_univ _) subset_rfl)

/-- **The action bound of the capped cylinder.** Under the hypotheses of
`TauCeti.SymplecticForm.abs_integral_floerEnergyDensity_cappedCylinderComponent_sub_le`, if `u`
solves the Floer equation on the rectangle for almost complex structures tamed by `ω`, then the
action of the output loop at `s = a` is at most the action of the input loop at `s = b` plus
`Bb 1 + ∑ r, Bb r`. -/
theorem hamiltonianAction_le_add_add_sum_of_cappedCylinderComponent (ω : SymplecticForm V)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u U) {a b : ℝ} (ha : a ≤ -3) (hb : 2 ≤ b)
    (hRU : Icc a b ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s ∈ Icc a b, u (s, 1) = u (s, 0))
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.hamiltonianAction (Hb inf) (fun t ↦ u (a, t)) ≤
      ω.hamiltonianAction (Hb zero) (fun t ↦ u (b, t)) + Bb one + ∑ r, Bb r := by
  have hE := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ ω.floerEnergyDensity_nonneg (hJ z hz) (hfloer z hz)
  have h := (abs_le.1 (abs_integral_floerEnergyDensity_cappedCylinderComponent_sub_le ω hHb hHbs
    hL hBb hU hu ha hb hRU hper)).2
  linarith

/-- **The action bound of the capped cylinder at its ends.** Let `u` be `C²` on an open
neighbourhood `U` of `ℝ × [0, 1]`, with `u(s, 1) = u(s, 0)`, solving the Floer equation there for
the capped datum on the cylinder and almost complex structures tamed by `ω`. If the actions of the
loops `t ↦ u(s, t)` for `Hb ∞` tend to `a_∞` as `s → -∞` and those for `Hb 0` tend to `a_0` as
`s → ∞`, then `a_∞ ≤ a_0 + Bb 1 + ∑ r, Bb r`. -/
theorem le_add_add_sum_of_tendsto_hamiltonianAction_cappedCylinderComponent
    (ω : SymplecticForm V) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L) (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u U)
    (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s, u (s, 1) = u (s, 0))
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a₀ a_inf : ℝ}
    (hinf : Tendsto (fun s ↦ ω.hamiltonianAction (Hb inf) (fun t ↦ u (s, t))) atBot (𝓝 a_inf))
    (h₀ : Tendsto (fun s ↦ ω.hamiltonianAction (Hb zero) (fun t ↦ u (s, t))) atTop (𝓝 a₀)) :
    a_inf ≤ a₀ + Bb one + ∑ r, Bb r := by
  have hsub {a b : ℝ} : Icc a b ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  -- Compare the output loop at `s = -R` with the input loop at `s = R`, for `R ≥ 3`.
  have hbound : ∀ᶠ R in atTop, ω.hamiltonianAction (Hb inf) (fun t ↦ u (-R, t)) ≤
      ω.hamiltonianAction (Hb zero) (fun t ↦ u (R, t)) + Bb one + ∑ r, Bb r :=
    eventually_atTop.2 ⟨3, fun R hR ↦ hamiltonianAction_le_add_add_sum_of_cappedCylinderComponent
      ω hHb hHbs hL hBb hU hu (by linarith) (by linarith) (hsub.trans hRU) (fun s _ ↦ hper s)
      (fun z hz ↦ hJ z (hsub hz)) fun z hz ↦ hfloer z (hsub hz)⟩
  exact le_of_tendsto_of_tendsto (hinf.comp tendsto_neg_atTop_atBot)
    ((h₀.add_const _).add_const _) hbound

/-- **The energy of the capped cylinder over finite rectangles.** Let `Hb` be period-one `C¹`
Hamiltonians with `|Hb r| ≤ Bb r` and `L > 4`, and let `u` be `C²` on an open neighbourhood `U` of
`ℝ × [0, 1]`, with `u(s, 1) = u(s, 0)`, solving the Floer equation there for the capped datum on the
cylinder and almost complex structures tamed by `ω`. If the actions of the loops `t ↦ u(s, t)` for
`Hb 0` tend to `a₀` as `s → ∞` and those for `Hb ∞` tend to `a_∞` as `s → -∞`, then the Floer
energy of `u` over every rectangle `[a, b] × [0, 1]` is at most `a₀ - a_∞ + Bb 1 + ∑ r, Bb r`,
whatever the neck length. -/
theorem setIntegral_floerEnergyDensity_cappedCylinderComponent_le (ω : SymplecticForm V)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s, u (s, 1) = u (s, 0))
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a₀ a_inf : ℝ}
    (h₀ : Tendsto (fun s ↦ ω.hamiltonianAction (Hb zero) (fun t ↦ u (s, t))) atTop (𝓝 a₀))
    (hinf : Tendsto (fun s ↦ ω.hamiltonianAction (Hb inf) (fun t ↦ u (s, t))) atBot (𝓝 a_inf))
    (a b : ℝ) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) u z ≤ a₀ - a_inf + Bb one + ∑ r, Bb r := by
  have hsub {a b : ℝ} : Icc a b ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  have hEc : ContinuousOn (ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u) U :=
    ω.continuousOn_floerEnergyDensity hU (hu.of_le one_le_two)
      (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1).contDiffOn
      (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I).contDiffOn
  -- Over a longer rectangle `[-n, n] × [0, 1]` the energy is within `Bb 1 + ∑ r, Bb r` of the
  -- change of action; let `n → ∞`.
  have hlim : Tendsto (fun n : ℝ ↦ ω.hamiltonianAction (Hb zero) (fun t ↦ u (n, t)) -
      ω.hamiltonianAction (Hb inf) (fun t ↦ u (-n, t)) + Bb one + ∑ r, Bb r) atTop
      (𝓝 (a₀ - a_inf + Bb one + ∑ r, Bb r)) :=
    ((h₀.sub (hinf.comp tendsto_neg_atTop_atBot)).add_const _).add_const _
  refine ge_of_tendsto hlim ((eventually_ge_atTop (max (max (-a) b) 3)).mono fun n hn ↦ ?_)
  have hn₃ : 3 ≤ n := (le_max_right _ _).trans hn
  have hab := (le_max_left _ _).trans hn
  have hn' : Icc a b ×ˢ Icc (0 : ℝ) 1 ⊆ Icc (-n) n ×ˢ Icc 0 1 :=
    prod_mono (Icc_subset_Icc (by linarith [le_max_left (-a) b])
      (by linarith [le_max_right (-a) b])) subset_rfl
  refine (ω.setIntegral_floerEnergyDensity_mono_set hn' (measurableSet_Icc.prod measurableSet_Icc)
    ((hEc.mono (hsub.trans hRU)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (fun z hz ↦ hJ z (hsub hz)) fun z hz ↦ hfloer z (hsub hz)).trans ?_
  linarith [(abs_le.1 (abs_integral_floerEnergyDensity_cappedCylinderComponent_sub_le ω hHb hHbs
    hL hBb hU hu (a := -n) (b := n) (by linarith) (by linarith) (hsub.trans hRU)
    fun s _ ↦ hper s)).2]

/-- **The energy of the capped cylinder.** Under the hypotheses of
`TauCeti.SymplecticForm.setIntegral_floerEnergyDensity_cappedCylinderComponent_le`, the Floer energy
of `u` over the strip `ℝ × [0, 1]`, one period of the cylinder, is at most
`a₀ - a_∞ + Bb 1 + ∑ r, Bb r`, whatever the neck length `L > 4`. -/
theorem lintegral_floerEnergyDensity_cappedCylinderComponent_le (ω : SymplecticForm V)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u U) (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U)
    (hper : ∀ s, u (s, 1) = u (s, 0))
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a₀ a_inf : ℝ}
    (h₀ : Tendsto (fun s ↦ ω.hamiltonianAction (Hb zero) (fun t ↦ u (s, t))) atTop (𝓝 a₀))
    (hinf : Tendsto (fun s ↦ ω.hamiltonianAction (Hb inf) (fun t ↦ u (s, t))) atBot (𝓝 a_inf)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity
        (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I) u z) ≤
      ENNReal.ofReal (a₀ - a_inf + Bb one + ∑ r, Bb r) := by
  have hsub {a b : ℝ} : Icc a b ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  have hE := ω.continuousOn_floerEnergyDensity hU (hu.of_le one_le_two)
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1).contDiffOn
    (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I).contDiffOn
  -- The strip is exhausted by the rectangles `[-n, n] × [0, 1]`, each of energy at most the bound.
  refine le_of_tendsto' (tendsto_setLIntegral_Icc_neg_prod volume (Icc (0 : ℝ) 1) _) fun n ↦ ?_
  have hm : MeasurableSet (Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hE.mono (hsub.trans hRU)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (ae_restrict_of_forall_mem hm fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJ z (hsub hz)) (hfloer z (hsub hz)))]
  exact ENNReal.ofReal_le_ofReal (setIntegral_floerEnergyDensity_cappedCylinderComponent_le ω hHb
    hHbs hL hBb hU hu hRU hper hJ hfloer h₀ hinf (-n) n)

/-- **The energy of the capped cylinder over several periods.** Under the hypotheses of
`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_cappedCylinderComponent_le`, if `u` has period
one in `t`, then its Floer energy over a set `Ω` lying in the `N` periods `ℝ × [m, m + N)` of the
cylinder is at most `N (a₀ - a_∞ + Bb 1 + ∑ r, Bb r)`, whatever the neck length `L > 4`. -/
theorem setLIntegral_floerEnergyDensity_cappedCylinderComponent_le
    (ω : SymplecticForm V) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L) (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u U)
    (hRU : (univ : Set ℝ) ×ˢ Icc 0 1 ⊆ U) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    {J : ℝ × ℝ → AlmostComplexStructure V} (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, ω.Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (cappedCylinderComponent Hb L 1)
          (cappedCylinderComponent Hb L Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a₀ a_inf : ℝ}
    (h₀ : Tendsto (fun s ↦ ω.hamiltonianAction (Hb zero) (fun t ↦ u (s, t))) atTop (𝓝 a₀))
    (hinf : Tendsto (fun s ↦ ω.hamiltonianAction (Hb inf) (fun t ↦ u (s, t))) atBot (𝓝 a_inf))
    {Ω : Set (ℝ × ℝ)} {m : ℤ} {N : ℕ} (hΩ : Ω ⊆ (univ : Set ℝ) ×ˢ Ico (m : ℝ) (m + N)) :
    ∫⁻ z in Ω, ENNReal.ofReal (ω.floerEnergyDensity
        (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I) u z) ≤
      ENNReal.ofReal (N * (a₀ - a_inf + Bb one + ∑ r, Bb r)) := by
  -- The datum and the map, hence the energy density, have period one in `t`.
  have hK (v : ℂ) : Periodic (cappedCylinderComponent Hb L v) ((0 : ℝ), (1 : ℝ)) :=
    fun ⟨s, t⟩ ↦ by simpa using periodic_cappedCylinderComponent Hb L v s t
  have hE := ω.periodic_floerEnergyDensity (hK 1) (hK Complex.I) fun ⟨s, t⟩ ↦ by
    simpa using hper s t
  calc _ ≤ ∫⁻ z in (univ : Set ℝ) ×ˢ Ico (m : ℝ) (m + N), ENNReal.ofReal (ω.floerEnergyDensity
        (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I) u z) :=
        lintegral_mono_set hΩ
    _ = N * ∫⁻ z in (univ : Set ℝ) ×ˢ Ico 0 1, ENNReal.ofReal (ω.floerEnergyDensity
        (cappedCylinderComponent Hb L 1) (cappedCylinderComponent Hb L Complex.I) u z) :=
        (hE.comp ENNReal.ofReal).setLIntegral_prod_Ico_intCast_add_natCast MeasurableSet.univ m N
    _ ≤ N * ENNReal.ofReal (a₀ - a_inf + Bb one + ∑ r, Bb r) := by
        gcongr
        exact (lintegral_mono_set (Set.prod_mono le_rfl Ico_subset_Icc_self)).trans
          (lintegral_floerEnergyDensity_cappedCylinderComponent_le ω hHb hHbs hL hBb hU hu hRU
            (fun s ↦ by simpa using hper s 0) hJ hfloer h₀ hinf)
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-- **The energy of the capping family in the coordinates of the end at `0`.** For period-one `C¹`
Hamiltonians `Hb` and `L > 4`, and a map `u` differentiable at the points of the image under the end
chart of `0` of a measurable set `s` in a band `ℝ × [t₀, t₀ + 1)`, the Floer energy of `u` over this
image for the datum obtained by plumbing the negative plane with Hamiltonian `Hb 1` into the input
end at `1` of the pair of pants with Hamiltonians `Hb` is the Floer energy of `u ∘ φ_0` over `s` for
the capped datum on the cylinder. -/
theorem integral_floerEnergyDensity_image_endChart_zero_plumbedPerturbation (ω : SymplecticForm V)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {t₀ : ℝ} (hst : s ⊆ univ ×ˢ Ico t₀ (t₀ + 1))
    {u : ℝ × ℝ → V} (hu : ∀ ζ ∈ s, DifferentiableAt ℝ u (endChart zero ζ)) :
    ∫ z in endChart zero '' s, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ ζ in s, ω.floerEnergyDensity (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) (u ∘ endChart zero) ζ := by
  rw [ω.integral_floerEnergyDensity_image hs ((injOn_endChart_univ_prod_Ico zero t₀).mono hst)
      (fun ζ _ ↦ (contDiff_endChart zero 1).differentiable one_ne_zero ζ)
      (fun ζ _ ↦ det_fderiv_endChart_nonneg zero ζ) hu
      (fun ζ _ ↦ differentiableAt_plumbedPerturbation_endChart_zero hHb hHbs hL 1 ζ _)
      (fun ζ _ ↦ differentiableAt_plumbedPerturbation_endChart_zero hHb hHbs hL Complex.I ζ _),
    perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineReal,
    perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineImag]

/-- **The capping family on the cylinder.** For period-one `C¹` Hamiltonians `Hb` and `L > 4`, if
`u` is differentiable at `φ_0(ζ)` and solves the Floer equation there for an almost complex
structure `J` and the datum obtained by plumbing the negative plane with Hamiltonian `Hb 1` into
the input end at `1` of the pair of pants with Hamiltonians `Hb`, then `u ∘ φ_0` solves the Floer
equation at `ζ` for `J` and the capped datum on the cylinder: the end chart `φ_0` of `0` is
holomorphic. -/
theorem isComplexLinearMap_perturbedFDeriv_cappedCylinderComponent_comp_endChart
    (ω : SymplecticForm V) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L) {u : ℝ × ℝ → V}
    {J : AlmostComplexStructure V} {ζ : ℝ × ℝ} (hu : DifferentiableAt ℝ u (endChart zero ζ))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (ω.perturbedFDeriv
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u (endChart zero ζ) :
        ℝ × ℝ →ₗ[ℝ] V)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedFDeriv (cappedCylinderComponent Hb L 1)
        (cappedCylinderComponent Hb L Complex.I) (u ∘ endChart zero) ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  rw [← perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineReal,
    ← perturbationPullback_endChart_zero_plumbedPerturbation_stdComplexLineImag]
  exact ω.isComplexLinearMap_perturbedFDeriv_perturbationPullback
    ((contDiff_endChart zero 1).differentiable one_ne_zero ζ) hu
    (differentiableAt_plumbedPerturbation_endChart_zero hHb hHbs hL 1 ζ _)
    (differentiableAt_plumbedPerturbation_endChart_zero hHb hHbs hL Complex.I ζ _)
    (isComplexLinearMap_fderiv_endChart zero ζ) hfloer

/-- **The energy density of the capping family is continuous on the capped plane.** For
period-one `C¹` Hamiltonians `Hb`, neck length `L > 4` and a `C¹` map `u` on the capped plane
`ℂ ∖ {0}`, in real coordinates, the Floer energy density of `u` for the datum obtained by plumbing
the negative plane with Hamiltonian `Hb 1` into the input end at `1` of the pair of pants with
Hamiltonians `Hb` is continuous on the capped plane. -/
theorem continuousOn_floerEnergyDensity_plumbedPerturbation_single_inf (ω : SymplecticForm V)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u {z | Complex.equivRealProdCLM.symm z ≠ 0}) :
    ContinuousOn (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      {z | Complex.equivRealProdCLM.symm z ≠ 0} := by
  have hK (v : ℂ) : ContDiffOn ℝ 1 (uncurry fun z x ↦ plumbedPerturbation
      (Pi.single inf (Hb one)) Hb one L (Complex.equivRealProdCLM.symm z) x v)
      ({z | Complex.equivRealProdCLM.symm z ≠ 0} ×ˢ univ) := by
    rintro ⟨z, x⟩ ⟨hz, -⟩
    exact (contDiffAt_uncurry_plumbedPerturbation_single_inf (by simp) hHb hHbs hL
      (eq_endCenter_one_or_of_ne_zero hz) x v).contDiffWithinAt
  exact ω.continuousOn_floerEnergyDensity
    (isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const) hu (hK 1)
    (hK Complex.I)

/-- **The energy of the capping family on compact windows of the capped plane.** Let `Hb` be
period-one `C¹` Hamiltonians with `|Hb r| ≤ Bb r` and `L > 4`. Let `u` be a `C²` map on the
capped plane `ℂ ∖ {0}`, in real coordinates, solving the Floer equation there for almost complex
structures `J z` tamed by `ω` and the datum obtained by plumbing the negative plane with
Hamiltonian `Hb 1` into the input end at `1` of the pair of pants with Hamiltonians `Hb`, along a
neck of length `L`. Read `u` in the coordinates `(s, t)` of the end at `0`, which cover the capped
plane. If the actions for `Hb 0` of its loops `t ↦ u(s, t)` tend to `a₀` as `s → ∞`, and their
actions for `Hb ∞` tend to `a_∞` as `s → -∞`, then the Floer energy of `u` over every compact
subset `D` of the capped plane is at most `a₀ - a_∞ + Bb 1 + ∑ r, Bb r`, whatever the neck
length. -/
theorem setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le (ω : SymplecticForm V)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hL : 4 < L)
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u {z | Complex.equivRealProdCLM.symm z ≠ 0})
    {J : ℝ × ℝ → AlmostComplexStructure V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 0 → ω.Tames (J z))
    (hfloer : ∀ z, Complex.equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedFDeriv
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a₀ a_inf : ℝ}
    (h₀ : Tendsto (fun s ↦ ω.hamiltonianAction (Hb zero) (fun t ↦ u (endChart zero (s, t))))
      atTop (𝓝 a₀))
    (hinf : Tendsto (fun s ↦ ω.hamiltonianAction (Hb inf) (fun t ↦ u (endChart zero (s, t))))
      atBot (𝓝 a_inf))
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDS : ∀ z ∈ D, Complex.equivRealProdCLM.symm z ≠ 0) :
    ∫ z in D, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      a₀ - a_inf + Bb one + ∑ r, Bb r := by
  set S : Set (ℝ × ℝ) := {z | Complex.equivRealProdCLM.symm z ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const
  -- The end chart of `0` maps the cylinder into the capped plane.
  have hφS (ζ : ℝ × ℝ) : endChart zero ζ ∈ S := equivRealProdCLM_symm_endChart_zero_ne_zero ζ
  have hud (ζ : ℝ × ℝ) : DifferentiableAt ℝ u (endChart zero ζ) :=
    (hu.contDiffAt (hS.mem_nhds (hφS ζ))).differentiableAt (by norm_num)
  have hfl (ζ : ℝ × ℝ) := ω.isComplexLinearMap_perturbedFDeriv_cappedCylinderComponent_comp_endChart
    hHb hHbs hL (hud ζ) (hfloer _ (hφS ζ))
  have hw := hu.comp_contDiff (contDiff_endChart zero 2) hφS
  -- The window `D` lies in the image of a band `[-N, N] × [0, 1)` of the cylinder, whose image is
  -- compact: closing the band does not change it.
  obtain ⟨N, hDR⟩ := exists_subset_image_endChart_Icc_prod_Ico (q := zero) hD fun z hz ↦ by
    rw [endCenter_zero]
    exact hDS z hz
  have hcpt : IsCompact (endChart zero '' (Icc (-N) N ×ˢ Ico 0 1)) :=
    image_endChart_prod_Icc_zero_one zero _ ▸
      (isCompact_Icc.prod isCompact_Icc).image (contDiff_endChart zero 0).continuous
  have hR : Icc (-N) N ×ˢ Ico (0 : ℝ) 1 ⊆ Icc (-N) N ×ˢ Icc 0 1 :=
    prod_mono subset_rfl Ico_subset_Icc_self
  -- The energy over `D` is at most the energy over the image of the band, which is the energy of
  -- the capped cylinder over the band, at most its energy over `[-N, N] × [0, 1]`.
  have hRS : endChart zero '' (Icc (-N) N ×ˢ Ico 0 1) ⊆ S := image_subset_iff.2 fun ζ _ ↦ hφS ζ
  refine (ω.setIntegral_floerEnergyDensity_mono_set hDR hcpt.isClosed.measurableSet
    (((ω.continuousOn_floerEnergyDensity_plumbedPerturbation_single_inf hHb hHbs hL
      (hu.of_le one_le_two)).mono hRS).integrableOn_compact hcpt)
    (fun z hz ↦ hJ z (hRS hz)) fun z hz ↦ hfloer z (hRS hz)).trans ?_
  rw [ω.integral_floerEnergyDensity_image_endChart_zero_plumbedPerturbation hHb hHbs hL
    (measurableSet_Icc.prod measurableSet_Ico) (t₀ := 0)
    (prod_mono (subset_univ _) (by rw [zero_add])) fun ζ _ ↦ hud ζ]
  refine (ω.setIntegral_floerEnergyDensity_mono_set hR (measurableSet_Icc.prod measurableSet_Icc)
    (((ω.continuousOn_floerEnergyDensity isOpen_univ (hw.of_le one_le_two).contDiffOn
      (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL 1).contDiffOn
      (contDiff_uncurry_cappedCylinderComponent hHb hHbs hL Complex.I).contDiffOn).mono
        (subset_univ _)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (fun ζ _ ↦ hJ _ (hφS ζ)) fun ζ _ ↦ hfl ζ).trans ?_
  exact setIntegral_floerEnergyDensity_cappedCylinderComponent_le ω hHb hHbs hL hBb isOpen_univ
    hw.contDiffOn (subset_univ _) (fun s ↦ by simpa using congrArg u (endChart_add_one zero s 0))
    (fun ζ _ ↦ hJ _ (hφS ζ)) (fun ζ _ ↦ hfl ζ) h₀ hinf (-N) N

end TauCeti.SymplecticForm
