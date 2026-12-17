/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.GlobalActionAngle
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Regular
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Global action–angle coordinates of uncoupled harmonic oscillators

Consider finitely many uncoupled harmonic oscillators, the `i`-th of mass `m i > 0` and angular
frequency `ν i > 0`, on the phase space `V × V`, `V = EuclideanSpace ℝ ι`, of positions and
momenta, with the canonical symplectic form `ω = Σ dpᵢ ∧ dqᵢ` and energies
`Eᵢ = pᵢ² / (2 mᵢ) + mᵢ νᵢ² qᵢ² / 2` (`TauCeti.oscillatorEnergies`). Let `B = (0, ∞)^ι` be the
open set of energy values at which every oscillator is excited
(`TauCeti.oscillatorPositiveEnergies`), and `M = E⁻¹(B)` the open set of states over it.

This file shows that the oscillators are the basic example of global action–angle coordinates
in the sense of Duistermaat:

* The energies are a proper map (`TauCeti.isProperMap_oscillatorEnergies`, proved with the
  energies themselves): a state of bounded energies has bounded positions and momenta. Each fibre
  over `c ∈ B` is the image of the whole angle space at the actions `cᵢ / νᵢ` under the
  action–angle parametrization, so it is connected
  (`TauCeti.isConnected_preimage_oscillatorEnergies_singleton`).
* Hence `E : M → B` is a regular Lagrangian torus fibration for the restriction of `ω`
  (`TauCeti.isLagrangianTorusFibration_oscillatorEnergies`), an instance of
  `TauCeti.SmoothTwoForm.IsIntegrableSystem.isLagrangianTorusFibration_restrictPreimage`.
* The action–angle chart `TauCeti.oscillatorActionAngleChart`, restricted to `M`, is an injective
  symplectic local diffeomorphism into the cotangent bundle `T*Tⁿ` of the torus
  `Tⁿ = (ℝ / 2πℤ)^ι` whose actions are `Iᵢ = Eᵢ / νᵢ`
  (`TauCeti.exists_injective_actionAngle_oscillatorEnergies`): global action–angle coordinates of
  this fibration, in the form characterized by Duistermaat's criterion
  (`exists_injective_actionAngle_iff`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`).
* Consequently the period lattice of the fibration at `c` is spanned by the covectors
  `(2π / νⱼ) dEⱼ`, that is, it is `⊕ⱼ (2π / νⱼ) ℤ dEⱼ`
  (`TauCeti.periodLattice_oscillatorEnergies`): flowing along the energy `Eⱼ` for time `2π / νⱼ`
  is the identity on every fibre. This agrees with the stabilizer of the joint flow of the
  energies, `TauCeti.hamiltonianFlowStabilizer_oscillatorEnergies`, now read through the period
  lattice of the fibration.

## Main declarations

* `TauCeti.oscillatorPositiveEnergies`: the open set `(0, ∞)^ι` of energy values.
* `TauCeti.isConnected_preimage_oscillatorEnergies_singleton`: the fibres over `B` are connected.
* `TauCeti.isLagrangianTorusFibration_oscillatorEnergies`: the energies are a regular Lagrangian
  torus fibration over `B`.
* `TauCeti.exists_injective_actionAngle_oscillatorEnergies`: global action–angle coordinates with
  actions `Eᵢ / νᵢ`.
* `TauCeti.periodLattice_oscillatorEnergies`: the period lattice is spanned by the `(2π / νⱼ) dEⱼ`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 1.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 49 and 50.
-/

public section

noncomputable section

open Function Set Real TopologicalSpace
open TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι] {m ν : ι → ℝ}

local notation "𝕍" => EuclideanSpace ℝ ι

local instance oscillatorFibrationTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### The base -/

variable (ι) in
/-- The open set `(0, ∞)^ι` of energy values of uncoupled oscillators at which every oscillator
is excited. -/
def oscillatorPositiveEnergies : Opens (ι → ℝ) where
  carrier := {c | ∀ i, 0 < c i}
  is_open' := by
    simpa only [ofPred_forall] using
      isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- Membership in `oscillatorPositiveEnergies`: every energy is positive. -/
@[simp]
theorem mem_oscillatorPositiveEnergies {c : ι → ℝ} :
    c ∈ oscillatorPositiveEnergies ι ↔ ∀ i, 0 < c i :=
  Iff.rfl

/-! ### The fibres -/

omit [Fintype ι] in
/-- **The fibres are parametrized by the angles.** Over energies `c` all of which are positive, the
fibre of the energies is the image of the angle space `ℝ^ι` at the actions `cᵢ / νᵢ` under the
product action–angle parametrization. -/
private theorem preimage_oscillatorEnergies_singleton (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 < ν i)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    oscillatorEnergies m ν ⁻¹' {c} =
      oscillatorProductActionAngle m ν '' (univ ×ˢ {fun i ↦ c i / ν i}) := by
  ext x
  constructor
  · rintro rfl
    -- `x` is the image of the lifts of its angles and its actions `Eᵢ / νᵢ`.
    refine ⟨((fun i ↦ (oscillatorAngle (m i) (ν i) (x.1 i, x.2 i)).toReal),
      fun i ↦ oscillatorAction (m i) (ν i) (x.1 i, x.2 i)),
      ⟨mem_univ _, funext fun i ↦ by
        simp only [oscillatorAction_apply, oscillatorEnergies_apply]⟩,
      oscillatorProductActionAngle_eq_self hm hν fun _ ↦ Real.Angle.coe_toReal _⟩
  · rintro ⟨⟨θ, I⟩, ⟨-, hI⟩, rfl⟩
    rw [mem_singleton_iff] at hI
    subst hI
    funext i
    rw [oscillatorEnergies_apply, oscillatorProductActionAngle_phasePlane,
      oscillatorHamiltonian_oscillatorActionAngle (hm i) (hν i) (div_pos (hc i) (hν i)).le,
      mul_div_cancel₀ _ (hν i).ne']

omit [Fintype ι] in
/-- **The fibres over positive energies are connected.** For positive masses and frequencies, the
states with prescribed positive energies form a connected set, the image of the connected angle
space under the action–angle parametrization. -/
theorem isConnected_preimage_oscillatorEnergies_singleton [Finite ι] (hm : ∀ i, 0 < m i)
    (hν : ∀ i, 0 < ν i) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    IsConnected (oscillatorEnergies m ν ⁻¹' {c}) := by
  have := Fintype.ofFinite ι
  rw [preimage_oscillatorEnergies_singleton hm hν hc]
  refine (isConnected_univ.prod isConnected_singleton).image _ ?_
  exact contDiffOn_oscillatorProductActionAngle.continuousOn.mono fun y ⟨_, hy⟩ i ↦ by
    rw [mem_singleton_iff.1 hy]
    exact div_pos (hc i) (hν i)

/-! ### The Lagrangian torus fibration -/

/-- **Uncoupled oscillators are a regular Lagrangian torus fibration.** For positive masses and
frequencies, the energies `E`, restricted to the open set of states at which every oscillator is
excited, are a regular Lagrangian torus fibration onto `(0, ∞)^ι` for the restriction of the
canonical symplectic form: a proper submersion with connected Lagrangian fibres. -/
theorem isLagrangianTorusFibration_oscillatorEnergies (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 < ν i) :
    ((SymplecticForm.isSymplectic_constSmooth (canSymplecticForm (V := 𝕍))).isNondegenerate
      |>.mpullback_subtype_val ((oscillatorPositiveEnergies ι).comap
        ⟨oscillatorEnergies m ν, (contDiff_oscillatorEnergies m ν).continuous⟩)
      ).IsLagrangianTorusFibration 𝓘(ℝ, ι → ℝ)
      fun x ↦ (⟨oscillatorEnergies m ν x, x.property⟩ : oscillatorPositiveEnergies ι) :=
  (isIntegrableSystem_oscillatorEnergies (fun i ↦ (hm i).ne') fun i ↦ (hν i).ne')
    |>.isLagrangianTorusFibration_restrictPreimage
      (SymplecticForm.isSymplectic_constSmooth _).isNondegenerate _
      (fun _ hc ↦ isRegularValue_iff.2 fun _ hx ↦
        (isRegularPoint_oscillatorEnergies_iff (fun i ↦ (hm i).ne') (fun i ↦ (hν i).ne')).2
          fun i ↦ (oscillatorEnergies_pos_iff (hm i) (hν i).ne').1 (hx ▸ hc i))
      (fun _ hc ↦ isConnected_preimage_oscillatorEnergies_singleton hm hν hc)
      ((isProperMap_oscillatorEnergies hm fun i ↦ (hν i).ne').restrictPreimage _)

/-! ### Global action–angle coordinates -/

variable [DecidableEq ι]

/-- **Uncoupled oscillators have global action–angle coordinates.** For positive masses and
frequencies, on the open set of states at which every oscillator is excited there is an injective
local diffeomorphism `Φ` into the cotangent bundle of the torus `(ℝ / 2πℤ)^ι` which pulls the
canonical symplectic form `dλ` back to the canonical symplectic form of `V × V` and whose actions
are `Iᵢ = Eᵢ / νᵢ`: global action–angle coordinates of the Lagrangian torus fibration
`TauCeti.isLagrangianTorusFibration_oscillatorEnergies`. The chart `Φ` is the action–angle chart
`TauCeti.oscillatorActionAngleChart`, restricted to these states. -/
theorem exists_injective_actionAngle_oscillatorEnergies (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 < ν i) :
    ∃ (Φ : (oscillatorPositiveEnergies ι).comap
        ⟨oscillatorEnergies m ν, (contDiff_oscillatorEnergies m ν).continuous⟩ →
          CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle (2 * π)))
      (hΦ : IsLocalDiffeomorph 𝓘(ℝ, 𝕍 × 𝕍)
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      Injective Φ ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle (2 * π))) =
          SmoothForm.mpullback Subtype.val contMDiff_subtypeVal
            (canSymplecticForm (V := 𝕍)).constSmooth ∧
        ∀ y, CotangentBundle.torusActions (2 * π) (Φ y) =
          fun i ↦ oscillatorEnergies m ν y i / ν i := by
  set V := (oscillatorPositiveEnergies ι).comap
    ⟨oscillatorEnergies m ν, (contDiff_oscillatorEnergies m ν).continuous⟩
  have hV (y : V) : ∀ i, 0 < oscillatorEnergies m ν y i := y.property
  have hΦ : IsLocalDiffeomorph 𝓘(ℝ, 𝕍 × 𝕍)
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞
      (oscillatorActionAngleChart m ν ∘ (Subtype.val : V → 𝕍 × 𝕍)) := fun y ↦
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val y)
      (hg := isLocalDiffeomorphAt_oscillatorActionAngleChart hm hν (hV y))
  refine ⟨_, hΦ, (injective_oscillatorActionAngleChart hm hν).comp Subtype.val_injective,
    SmoothBundleForm.ext_eval₂ fun y v w ↦ ?_, fun y ↦ ?_⟩
  · -- Both sides are read at `y` through the differential of the chart.
    rw [SmoothTwoForm.eval₂_mpullback_comp_subtype_val, SmoothTwoForm.eval₂_mpullback_subtype_val]
    exact eval₂_symplecticForm_mfderiv_oscillatorActionAngleChart hm hν (hV y) v w
  · funext i
    simp only [comp_apply, torusActions_oscillatorActionAngleChart, oscillatorAction_apply,
      oscillatorEnergies_apply]

omit [DecidableEq ι] in
/-- **The period lattice of uncoupled oscillators.** For positive masses and frequencies, the
period lattice of the Lagrangian torus fibration of the energies at `c ∈ (0, ∞)^ι` is spanned by
the covectors `(2π / νⱼ) dEⱼ`: it is `⊕ⱼ (2π / νⱼ) ℤ dEⱼ`, independently of `c`. -/
theorem periodLattice_oscillatorEnergies (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 < ν i)
    (c : oscillatorPositiveEnergies ι) :
    (isLagrangianTorusFibration_oscillatorEnergies hm hν).periodLattice
        ((SymplecticForm.isSymplectic_constSmooth _).mpullback_subtype_val _).isClosed c =
      AddSubgroup.closure (range fun j ↦
        (2 * π / ν j) • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) := by
  classical
  obtain ⟨Φ, hΦ, hΦi, hΦσ, hΦa⟩ := exists_injective_actionAngle_oscillatorEnergies hm hν
  -- The actions are `a = L ∘ Subtype.val` for the linear map `L c = (cᵢ / νᵢ)ᵢ`.
  let L : (ι → ℝ) →L[ℝ] ι → ℝ := ContinuousLinearMap.pi fun i ↦
    (ν i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hL (b : ι → ℝ) : L b = fun i ↦ b i / ν i := by
    funext i
    simp [L, div_eq_inv_mul]
  rw [(isLagrangianTorusFibration_oscillatorEnergies hm hν).periodLattice_eq_closure_of_actionAngle
    (2 * π) _ hΦ hΦσ (a := L ∘ Subtype.val) (fun y ↦ (hΦa y).trans (hL _).symm)
    c hΦi.injOn]
  congr 2
  funext j
  ext v
  -- The differential of the actions is `L`, since `L` is linear.
  have hd := Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, ι → ℝ)) (J := 𝓘(ℝ, ι → ℝ))
    (f := L) (x := c) v
  rw [L.mfderiv_eq] at hd
  have hdj : mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (L ∘ Subtype.val) c v j = v j / ν j :=
    (congrFun hd j).trans (congrFun (hL v) j)
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ContinuousLinearMap.proj_apply]
  -- The composite `proj j ∘L da_c` is typed through the tangent spaces of `ι → ℝ`, which are
  -- `ι → ℝ` only up to definitional unfolding, so `comp_apply` cannot rewrite it.
  change 2 * π * mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (L ∘ Subtype.val) c v j = _
  rw [hdj]
  ring

end TauCeti
