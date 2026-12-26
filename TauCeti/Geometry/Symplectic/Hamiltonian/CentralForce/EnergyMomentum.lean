/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Isometric
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.EnergyMomentum

/-!
# The energy–momentum map of a central force with its full angular momentum

A particle of mass `m` in a finite-dimensional real inner product space `V`, moving in a central
potential `U`, has the energy `H(q, p) = ‖p‖² / (2m) + U(‖q‖)`
(`TauCeti.centralForceHamiltonian`). A Lie group `G` acting on `V` by linear isometries, such as the
orthogonal group `O(V)`, acts on the phase space `V × V` with the angular momentum
`⟨μ(q, p), ξ⟩ = ⟪ξ_V q, p⟫` as its equivariant momentum map
(`TauCeti.isEquivariantMomentMap_stdSymplecticForm_linearActionMomentMap`). This file studies the
energy–momentum map

`(H, μ) : V × V → ℝ × 𝔤*` (`TauCeti.centralForceDualEnergyMomentumMap`)

in every dimension; the Lie algebra `so(V)` of `O(V)` is not abelian when `dim V ≥ 3`. The energy is
invariant under `G`, so:

* every component `c H + μ_ξ` is a first integral of `H`
  (`TauCeti.isFirstIntegral_centralForceDualEnergyMomentumMap`);
* `(H, μ)` is equivariant for the trivial action on `ℝ` and the coadjoint action on `𝔤*`
  (`TauCeti.centralForceDualEnergyMomentumMap_smul`).

The component of `μ` along an infinitesimal rotation `z ↦ ⟪z, u⟫ w - ⟪z, w⟫ u` in the plane of `u`
and `w` is the angular momentum `L(q, p) = ⟪q, u⟫⟪p, w⟫ - ⟪q, w⟫⟪p, u⟫` in that plane
(`TauCeti.angularMomentum`), and every such rotation comes from the Lie algebra of `O(V)`
(`TauCeti.exists_centralForceDualEnergyMomentumMap_snd_eq_angularMomentum`). In dimension two,
pairing `H` with this component gives the planar energy–momentum map `(H, L)`
(`TauCeti.energyMomentumMap_centralForceDualEnergyMomentumMap_snd`). For `V = ℝ³` and `G = O(3)` the
components of `μ` are those of the angular momentum vector `q ⨯₃ p`
(`TauCeti.stdSymplecticForm_linearActionMomentMap_unitary_euclideanSpace_apply`).

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 8 and 20.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 11.4 and 12.1.
-/

public section

noncomputable section

open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DistribMulAction G V]
  [SMulCommClass G ℝ V]

section Definition

variable [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]

variable (I G) in
/-- The **energy–momentum map** `(H, μ) : V × V → ℝ × 𝔤*` of a particle of mass `m` in the central
potential `U` with a symmetry group `G` acting linearly on `V`: `H(q, p) = ‖p‖² / (2m) + U(‖q‖)` is
the energy and `μ` the quadratic momentum map of the action of `G` on the phase space `V × V`. For
an isometric action `⟨μ(q, p), ξ⟩ = ⟪ξ_V q, p⟫` is the angular momentum. -/
def centralForceDualEnergyMomentumMap (m : ℝ) (U : ℝ → ℝ) :
    V × V → ℝ × Module.Dual ℝ (GroupLieAlgebra I G) :=
  dualEnergyMomentumMap (centralForceHamiltonian m U) (stdSymplecticForm.linearActionMomentMap I G)

/-- The energy–momentum map of a central force is the energy–momentum map
`TauCeti.dualEnergyMomentumMap` of the energy and the angular momentum. -/
theorem centralForceDualEnergyMomentumMap_def (m : ℝ) (U : ℝ → ℝ) :
    centralForceDualEnergyMomentumMap (V := V) I G m U =
      dualEnergyMomentumMap (centralForceHamiltonian m U)
        (stdSymplecticForm.linearActionMomentMap I G) :=
  (rfl)

@[simp]
theorem centralForceDualEnergyMomentumMap_fst (m : ℝ) (U : ℝ → ℝ) (x : V × V) :
    (centralForceDualEnergyMomentumMap I G m U x).1 = centralForceHamiltonian m U x := by
  rw [centralForceDualEnergyMomentumMap_def, dualEnergyMomentumMap_fst]

/-- The component of the energy–momentum map along `ξ` is the angular momentum `⟪ξ_V q, p⟫`. -/
@[simp]
theorem centralForceDualEnergyMomentumMap_snd_apply [IsIsometricSMul G V] (m : ℝ) (U : ℝ → ℝ)
    (x : V × V) (ξ : GroupLieAlgebra I G) :
    (centralForceDualEnergyMomentumMap I G m U x).2 ξ =
      ⟪fundamentalLinearMap I G V ξ x.1, x.2⟫_ℝ := by
  rw [centralForceDualEnergyMomentumMap_def, dualEnergyMomentumMap_snd,
    stdSymplecticForm_linearActionMomentMap_apply_of_isIsometricSMul]

/-- **Components along plane rotations.** If `ξ` acts on `V` by the infinitesimal rotation
`z ↦ ⟪z, u⟫ w - ⟪z, w⟫ u`, then the component of the energy–momentum map along `ξ` is the angular
momentum `L(q, p) = ⟪q, u⟫⟪p, w⟫ - ⟪q, w⟫⟪p, u⟫` in the plane of `u` and `w`. -/
theorem centralForceDualEnergyMomentumMap_snd_apply_eq_angularMomentum
    {ξ : GroupLieAlgebra I G} {u w : V}
    (hξ : ∀ z, fundamentalLinearMap I G V ξ z = ⟪z, u⟫_ℝ • w - ⟪z, w⟫_ℝ • u) (m : ℝ) (U : ℝ → ℝ)
    (x : V × V) :
    (centralForceDualEnergyMomentumMap I G m U x).2 ξ = angularMomentum u w x := by
  rw [centralForceDualEnergyMomentumMap_def, dualEnergyMomentumMap_snd,
    stdSymplecticForm_linearActionMomentMap_apply, hξ, hξ, angularMomentum_apply]
  simp only [real_inner_comm x.1, real_inner_comm x.2, inner_sub_right, real_inner_smul_right]
  ring

/-- **The planar energy–momentum map.** In a plane with orthonormal basis `b`, let `ξ` act by the
infinitesimal rotation from `b 0` to `b 1`. Pairing the energy with the component along `ξ` of the
energy–momentum map `(H, μ)` gives the planar energy–momentum map `(H, L)`
(`TauCeti.centralForceEnergyMomentumMap`). -/
theorem energyMomentumMap_centralForceDualEnergyMomentumMap_snd
    (b : OrthonormalBasis (Fin 2) ℝ V) {ξ : GroupLieAlgebra I G}
    (hξ : ∀ z, fundamentalLinearMap I G V ξ z = ⟪z, b 0⟫_ℝ • b 1 - ⟪z, b 1⟫_ℝ • b 0) (m : ℝ)
    (U : ℝ → ℝ) :
    energyMomentumMap (centralForceHamiltonian m U)
        (fun x ↦ (centralForceDualEnergyMomentumMap I G m U x).2 ξ) =
      centralForceEnergyMomentumMap b m U := by
  rw [centralForceEnergyMomentumMap_def]
  exact congrArg _ (funext (centralForceDualEnergyMomentumMap_snd_apply_eq_angularMomentum hξ m U))

end Definition

/-! ### Conservation and equivariance -/

section Invariance

variable [FiniteDimensional ℝ V] [IsIsometricSMul G V] [CompleteSpace E]
  [LieGroup I (minSmoothness ℝ 3) G] [ContMDiffSMul I 𝓘(ℝ, V) ∞ G V]

-- The coadjoint representation only needs a `C¹` Lie group.
attribute [local instance] SmoothTwoForm.lieGroupOne

/-- **Conservation of energy and angular momentum.** For a central force and a Lie group acting on
`V` by linear isometries, every component `c H + μ_ξ` of the energy–momentum map `(H, μ)` is a first
integral of the energy `H`. -/
theorem isFirstIntegral_centralForceDualEnergyMomentumMap (m : ℝ) (U : ℝ → ℝ) (c : ℝ)
    (ξ : GroupLieAlgebra I G) :
    (stdSymplecticForm (V := V)).constSmooth.IsFirstIntegral (centralForceHamiltonian m U) fun x ↦
      c * (centralForceDualEnergyMomentumMap I G m U x).1 +
        (centralForceDualEnergyMomentumMap I G m U x).2 ξ := by
  rw [centralForceDualEnergyMomentumMap_def]
  exact isEquivariantMomentMap_stdSymplecticForm_linearActionMomentMap.toIsMomentMap
    |>.isFirstIntegral_dualEnergyMomentumMap_of_smul_invariant
      (centralForceHamiltonian_smul m U) c ξ

/-- **Equivariance.** Under a linear isometry `g ∈ G` acting on positions and momenta alike, the
energy is invariant and the angular momentum moves by the coadjoint action. -/
theorem centralForceDualEnergyMomentumMap_smul (m : ℝ) (U : ℝ → ℝ) (g : G) (x : V × V) :
    centralForceDualEnergyMomentumMap I G m U (g • x) =
      Prod.map id (Lie.coadjointRepresentation ℝ I G g)
        (centralForceDualEnergyMomentumMap I G m U x) := by
  rw [centralForceDualEnergyMomentumMap_def]
  exact isEquivariantMomentMap_stdSymplecticForm_linearActionMomentMap.dualEnergyMomentumMap_smul
    (centralForceHamiltonian_smul m U) g x

end Invariance

/-! ### The orthogonal group -/

section Orthogonal

-- The Lie group structure of `O(V)` at the smoothness that its Lie algebra needs.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Every plane angular momentum is a component for `O(V)`.** For all `u, w ∈ V` there is an
element `ξ` of the Lie algebra of `O(V)`, acting by the infinitesimal rotation
`z ↦ ⟪z, u⟫ w - ⟪z, w⟫ u`, such that the component along `ξ` of the energy–momentum map of every
central force is the angular momentum in the plane of `u` and `w`. -/
theorem exists_centralForceDualEnergyMomentumMap_snd_eq_angularMomentum [FiniteDimensional ℝ V]
    (u w : V) :
    ∃ ξ : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)),
      (∀ z, fundamentalLinearMap (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) V ξ z =
        ⟪z, u⟫_ℝ • w - ⟪z, w⟫_ℝ • u) ∧
      ∀ (m : ℝ) (U : ℝ → ℝ) (x : V × V), (centralForceDualEnergyMomentumMap
        (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) m U x).2 ξ = angularMomentum u w x := by
  let A : Module.End ℝ V := (innerₗ V u).smulRight w - (innerₗ V w).smulRight u
  have hAz (z : V) : A z = ⟪z, u⟫_ℝ • w - ⟪z, w⟫_ℝ • u := by
    simp [A, real_inner_comm]
  have hA : A ∈ skewAdjointLieSubalgebra (innerₗ V) := by
    refine (LinearMap.mem_skewAdjointSubmodule _).2 fun y z ↦ ?_
    simp only [innerₗ_apply_apply, Pi.neg_apply, hAz, inner_neg_right, inner_sub_right,
      real_inner_smul_right, real_inner_comm z]
    ring
  have hξ (z : V) : fundamentalLinearMap (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) V
      ((orthogonalLieAlgebraEquiv V).symm ⟨A, hA⟩) z = ⟪z, u⟫_ℝ • w - ⟪z, w⟫_ℝ • u := by
    rw [fundamentalLinearMap_unitary_apply_eq_orthogonalLieAlgebraEquiv,
      LieEquiv.apply_symm_apply, hAz]
  exact ⟨_, hξ, centralForceDualEnergyMomentumMap_snd_apply_eq_angularMomentum hξ⟩

end Orthogonal

end TauCeti
