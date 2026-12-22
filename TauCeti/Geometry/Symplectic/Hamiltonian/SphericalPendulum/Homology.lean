/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.Homology
public import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.PeriodLattice

import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.Fibration

/-!
# The first homology of the Liouville tori of the spherical pendulum

The energy `H` and the vertical angular momentum `J` of the spherical pendulum generate an action
of `ℝ²` on the phase space `T*S²` (`TauCeti.sphericalPendulumFlowAction`). Let `(h, j)` be a value
with `j ≠ 0` strictly above the curve of relative equilibria
(`TauCeti.sphericalPendulumTurningPointDomain`), and let `L` be the connected component of a
state `x` in its level `F⁻¹(F x)` for `F = ![H, J]`. The fibres of `F` are connected
(`TauCeti.isConnected_sphericalPendulumPhaseSpace_inter_preimage_singleton`), so `L` is the whole
fibre over `(h, j)`. Every point of `L` is a regular point of `F`
(`TauCeti.isRegularPoint_sphericalPendulumEnergyMomentumMapVec`), so `L` is a Liouville torus, and
its first integral homology is the stabilizer of `x`
(`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv`). That stabilizer is
free on `(T(h, j), -Θ(h, j))` and `(0, 2π)` (`TauCeti.sphericalPendulumStabilizerBasis`), for the
period `T` of the height and the rotation angle `Θ`. Hence `H₁(L; ℤ)` is free on the classes of two
loops through `x` (`TauCeti.sphericalPendulumFirstHomologyBasis`):

* `γ₂`, the period loop `t ↦ (t T, -t Θ) • x` of `(T, -Θ)`;
* `γ_J`, the period loop `t ↦ (0, 2π t) • x` of `(0, 2π)`: one full turn of the rotation flow about
  the vertical axis.

The class of a loop `t ↦ Γ(t) • x` depends only on the displacement `Γ(1) - Γ(0)` of the path `Γ` in
`ℝ²` (`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_loopClass`). So `γ₂`
has the class of the loop that follows the energy flow for the time `T` of one oscillation of the
height and then the rotation flow backwards through the angle `Θ` swept meanwhile.

These are the cycles of the classical description of the monodromy of the spherical pendulum. In
the period lattice, transport around the focus–focus value `(1, 0)` fixes `(0, 2π)` and sends
`(T, -Θ)` to `(T, -Θ) + (0, 2π)` (`TauCeti.latticeMonodromy_sphericalPendulum_rotation`,
`TauCeti.latticeMonodromy_sphericalPendulum_period`).

## Main results

* `TauCeti.sphericalPendulumFirstHomologyBasis`: the basis `([γ₂], [γ_J])` of `H₁(L; ℤ)`.
* `TauCeti.sphericalPendulumFirstHomologyBasis_zero`,
  `TauCeti.sphericalPendulumFirstHomologyBasis_one`: its two vectors are the classes of the period
  loops of `(T, -Θ)` and `(0, 2π)`.

## References

* R. H. Cushman and L. M. Bates, *Global Aspects of Classical Integrable Systems*, 2nd ed.,
  Birkhäuser, 2015, Chapter IV (the spherical pendulum and its monodromy).
* K. Efstathiou, A. Giacobbe, P. Mardešić and D. Sugny, *Rotation forms and local Hamiltonian
  monodromy*, arXiv:1608.01579, Section III (the cycles `γ_J` and `γ₂`).
-/

public section

noncomputable section

open Set Module Real TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti

/-- Every point of the connected component of a state over a value `(h, j)` with `j ≠ 0` above the
curve of relative equilibria, in its level of `![H, J]`, is a regular point of `![H, J]`. -/
private theorem isRegularPoint_of_mem_connectedComponentIn {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) :
    ∀ y ∈ connectedComponentIn
        (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x}) x,
      IsRegularPoint 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) sphericalPendulumEnergyMomentumMapVec y := by
  intro y hy
  refine isRegularPoint_sphericalPendulumEnergyMomentumMapVec hc ?_
  -- `y` has the same value of `![H, J]` as `x`, hence the same value of `(H, J)`.
  have hyx : sphericalPendulumEnergyMomentumMapVec y = sphericalPendulumEnergyMomentumMapVec x :=
    connectedComponentIn_subset _ _ hy
  rw [← hx]
  exact ((sphericalPendulumEnergyMomentumMapVec_eq_iff y _).1 hyx).trans
    ((sphericalPendulumEnergyMomentumMapVec_eq_iff x _).1 rfl).symm

/-- The phase space `T*S²` of the spherical pendulum has dimension `2 · 2`. -/
private theorem two_mul_card_eq_finrank :
    2 * Fintype.card (Fin 2) = finrank ℝ (Fin 4 → ℝ) := by
  simp

/-- **The first homology of a Liouville torus of the spherical pendulum.** Let `(h, j)` with
`j ≠ 0` lie strictly above the curve of relative equilibria, and let `L` be the connected
component of a state `x` over `(h, j)` in its level of `![H, J]`, which is the whole fibre over
`(h, j)`. Then `H₁(L; ℤ)` is free with basis the classes of the period loops of
`(T(h, j), -Θ(h, j))` and of `(0, 2π)`
(`TauCeti.sphericalPendulumFirstHomologyBasis_zero`,
`TauCeti.sphericalPendulumFirstHomologyBasis_one`). -/
def sphericalPendulumFirstHomologyBasis {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) :
    Basis (Fin 2) ℤ (((singularChains ℤ).obj (TopCat.of (connectedComponentIn
      (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x})
        x))).homology 1) :=
  (sphericalPendulumStabilizerBasis hc hx).map
    (isSymplectic_sphericalPendulumSymplecticForm.hamiltonianFlowFirstHomologyEquiv
      isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff
      isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.poissonBracket_eq_zero
      isCompleteVectorField_hamiltonianVectorField_sphericalPendulumEnergyMomentumMapVec
      two_mul_card_eq_finrank (isRegularPoint_of_mem_connectedComponentIn hc hx)).symm

/-- The basis vectors of `sphericalPendulumFirstHomologyBasis` are the classes of the period loops
of the basis vectors `(T, -Θ)` and `(0, 2π)` of the stabilizer. -/
private theorem sphericalPendulumFirstHomologyBasis_apply {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) (i : Fin 2) :
    sphericalPendulumFirstHomologyBasis hc hx i =
      H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (connectedComponentIn
        (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x}) x))
        (isSymplectic_sphericalPendulumSymplecticForm.hamiltonianFlowPeriodLoop
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.poissonBracket_eq_zero
          isCompleteVectorField_hamiltonianVectorField_sphericalPendulumEnergyMomentumMapVec x
          (sphericalPendulumStabilizerBasis hc hx i))) := by
  rw [sphericalPendulumFirstHomologyBasis, Basis.map_apply]
  exact SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_symm_apply _ _ _ _ _ _ _

/-- The first vector of `sphericalPendulumFirstHomologyBasis` is the class of `γ₂`, the period
loop `t ↦ (t T, -t Θ) • x` of `(T(h, j), -Θ(h, j))`. -/
theorem sphericalPendulumFirstHomologyBasis_zero {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) :
    sphericalPendulumFirstHomologyBasis hc hx 0 =
      H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (connectedComponentIn
        (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x}) x))
        (isSymplectic_sphericalPendulumSymplecticForm.hamiltonianFlowPeriodLoop
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.poissonBracket_eq_zero
          isCompleteVectorField_hamiltonianVectorField_sphericalPendulumEnergyMomentumMapVec x
          ⟨_, mem_hamiltonianFlowStabilizer_sphericalPendulum_period hc hx⟩)) := by
  rw [sphericalPendulumFirstHomologyBasis_apply, sphericalPendulumStabilizerBasis_zero]

/-- The second vector of `sphericalPendulumFirstHomologyBasis` is the class of `γ_J`, the period
loop `t ↦ (0, 2π t) • x` of `(0, 2π)`: one full turn about the vertical axis. -/
theorem sphericalPendulumFirstHomologyBasis_one {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) :
    sphericalPendulumFirstHomologyBasis hc hx 1 =
      H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (connectedComponentIn
        (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x}) x))
        (isSymplectic_sphericalPendulumSymplecticForm.hamiltonianFlowPeriodLoop
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.poissonBracket_eq_zero
          isCompleteVectorField_hamiltonianVectorField_sphericalPendulumEnergyMomentumMapVec x
          ⟨_, mem_hamiltonianFlowStabilizer_sphericalPendulum_rotation x⟩)) := by
  rw [sphericalPendulumFirstHomologyBasis_apply, sphericalPendulumStabilizerBasis_one]

end TauCeti
