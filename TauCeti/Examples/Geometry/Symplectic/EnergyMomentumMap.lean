/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Rotation.SpecialOrthogonal
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable.EnergyMomentumMap

/-!
# Example: the energy–momentum map of the rotations of space

The group `SO(3)` is not commutative. It acts on `T*ℝ³` by the cotangent lifts of the rotations,
with a momentum map `J`. For a rotation-invariant Hamiltonian `H` on `T*ℝ³`, the components `J_ξ`
are first integrals of `H` by Noether's theorem, and hence so is every component `c H + J_ξ` of the
energy–momentum map `(H, J)` (`TauCeti.energyMomentumMap`).
-/

public section

noncomputable section

open TauCeti TauCeti.CotangentBundle
open scoped Manifold Matrix.Norms.L2Operator

namespace TauCeti.Examples.EnergyMomentumMap

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/- For the cotangent lift of the rotations of `ℝ³`, the components of the energy–momentum map of an
invariant Hamiltonian are first integrals, by Noether's theorem. -/
example {H : CotangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) → ℝ}
    (hH : ∀ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) z, H (g • z) = H z) (c : ℝ)
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    (symplecticForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).IsFirstIntegral H fun z ↦
      c * (energyMomentumMap H (momentMap (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) z).1 +
      (energyMomentumMap H (momentMap (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) z).2 ξ :=
  have h := isEquivariantMomentMap_momentMap (I := 𝓘(ℝ, Fin 3 → ℝ)) (M := Fin 3 → ℝ)
    (IG := Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
    (G := Matrix.specialOrthogonalGroup (Fin 3) ℝ) |>.toIsMomentMap
  SmoothTwoForm.isFirstIntegral_energyMomentumMap
    (SmoothTwoForm.isFirstIntegral_iff.2 <| congrFun <|
      h.poissonBracket_eq_zero_of_smul_invariant isSymplectic_symplecticForm.isNondegenerate hH ξ) c

end TauCeti.Examples.EnergyMomentumMap
