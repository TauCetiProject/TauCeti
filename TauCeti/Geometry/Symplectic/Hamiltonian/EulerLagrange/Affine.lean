/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Legendre.Image
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.RCLike.Extend

/-!
# Primary constraints of velocity-affine Lagrangians

The Legendre image of `α(q)(v) − U(q)` is the graph of the one-form `α`. Every velocity is
allowed above a point of this graph and the Hamiltonian there is `U`.

For an ordinary commuting complex spinor the temporal kinetic term is `i ψ† v`.
Its complex derivative in the velocity is `i ψ†`. Taking the real part gives a real
velocity-affine density on the underlying real vector space. Its real momentum determines
the original complex covector. All spatial terms are held fixed in the velocity derivative.
The Grassmann extension would require a choice of odd derivative.
-/

public section

noncomputable section

open Set

namespace TauCeti

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (α : E → StrongDual ℝ E) (U : E → ℝ)

/-- The velocity-affine Legendre map forgets the velocity. -/
theorem linearLegendreMap_affineLagrangian (x : E × E) :
    linearLegendreMap (fun y ↦ α y.1 y.2 - U y.1) x = (x.1, α x.1) := by
  refine Prod.ext (by simp) ?_
  rw [linearLegendreMap_snd]
  exact ((α x.1).hasFDerivAt.sub_const (U x.1)).fderiv

/-- The primary constraint set is exactly the graph of the one-form. -/
theorem range_linearLegendreMap_affineLagrangian :
    range (linearLegendreMap (fun y ↦ α y.1 y.2 - U y.1)) = {z | z.2 = α z.1} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rw [linearLegendreMap_affineLagrangian]
    exact rfl
  · intro hz
    refine ⟨(z.1, 0), ?_⟩
    rw [linearLegendreMap_affineLagrangian]
    exact Prod.ext rfl (Eq.symm hz)

/-- There is no inverse recovering the time velocity on a nontrivial space. -/
theorem not_injective_linearLegendreMap_affineLagrangian [Nontrivial E] :
    ¬Function.Injective (linearLegendreMap (fun y ↦ α y.1 y.2 - U y.1)) := by
  obtain ⟨v, w, h⟩ := exists_pair_ne E
  intro hinj
  apply h
  have he : (0, v) = ((0 : E), w) := hinj (by simp only [linearLegendreMap_affineLagrangian])
  exact congrArg Prod.snd he

/-- The kinetic contribution cancels before any choice of velocity. -/
theorem linearLagrangianEnergy_affineLagrangian (x : E × E) :
    linearLagrangianEnergy (fun y ↦ α y.1 y.2 - U y.1) x = U x.1 := by
  rw [linearLagrangianEnergy_apply, linearLegendreMap_affineLagrangian]
  exact sub_sub_cancel _ _

/-- The primary Hamiltonian exists despite the undetermined velocity. -/
theorem linearLagrangianEnergy_affineLagrangian_factorsThrough :
    Function.FactorsThrough (linearLagrangianEnergy (fun y ↦ α y.1 y.2 - U y.1))
      (linearLegendreMap (fun y ↦ α y.1 y.2 - U y.1)) := by
  intro x y h
  rw [linearLagrangianEnergy_affineLagrangian, linearLagrangianEnergy_affineLagrangian]
  exact congrArg U (by simpa using congrArg Prod.fst h)

/-- The Hamiltonian on the graph of the one-form is the potential. -/
theorem primaryHamiltonian_affineLagrangian
    (z : range (linearLegendreMap (fun y ↦ α y.1 y.2 - U y.1))) :
    primaryHamiltonian (linearLagrangianEnergy_affineLagrangian_factorsThrough α U) z =
      U z.val.1 := by
  obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
  rw [primaryHamiltonian_rangeFactorization, linearLagrangianEnergy_affineLagrangian,
    subtypeVal_rangeFactorization, linearLegendreMap_fst]

end Affine

section Dirac

open Complex (I)

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The velocity derivative of the commuting Dirac density, with any velocity-independent
spatial and mass terms. -/
theorem hasFDerivAt_diracLagrangian (ψ v : S) (u : ℂ) :
    HasFDerivAt (fun w ↦ I * inner ℂ ψ w - u) (I • innerSL ℂ ψ) v := by
  simpa only [innerSL_apply_apply] using
    (((innerSL ℂ ψ).hasFDerivAt (x := v)).const_mul I).sub_const u

variable [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S]

/-- The real momentum of the real part of the commuting Dirac kinetic density. -/
def diracMomentum (ψ : S) : StrongDual ℝ S :=
  (StrongDual.extendRCLikeₗ (𝕜 := ℂ)).symm (I • innerSL ℂ ψ)

@[simp]
theorem diracMomentum_apply (ψ v : S) :
    diracMomentum ψ v = (I * inner ℂ ψ v).re :=
  (rfl)

/-- Complex extension recovers the full temporal covector from the real momentum. -/
@[simp]
theorem extendRCLike_diracMomentum (ψ : S) :
    (diracMomentum ψ).extendRCLike = I • innerSL ℂ ψ :=
  (StrongDual.extendRCLikeₗ (𝕜 := ℂ)).apply_symm_apply _

/-- The real commuting Dirac density has a primary momentum constraint independent of all
terms without time velocities. -/
theorem linearLegendreMap_diracLagrangian (U : S → ℝ) (x : S × S) :
    linearLegendreMap (fun y ↦ (I * inner ℂ y.1 y.2).re - U y.1) x =
      (x.1, diracMomentum x.1) := by
  simpa only [diracMomentum_apply] using linearLegendreMap_affineLagrangian diracMomentum U x

/-- The real Dirac energy is independent of the time velocity on each momentum fibre. -/
theorem linearLagrangianEnergy_diracLagrangian_factorsThrough (U : S → ℝ) :
    Function.FactorsThrough
      (linearLagrangianEnergy (fun y ↦ (I * inner ℂ y.1 y.2).re - U y.1))
      (linearLegendreMap (fun y ↦ (I * inner ℂ y.1 y.2).re - U y.1)) := by
  simpa only [diracMomentum_apply] using
    linearLagrangianEnergy_affineLagrangian_factorsThrough diracMomentum U

/-- On the primary constraint set only the velocity-independent potential remains. -/
theorem primaryHamiltonian_diracLagrangian (U : S → ℝ)
    (z : range (linearLegendreMap (fun y ↦ (I * inner ℂ y.1 y.2).re - U y.1))) :
    primaryHamiltonian (linearLagrangianEnergy_diracLagrangian_factorsThrough U) z =
      U z.val.1 := by
  obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
  rw [primaryHamiltonian_rangeFactorization, subtypeVal_rangeFactorization, linearLegendreMap_fst]
  simpa only [diracMomentum_apply] using linearLagrangianEnergy_affineLagrangian diracMomentum U x

end Dirac

end TauCeti
