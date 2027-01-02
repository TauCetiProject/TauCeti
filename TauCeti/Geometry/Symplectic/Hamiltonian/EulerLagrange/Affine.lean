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
Taking the real part gives a velocity-affine density on the underlying real vector space.
The real momentum determines the complex covector `i ψ†` by extension of real-linear
functionals. All spatial terms are held fixed in the velocity derivative.
The Grassmann extension would require a choice of odd derivative.
-/

public section

noncomputable section

open Set

namespace TauCeti

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (α : E → StrongDual ℝ E) (U : E → ℝ)

/-- A density affine in the velocity, with one-form `α` and potential `U`. -/
def affineLagrangian (x : E × E) : ℝ :=
  α x.1 x.2 - U x.1

theorem affineLagrangian_apply (x : E × E) :
    affineLagrangian α U x = α x.1 x.2 - U x.1 :=
  (rfl)

/-- The velocity-affine Legendre map forgets the velocity. -/
theorem linearLegendreMap_affineLagrangian (x : E × E) :
    linearLegendreMap (affineLagrangian α U) x = (x.1, α x.1) := by
  refine Prod.ext (by simp) ?_
  rw [linearLegendreMap_snd]
  exact ((α x.1).hasFDerivAt.sub_const (U x.1)).fderiv

/-- The primary constraint set is exactly the graph of the one-form. -/
theorem range_linearLegendreMap_affineLagrangian :
    range (linearLegendreMap (affineLagrangian α U)) = {z | z.2 = α z.1} := by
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
    ¬Function.Injective (linearLegendreMap (affineLagrangian α U)) := by
  obtain ⟨v, w, h⟩ := exists_pair_ne E
  intro hinj
  apply h
  have he : (0, v) = ((0 : E), w) := hinj (by simp only [linearLegendreMap_affineLagrangian])
  exact congrArg Prod.snd he

/-- The kinetic contribution cancels before any choice of velocity. -/
theorem linearLagrangianEnergy_affineLagrangian (x : E × E) :
    linearLagrangianEnergy (affineLagrangian α U) x = U x.1 := by
  rw [linearLagrangianEnergy_apply, linearLegendreMap_affineLagrangian, affineLagrangian_apply]
  exact sub_sub_cancel _ _

/-- The energy descends despite the undetermined velocity. -/
theorem factorsThrough_linearLagrangianEnergy_affineLagrangian :
    Function.FactorsThrough (linearLagrangianEnergy (affineLagrangian α U))
      (linearLegendreMap (affineLagrangian α U)) := by
  intro x y h
  rw [linearLagrangianEnergy_affineLagrangian, linearLagrangianEnergy_affineLagrangian]
  exact congrArg U (by simpa using congrArg Prod.fst h)

/-- The Hamiltonian on the graph of the one-form is the potential. -/
@[simp]
theorem legendreImageHamiltonian_affineLagrangian
    (z : range (linearLegendreMap (affineLagrangian α U))) :
    legendreImageHamiltonian (factorsThrough_linearLagrangianEnergy_affineLagrangian α U) z =
      U z.val.1 := by
  obtain ⟨x, rfl⟩ := rangeFactorization_surjective z
  rw [legendreImageHamiltonian_rangeFactorization, linearLagrangianEnergy_affineLagrangian,
    subtypeVal_rangeFactorization, linearLegendreMap_fst]

end Affine

section Dirac

open Complex (I)

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

variable [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S]

/-- The real momentum of the real part of the commuting Dirac kinetic density. -/
def diracMomentum (ψ : S) : StrongDual ℝ S :=
  (StrongDual.extendRCLikeₗ (𝕜 := ℂ)).symm (I • innerSL ℂ ψ)

@[simp]
theorem diracMomentum_apply (ψ v : S) :
    diracMomentum ψ v = (I * inner ℂ ψ v).re := by
  simp [diracMomentum, StrongDual.extendRCLikeₗ_symm_apply, innerSL_apply_apply]

/-- Complex extension recovers the full temporal covector from the real momentum. -/
@[simp]
theorem extendRCLike_diracMomentum (ψ : S) :
    (diracMomentum ψ).extendRCLike = I • innerSL ℂ ψ := by
  simpa only [diracMomentum, StrongDual.extendRCLikeₗ_apply] using
    (StrongDual.extendRCLikeₗ (𝕜 := ℂ)).apply_symm_apply (I • innerSL ℂ ψ)

/-- Real density for an ordinary commuting spinor, with fixed spatial and mass terms. -/
def diracLagrangian (U : S → ℝ) : S × S → ℝ :=
  affineLagrangian diracMomentum U

theorem diracLagrangian_apply (U : S → ℝ) (x : S × S) :
    diracLagrangian U x = (I * inner ℂ x.1 x.2).re - U x.1 := by
  rw [diracLagrangian, affineLagrangian_apply, diracMomentum_apply]

/-- The real commuting Dirac density has a primary momentum constraint independent of all
terms without time velocities. -/
theorem linearLegendreMap_diracLagrangian (U : S → ℝ) (x : S × S) :
    linearLegendreMap (diracLagrangian U) x = (x.1, diracMomentum x.1) :=
  linearLegendreMap_affineLagrangian diracMomentum U x

/-- A phase point satisfies the commuting Dirac primary constraint precisely when its
momentum is the real Dirac covector of the spinor. -/
@[simp↓]
theorem mem_range_linearLegendreMap_diracLagrangian (U : S → ℝ) {z : S × StrongDual ℝ S} :
    z ∈ range (linearLegendreMap (diracLagrangian U)) ↔ z.2 = diracMomentum z.1 := by
  rw [diracLagrangian, range_linearLegendreMap_affineLagrangian, mem_ofPred_eq]

/-- The real Dirac energy is independent of the time velocity on each momentum fibre. -/
theorem factorsThrough_linearLagrangianEnergy_diracLagrangian (U : S → ℝ) :
    Function.FactorsThrough (linearLagrangianEnergy (diracLagrangian U))
      (linearLegendreMap (diracLagrangian U)) :=
  factorsThrough_linearLagrangianEnergy_affineLagrangian diracMomentum U

/-- On the primary constraint set only the velocity-independent potential remains. -/
@[simp]
theorem legendreImageHamiltonian_diracLagrangian (U : S → ℝ)
    (z : range (linearLegendreMap (diracLagrangian U))) :
    legendreImageHamiltonian (factorsThrough_linearLagrangianEnergy_diracLagrangian U) z =
      U z.val.1 :=
  legendreImageHamiltonian_affineLagrangian diracMomentum U z

end Dirac

end TauCeti
