/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MarkedLift

/-!
# Raw reduction and extension of coefficients

For a continuous local homomorphism `A → B` with continuous residue maps and continuous
induced map `k_A → k_B`, reducing after extension to `B` gives the same representation up
to canonical isomorphism as extending the raw reduction to `k_B`. This preserves the
action even on nonsemisimple reductions, where characteristic polynomials alone do
not determine the representation.

`TauCeti.ContinuousRep.reductionBaseChangeIso` uses `IsLiftOf.baseChange` with the identity
marking on the original reduction. Only the modules in the two constructions need
topologies, so no choice of topology on the intermediate `k_B ⊗[A] M` is required.
-/

public section

open IsLocalRing
open scoped TensorProduct

namespace TauCeti.ContinuousRep

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [IsLocalRing A]
  [TopologicalSpace A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [IsModuleTopology A M] [Module.Finite A M]
  [TopologicalSpace (ResidueField A)] [IsTopologicalRing (ResidueField A)]
  [ContinuousSMul A (ResidueField A)] [TopologicalSpace (ResidueField A ⊗[A] M)]
  [IsModuleTopology (ResidueField A) (ResidueField A ⊗[A] M)]

variable (B : Type*) [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [TopologicalSpace B] [IsTopologicalSemiring B] [ContinuousSMul A B]
  [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
  [TopologicalSpace (ResidueField B)] [IsTopologicalRing (ResidueField B)]
  [ContinuousSMul B (ResidueField B)] [ContinuousSMul (ResidueField A) (ResidueField B)]
  [TopologicalSpace (ResidueField B ⊗[B] (B ⊗[A] M))]
  [IsModuleTopology (ResidueField B) (ResidueField B ⊗[B] (B ⊗[A] M))]
  [TopologicalSpace (ResidueField B ⊗[ResidueField A] (ResidueField A ⊗[A] M))]
  [IsModuleTopology (ResidueField B) (ResidueField B ⊗[ResidueField A] (ResidueField A ⊗[A] M))]

/-- Raw reduction commutes with local extension of coefficients on finite modules.
The comparison identifies the two images of each vector of `M`. -/
noncomputable def reductionBaseChangeIso (ρ : ContinuousRep Γ A M) :
    Iso (ρ.baseChange B).reduction (ρ.reduction.baseChange (ResidueField B)) :=
  ((Iso.refl ρ.reduction).isLiftOf.baseChange B).toIso

@[simp]
theorem reductionBaseChangeIso_tmul (ρ : ContinuousRep Γ A M) (c : ResidueField B) (b : B)
    (m : M) :
    ρ.reductionBaseChangeIso B (c ⊗ₜ (b ⊗ₜ m)) = (b • c) ⊗ₜ (1 ⊗ₜ m) := by
  simp [reductionBaseChangeIso]

@[simp]
theorem reductionBaseChangeIso_symm_tmul (ρ : ContinuousRep Γ A M) (c : ResidueField B)
    (a : ResidueField A) (m : M) :
    (ρ.reductionBaseChangeIso B).symm (c ⊗ₜ (a ⊗ₜ m)) = (a • c) ⊗ₜ (1 ⊗ₜ m) := by
  rw [← Iso.symm_apply_apply (ρ.reductionBaseChangeIso B) ((a • c) ⊗ₜ (1 ⊗ₜ m))]
  simp [TensorProduct.smul_tmul, TensorProduct.smul_tmul']

end TauCeti.ContinuousRep
