/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.BrauerNesbitt
public import TauCeti.RepresentationTheory.Continuous.IntegralModel.Basic
public import TauCeti.RepresentationTheory.Continuous.Reduction

/-!
# The semisimplified reduction of an integral model

Let `O` be a local ring in a field `E`, for instance the valuation ring of a finite extension of
`ℚ_ℓ`, and let `Λ` be an integral model over `O` of a continuous representation `ρ` on an
`E`-vector space. The reduction `Λ/𝔪Λ` depends on `Λ`; its semisimplification
`TauCeti.GaloisLattice.IntegralModel.residualSS`, a representation over the residue field `k` of
`O`, does not. Indeed the characteristic polynomial of `g` on it is the reduction of that of
`ρ g`, so the Brauer–Nesbitt theorem applies.

The semisimplification is needed: `(1 a; 0 1)` on `ℚ_ℓ²` has the models `ℤ_ℓ²` and
`ℤ_ℓ e₁ ⊕ ℓℤ_ℓ e₂`, whose reductions are not isomorphic if `a` is a unit.

## Main definitions

* `TauCeti.GaloisLattice.IntegralModel.residualSS`: the semisimplification of `Λ/𝔪Λ`.

## Main results

* `TauCeti.GaloisLattice.IntegralModel.charpoly_toContinuousRep_apply`: `g` has the same
  characteristic polynomial on `Λ` and on the representation.
* `TauCeti.GaloisLattice.IntegralModel.charpoly_residualSS_apply`,
  `TauCeti.GaloisLattice.IntegralModel.det_residualSS_apply`: characteristic polynomials and
  determinants.
* `TauCeti.GaloisLattice.IntegralModel.nonempty_iso_residualSS`: independence of the lattice.
* `TauCeti.GaloisLattice.IntegralModel.nonempty_iso_residualSS_of_charpoly_eq`: more generally,
  models of representations with the same characteristic polynomials have isomorphic semisimplified
  reductions.
* `TauCeti.GaloisLattice.IntegralModel.finite_range_residualSS`: over a finite residue field the
  image is finite.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, 6.12.
* K. Ribet, *A modular construction of unramified `p`-extensions of `ℚ(μ_p)`*, §2.
-/

public section

open IsLocalRing Polynomial
open scoped MonoidAlgebra TensorProduct

namespace TauCeti.GaloisLattice.IntegralModel

section Charpoly

variable {Γ O E V : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V] [TopologicalSpace V]
  [FiniteDimensional E V] {ρ : ContinuousRep Γ E V} (Λ : IntegralModel O ρ)
  [Module.Free O Λ.lattice]

/-- The characteristic polynomial of `ρ g` is the image of that of the action of `g` on an
integral model. -/
theorem charpoly_toContinuousRep_apply (g : Γ) :
    (Λ.toContinuousRep g).charpoly.map (algebraMap O E) = (ρ g).charpoly := by
  rw [← LinearMap.charpoly_baseChange,
    ← LinearEquiv.charpoly_conj (Submodule.rationalizationEquiv (K := E) Λ.lattice)]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨x, rfl⟩ := (Submodule.rationalizationEquiv (K := E) Λ.lattice).surjective v
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [LinearEquiv.conj_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

end Charpoly

variable {Γ O E V : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing O] [IsLocalRing O]
  [TopologicalSpace O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V] [TopologicalSpace V]
  [TopologicalSpace (ResidueField O)] [IsTopologicalRing (ResidueField O)]
  [ContinuousSMul O (ResidueField O)] {ρ : ContinuousRep Γ E V}

section Basic

variable (Λ : IntegralModel O ρ) [IsModuleTopology O Λ.lattice]
  [TopologicalSpace (ResidueField O ⊗[O] Λ.lattice)]
  [IsModuleTopology (ResidueField O) (ResidueField O ⊗[O] Λ.lattice)]
  [ContinuousAdd (ResidueField O ⊗[O] Λ.lattice)]

/-- **The semisimplified reduction of an integral model** `Λ`: the semisimplification of the
representation of `Γ` on `k ⊗[O] Λ = Λ/𝔪Λ`, where `k` is the residue field of `O`. -/
noncomputable def residualSS :
    ContinuousRep Γ (ResidueField O) (TauCeti.semisimplification (ResidueField O)[Γ]
      Λ.toContinuousRep.reduction.toRepresentation.asModule) :=
  Λ.toContinuousRep.reduction.semisimplification

/-- The definition of `residualSS` as the semisimplification of the reduction. -/
theorem residualSS_def : Λ.residualSS = Λ.toContinuousRep.reduction.semisimplification := by
  rfl

/-- The semisimplified reduction is semisimple. -/
instance isSemisimpleRepresentation_residualSS :
    Λ.residualSS.toRepresentation.IsSemisimpleRepresentation := by
  rw [residualSS_def]
  infer_instance

/-- The reduction of `Λ` is isomorphic to `Λ.residualSS` exactly when it is semisimple, for
instance when it is irreducible. -/
theorem nonempty_iso_residualSS_reduction_iff :
    Nonempty (ContinuousRep.Iso Λ.residualSS Λ.toContinuousRep.reduction) ↔
      Λ.toContinuousRep.reduction.toRepresentation.IsSemisimpleRepresentation := by
  rw [residualSS_def]
  exact ContinuousRep.nonempty_iso_semisimplification_iff _

/-- **Finite image.** Over a finite residue field, the semisimplified reduction takes only
finitely many values. -/
theorem finite_range_residualSS [Finite (ResidueField O)] :
    (Set.range (Λ.residualSS : Γ → Module.End (ResidueField O) _)).Finite :=
  have : Finite (TauCeti.semisimplification (ResidueField O)[Γ]
      Λ.toContinuousRep.reduction.toRepresentation.asModule) :=
    Module.finite_of_finite (ResidueField O)
  ContinuousRep.finite_range _

variable [Module.Free O Λ.lattice]

/-- The characteristic polynomial of `g` on the semisimplified reduction is the reduction of that
of `g` on `Λ`. -/
@[simp]
theorem charpoly_residualSS_apply (g : Γ) :
    (Λ.residualSS g).charpoly = (Λ.toContinuousRep g).charpoly.map (residue O) := by
  rw [residualSS_def, ContinuousRep.charpoly_semisimplification_apply,
    ContinuousRep.charpoly_reduction_apply]

/-- The determinant of `g` on the semisimplified reduction is the residue of that of `g` on
`Λ`. -/
@[simp]
theorem det_residualSS_apply (g : Γ) :
    LinearMap.det (Λ.residualSS g) = residue O (LinearMap.det (Λ.toContinuousRep g)) := by
  rw [residualSS_def, ContinuousRep.det_semisimplification_apply,
    ContinuousRep.linearMap_det_reduction_apply]

end Basic

variable [FaithfulSMul O E] [FiniteDimensional E V]
  (Λ : IntegralModel O ρ) [IsModuleTopology O Λ.lattice] [Module.Free O Λ.lattice]
  [TopologicalSpace (ResidueField O ⊗[O] Λ.lattice)]
  [IsModuleTopology (ResidueField O) (ResidueField O ⊗[O] Λ.lattice)]
  [ContinuousAdd (ResidueField O ⊗[O] Λ.lattice)]

/-- Integral models over the same local ring `O` of two representations with the same
characteristic polynomials have isomorphic semisimplified reductions. -/
theorem nonempty_iso_residualSS_of_charpoly_eq {V' : Type*} [AddCommGroup V'] [Module E V']
    [FiniteDimensional E V'] [Module O V'] [IsScalarTower O E V'] [TopologicalSpace V']
    {ρ' : ContinuousRep Γ E V'} (h : ∀ g, (ρ g).charpoly = (ρ' g).charpoly)
    (Λ' : IntegralModel O ρ') [IsModuleTopology O Λ'.lattice] [Module.Free O Λ'.lattice]
    [TopologicalSpace (ResidueField O ⊗[O] Λ'.lattice)]
    [IsModuleTopology (ResidueField O) (ResidueField O ⊗[O] Λ'.lattice)]
    [ContinuousAdd (ResidueField O ⊗[O] Λ'.lattice)] :
    Nonempty (ContinuousRep.Iso Λ.residualSS Λ'.residualSS) := by
  rw [residualSS_def, residualSS_def, ContinuousRep.nonempty_iso_semisimplification_iff_charpoly_eq]
  intro g
  rw [ContinuousRep.charpoly_reduction_apply, ContinuousRep.charpoly_reduction_apply]
  congr 1
  refine map_injective _ (FaithfulSMul.algebraMap_injective O E) ?_
  rw [charpoly_toContinuousRep_apply, charpoly_toContinuousRep_apply, h]

/-- **The semisimplified reduction does not depend on the lattice.** Two integral models over `O`
of one representation have isomorphic semisimplified reductions. -/
theorem nonempty_iso_residualSS (Λ' : IntegralModel O ρ) [IsModuleTopology O Λ'.lattice]
    [Module.Free O Λ'.lattice] [TopologicalSpace (ResidueField O ⊗[O] Λ'.lattice)]
    [IsModuleTopology (ResidueField O) (ResidueField O ⊗[O] Λ'.lattice)]
    [ContinuousAdd (ResidueField O ⊗[O] Λ'.lattice)] :
    Nonempty (ContinuousRep.Iso Λ.residualSS Λ'.residualSS) :=
  Λ.nonempty_iso_residualSS_of_charpoly_eq (fun _ ↦ rfl) Λ'

end TauCeti.GaloisLattice.IntegralModel
