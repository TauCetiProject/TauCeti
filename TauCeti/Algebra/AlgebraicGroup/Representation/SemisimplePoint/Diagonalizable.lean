/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.CyclicClosure
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Eigenvalue

/-!
# The diagonalizable subgroup attached to a point

Let `G = Spec H` be an affine group over an algebraically closed field `k`, and let `γ ∈ G(k)`. The
eigenvalues of `γ` on the representations of `G` form the group
`Λ_γ = TauCeti.HopfAlgebra.eigenvalueSubgroup γ ≤ kˣ`. When `γ` is semisimple, the Zariski closure
of its powers is the diagonalizable group `D(Λ_γ)`. This file records the resulting closed embedding
`D(Λ_γ) → G` on coordinate rings, `H → k[Λ_γ]`, and describes it on points and on representations:
`γ` is the point of `D(Λ_γ)` at which the character `z ∈ Λ_γ` has the value `z`, and the weight
space of `z` in a representation of `G` is the eigenspace of `γ` for the eigenvalue `z`. A character
`Λ_γ → ℤ` thus gives a cocharacter of `G` whose weights are read off from the eigenvalues of `γ`.

A general point `γ` is reduced to this case by the Jordan decomposition: `γ` and its semisimple part
have the same eigenvalues on every representation, hence the same eigenvalue group.

## Main definitions

* `TauCeti.HopfAlgebra.IsSemisimplePoint.diagonalizableHom`: the surjection `H → k[Λ_γ]`.

## Main results

* `TauCeti.HopfAlgebra.IsSemisimplePoint.lift_diagonalizableHom`: the point `γ` of `D(Λ_γ)`.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.weightSpace_diagonalizableHom`: the weight spaces of
  `D(Λ_γ)` are the eigenspaces of `γ`.
* `TauCeti.HopfAlgebra.eigenvalueSubgroup_semisimplePart`: a point and its semisimple part have the
  same eigenvalue group.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§4 and 8.
* J. S. Milne, *Algebraic Groups* (2017), §9.4 and Chapter 12.
-/

public section

open WithConv Module
open scoped TensorProduct

namespace TauCeti

namespace HopfAlgebra

universe u w

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

section Semisimple

variable [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}

/-- For a semisimple point `γ`, the restriction of functions from `G` to the Zariski closure of the
powers of `γ`, read in the group algebra `k[Λ_γ]` of the eigenvalue group of `γ`. It is the
comorphism of the closed embedding `D(Λ_γ) → G`. -/
noncomputable def IsSemisimplePoint.diagonalizableHom (hγ : IsSemisimplePoint γ) :
    H →ₐc[k] MonoidAlgebra k (eigenvalueSubgroup γ) :=
  (eigenvalueSubgroupBialgEquiv hγ).symm.toBialgHom.comp
    (Bialgebra.Quotient.mkBialgHom (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal)

/-- Read in the coordinate ring of the closure of the powers of `γ`, the map `H → k[Λ_γ]` is the
restriction of functions. -/
@[simp]
theorem IsSemisimplePoint.eigenvalueSubgroupBialgHom_diagonalizableHom (hγ : IsSemisimplePoint γ)
    (f : H) : eigenvalueSubgroupBialgHom γ (hγ.diagonalizableHom f) =
      Ideal.Quotient.mk (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal f := by
  rw [← coe_eigenvalueSubgroupBialgEquiv hγ, diagonalizableHom, BialgHom.comp_apply,
    Bialgebra.Quotient.mkBialgHom_apply]
  exact (eigenvalueSubgroupBialgEquiv hγ).apply_symm_apply _

/-- The morphism `D(Λ_γ) → G` is a closed embedding: its comorphism is surjective. -/
theorem IsSemisimplePoint.diagonalizableHom_surjective (hγ : IsSemisimplePoint γ) :
    Function.Surjective hγ.diagonalizableHom := by
  rw [diagonalizableHom, BialgHom.coe_comp]
  exact (eigenvalueSubgroupBialgEquiv hγ).symm.surjective.comp
    (Bialgebra.Quotient.mkBialgHom_surjective _)

/-- The closed subgroup `D(Λ_γ)` of `G` contains `γ`: it is the point of `D(Λ_γ)` at which the
character `z` takes the value `z`. -/
@[simp]
theorem IsSemisimplePoint.lift_diagonalizableHom (hγ : IsSemisimplePoint γ) (f : H) :
    MonoidAlgebra.lift k k (eigenvalueSubgroup γ)
        ((Units.coeHom k).comp (eigenvalueSubgroup γ).subtype) (hγ.diagonalizableHom f) =
      γ.ofConv f := by
  let ev := CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
    (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k) γ
    fun f hf ↦ by simpa using (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf 1
  have hev (f : H) : ev.ofConv (Ideal.Quotient.mk _ f) = γ.ofConv f :=
    CommHopfAlgCat.liftQuotientPoint_mk (CommHopfAlgCat.of k H) _ _ _ _ f
  have h : MonoidAlgebra.lift k k (eigenvalueSubgroup γ)
      ((Units.coeHom k).comp (eigenvalueSubgroup γ).subtype) =
        ev.ofConv.comp (eigenvalueSubgroupBialgHom γ : _ →ₐ[k] _) := by
    ext z
    obtain ⟨f, hf⟩ := mem_eigenvalueSubgroup_iff.mp z.property
    simpa [eigenvalueSubgroupBialgHom_single_one z hf, hev] using (hf 1).symm
  rw [h, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    hγ.eigenvalueSubgroupBialgHom_diagonalizableHom, hev]

/-- The weight spaces of the diagonalizable subgroup `D(Λ_γ)` on a representation of `G` are the
eigenspaces of `γ`. -/
@[simp]
theorem IsSemisimplePoint.weightSpace_diagonalizableHom (hγ : IsSemisimplePoint γ) (M : Type w)
    [AddCommGroup M] [Module k M] [Comodule k H M] (z : eigenvalueSubgroup γ) :
    DiagonalizableGroup.weightSpace M hγ.diagonalizableHom.toCoalgHom z =
      (Comodule.basePointsRepresentation (R := k) (H := H) M γ).eigenspace ((z : kˣ) : k) := by
  let _ := Classical.decEq (eigenvalueSubgroup γ)
  set ρ := Comodule.basePointsRepresentation (R := k) (H := H) M
  have hle : (fun z ↦ DiagonalizableGroup.weightSpace M hγ.diagonalizableHom.toCoalgHom z) ≤
      fun z : eigenvalueSubgroup γ ↦ (ρ γ).eigenspace ((z : kˣ) : k) := by
    intro z m hm
    have hcomp : (MonoidAlgebra.lift k k (eigenvalueSubgroup γ)
        ((Units.coeHom k).comp (eigenvalueSubgroup γ).subtype)).comp
          (hγ.diagonalizableHom : H →ₐ[k] _) = γ.ofConv :=
      AlgHom.ext hγ.lift_diagonalizableHom
    have h := DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace M hγ.diagonalizableHom
      (MonoidAlgebra.lift k k (eigenvalueSubgroup γ)
        ((Units.coeHom k).comp (eigenvalueSubgroup γ).subtype)) 1 hm
    rw [hcomp] at h
    rw [Module.End.mem_eigenspace_iff, Comodule.basePointsRepresentation_apply, h]
    simp
  have hind : iSupIndep fun z : eigenvalueSubgroup γ ↦ (ρ γ).eigenspace ((z : kˣ) : k) :=
    (ρ γ).eigenspaces_iSupIndep.comp (Units.val_injective.comp Subtype.val_injective)
  exact congrFun ((hind.le_iff_eq_of_iSup_eq_top
    (DiagonalizableGroup.isInternal_weightSpace M _).submodule_iSup_eq_top).mp hle) z

end Semisimple

section SemisimplePart

variable [PerfectField k] (γ : WithConv (H →ₐ[k] k))

/-- A point and its semisimple part have the same eigenvalue group. -/
@[simp]
theorem eigenvalueSubgroup_semisimplePart :
    eigenvalueSubgroup (Point.semisimplePart k H k γ) = eigenvalueSubgroup γ := by
  have h (M : FGComoduleCat.{u, u, u} k H) (z : kˣ) :
      (Comodule.basePointsRepresentation (R := k) (H := H) M
        (Point.semisimplePart k H k γ)).HasEigenvalue (z : k) ↔
      (Comodule.basePointsRepresentation (R := k) (H := H) M γ).HasEigenvalue (z : k) :=
    hasEigenvalue_basePointsRepresentation_semisimplePart_iff γ M z
  ext z
  constructor <;> intro hz
  · obtain ⟨M, hM⟩ := exists_hasEigenvalue_of_mem_eigenvalueSubgroup hz
    exact mem_eigenvalueSubgroup_of_hasEigenvalue ((h M z).mp hM)
  · obtain ⟨M, hM⟩ := exists_hasEigenvalue_of_mem_eigenvalueSubgroup hz
    exact mem_eigenvalueSubgroup_of_hasEigenvalue ((h M z).mpr hM)

end SemisimplePart

end HopfAlgebra

end TauCeti
