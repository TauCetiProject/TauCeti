/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.EigenvalueGroup
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Diagonalizable
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Cocharacters from integer weights on the eigenvalue group of a point

Let `G = Spec H` be an affine group over an algebraically closed field `k` and let `γ ∈ G(k)`. The
eigenvalues of `γ` on the representations of `G` generate the group `Λ_γ`
(`TauCeti.HopfAlgebra.eigenvalueSubgroup`), which is the character group of the closure of the
powers of the semisimple part of `γ`. So a homomorphism `ψ : Λ_γ → ℤ` is a cocharacter of this
diagonalizable subgroup, and hence a cocharacter of `G`, here called
`TauCeti.HopfAlgebra.eigenvalueCocharacter γ ψ`.

On every representation, its weight-`n` space is the sum of the generalized eigenspaces of `γ` for
the eigenvalues `z` with `ψ z = n`. In other words, any way to attach integer weights to the
eigenvalues of `γ` that is additive on products is the grading by the weights of a cocharacter.

## Main definitions

* `TauCeti.HopfAlgebra.eigenvalueCocharacter`: the cocharacter of `G` defined by `ψ : Λ_γ → ℤ`.

## Main results

* `TauCeti.HopfAlgebra.cocharacterWeightSpace_eigenvalueCocharacter` and
  `TauCeti.HopfAlgebra.weightFiltration_eigenvalueCocharacter`: its weight spaces and its weight
  filtration, in terms of the generalized eigenspaces of `γ`.
* `TauCeti.HopfAlgebra.maxGenEigenspace_le_cocharacterWeightSpace_eigenvalueCocharacter`: a
  generalized eigenvector for the eigenvalue `z` has weight `ψ z`.
* `TauCeti.HopfAlgebra.exists_le_cocharacterWeightSpace_eigenvalueCocharacter`: a subspace stable
  under `γ` on which `ψ` is constant lies in a single weight space.
* `TauCeti.HopfAlgebra.eigenvalueCocharacter_eq_trivialCocharacter_iff`: only `ψ = 0` defines the
  trivial cocharacter.

## References

* A. Borel, *Linear Algebraic Groups*, second edition, Springer (1991), §§4.4 and 8.2–8.4.
-/

public section

open WithConv TauCeti.Cocharacter Module

namespace TauCeti

namespace HopfAlgebra

universe u

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  (γ : WithConv (H →ₐ[k] k)) (ψ : eigenvalueSubgroup γ →* Multiplicative ℤ)

/-- The cocharacter of `G` defined by a homomorphism `ψ : Λ_γ → ℤ` on the eigenvalue group of a
point `γ`. It is the composite of the cocharacter `ψ` of the diagonalizable group `D(Λ_γ)` with the
embedding of `D(Λ_γ)` in `G` as the closure of the powers of the semisimple part of `γ`. -/
noncomputable def eigenvalueCocharacter : H →ₐc[k] LaurentPolynomial k :=
  (isSemisimplePoint_semisimplePart γ).diagonalizableHom.cocharacter
    (ψ.comp (MulEquiv.subgroupCongr (eigenvalueSubgroup_semisimplePart γ)).toMonoidHom)

/-- A homomorphism `Λ_γ → ℤ` is determined by its cocharacter of `G`. -/
theorem eigenvalueCocharacter_injective : Function.Injective (eigenvalueCocharacter γ) := by
  intro ψ ψ' h
  have h' := BialgHom.cocharacter_injective
    (isSemisimplePoint_semisimplePart γ).diagonalizableHom_surjective h
  exact MonoidHom.cancel_right (MulEquiv.surjective _) |>.mp h'

/-- The cocharacter of the opposite homomorphism is the opposite cocharacter. -/
@[simp]
theorem eigenvalueCocharacter_inv :
    eigenvalueCocharacter γ ψ⁻¹ = (eigenvalueCocharacter γ ψ).oppositeCocharacter := by
  rw [eigenvalueCocharacter, eigenvalueCocharacter, ← BialgHom.cocharacter_inv, MonoidHom.inv_comp]

/-- The cocharacter of a multiple of a homomorphism is the power of its cocharacter. -/
@[simp]
theorem eigenvalueCocharacter_zpow (n : ℤ) :
    eigenvalueCocharacter γ (ψ ^ n) = (eigenvalueCocharacter γ ψ).powCocharacter n := by
  rw [eigenvalueCocharacter, eigenvalueCocharacter, ← BialgHom.cocharacter_pow]
  congr 1

/-- The trivial homomorphism defines the trivial cocharacter. -/
@[simp]
theorem eigenvalueCocharacter_one : eigenvalueCocharacter γ 1 = trivialCocharacter k H := by
  rw [← zpow_zero 1, eigenvalueCocharacter_zpow, BialgHom.powCocharacter_zero]

variable {γ ψ} in
/-- Only the trivial homomorphism defines the trivial cocharacter. -/
@[simp]
theorem eigenvalueCocharacter_eq_trivialCocharacter_iff :
    eigenvalueCocharacter γ ψ = trivialCocharacter k H ↔ ψ = 1 := by
  rw [← eigenvalueCocharacter_one γ, (eigenvalueCocharacter_injective γ).eq_iff]

section Weight

variable (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]

/-- The weight spaces of the diagonalizable subgroup attached to the semisimple part of `γ` are the
generalized eigenspaces of `γ`. -/
private theorem weightSpace_diagonalizableHom_semisimplePart
    (z : eigenvalueSubgroup (Point.semisimplePart k H k γ)) :
    DiagonalizableGroup.weightSpace M
        (isSemisimplePoint_semisimplePart γ).diagonalizableHom.toCoalgHom z =
      (Comodule.basePointsRepresentation (R := k) (H := H) M γ).maxGenEigenspace
        ((z : kˣ) : k) := by
  have hs := isSemisimplePoint_semisimplePart γ
  rw [hs.weightSpace_diagonalizableHom, ← maxGenEigenspace_basePointsRepresentation_semisimplePart,
    hs.isSemisimple_basePointsRepresentation.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]

/-- **The weight spaces of `eigenvalueCocharacter γ ψ`.** On every representation, the weight-`n`
space is the sum of the generalized eigenspaces of `γ` for the `z ∈ Λ_γ` with `ψ z = n`. -/
theorem cocharacterWeightSpace_eigenvalueCocharacter (n : ℤ) :
    (eigenvalueCocharacter γ ψ).cocharacterWeightSpace M n =
      ⨆ (z : eigenvalueSubgroup γ) (_ : DiagonalizableGroup.pairing z ψ = n),
        (Comodule.basePointsRepresentation (R := k) (H := H) M γ).maxGenEigenspace
          ((z : kˣ) : k) := by
  rw [eigenvalueCocharacter, BialgHom.cocharacterWeightSpace_cocharacter]
  simp only [weightSpace_diagonalizableHom_semisimplePart]
  exact (MulEquiv.subgroupCongr (eigenvalueSubgroup_semisimplePart γ)).toEquiv.iSup_congr
    fun z ↦ by simp [DiagonalizableGroup.pairing_def]

/-- A generalized eigenvector of `γ` for the eigenvalue `z` has weight `ψ z` for
`eigenvalueCocharacter γ ψ`. -/
theorem maxGenEigenspace_le_cocharacterWeightSpace_eigenvalueCocharacter
    (z : eigenvalueSubgroup γ) :
    (Comodule.basePointsRepresentation (R := k) (H := H) M γ).maxGenEigenspace ((z : kˣ) : k) ≤
      (eigenvalueCocharacter γ ψ).cocharacterWeightSpace M (DiagonalizableGroup.pairing z ψ) := by
  rw [cocharacterWeightSpace_eigenvalueCocharacter]
  exact le_iSup₂_of_le z rfl le_rfl

variable {γ ψ M} in
/-- Let `W` be a subspace of a representation that is stable under `γ`. If `ψ : Λ_γ → ℤ` is constant
on the eigenvalues of `γ` on `W`, then `W` lies in a single weight space of the cocharacter of
`ψ`. -/
theorem exists_le_cocharacterWeightSpace_eigenvalueCocharacter {W : Submodule k M}
    (hγ : ∀ v ∈ W, Comodule.basePointsRepresentation (R := k) (H := H) M γ v ∈ W)
    (hψ : ∀ z z' : eigenvalueSubgroup γ,
      End.HasEigenvalue (LinearMap.restrict _ hγ) ((z : kˣ) : k) →
      End.HasEigenvalue (LinearMap.restrict _ hγ) ((z' : kˣ) : k) → ψ z = ψ z') :
    ∃ n, W ≤ (eigenvalueCocharacter γ ψ).cocharacterWeightSpace M n := by
  set F := Comodule.basePointsRepresentation (R := k) (H := H) M γ
  have hF : LinearMap.IsLocallyFinite (F.restrict hγ) :=
    (Comodule.isLocallyFinite_basePointsRepresentation γ).of_injective W.injective_subtype
      fun v ↦ by rw [LinearMap.restrict_apply, W.subtype_apply, W.subtype_apply]
  -- `W` is the sum of the generalized eigenspaces of `γ` on `W`.
  have hle (n : ℤ) (h : ∀ z : eigenvalueSubgroup γ,
      End.HasEigenvalue (F.restrict hγ) ((z : kˣ) : k) → DiagonalizableGroup.pairing z ψ = n) :
      W ≤ (eigenvalueCocharacter γ ψ).cocharacterWeightSpace M n := by
    rw [← W.map_subtype_top, ← hF.iSup_maxGenEigenspace_eq_top, Submodule.map_iSup]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : End.HasEigenvalue (F.restrict hγ) μ
    · have hμF := (Submodule.inf_genEigenspace F W hγ (k := ⊤) (μ := μ)).ge.trans inf_le_right
      obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue <|
        End.maxGenEigenspace_ne_bot_iff.mp <| ne_bot_of_le_ne_bot
          (((Submodule.map_injective_of_injective W.injective_subtype).ne_iff'
            (Submodule.map_bot _)).mpr (End.maxGenEigenspace_ne_bot_iff.mpr hμ)) hμF
      exact h z hμ ▸ hμF.trans
        (maxGenEigenspace_le_cocharacterWeightSpace_eigenvalueCocharacter γ ψ M z)
    · rw [not_ne_iff.mp (mt End.maxGenEigenspace_ne_bot_iff.mp hμ), Submodule.map_bot]
      exact bot_le
  by_cases h : ∃ z : eigenvalueSubgroup γ, End.HasEigenvalue (F.restrict hγ) ((z : kˣ) : k)
  · obtain ⟨z₀, hz₀⟩ := h
    exact ⟨DiagonalizableGroup.pairing z₀ ψ, hle _ fun z hz ↦ by
      simp only [DiagonalizableGroup.pairing_def, hψ z z₀ hz hz₀]⟩
  · exact ⟨0, hle 0 fun z hz ↦ (h ⟨z, hz⟩).elim⟩

/-- **The weight filtration of `eigenvalueCocharacter γ ψ`.** On every representation, its step at
`a` is the sum of the generalized eigenspaces of `γ` for the `z ∈ Λ_γ` with `a ≤ ψ z`. -/
theorem weightFiltration_eigenvalueCocharacter (a : ℤ) :
    (eigenvalueCocharacter γ ψ).weightFiltration M a =
      ⨆ (z : eigenvalueSubgroup γ) (_ : a ≤ DiagonalizableGroup.pairing z ψ),
        (Comodule.basePointsRepresentation (R := k) (H := H) M γ).maxGenEigenspace
          ((z : kˣ) : k) := by
  rw [eigenvalueCocharacter, BialgHom.weightFiltration_cocharacter]
  simp only [weightSpace_diagonalizableHom_semisimplePart]
  exact (MulEquiv.subgroupCongr (eigenvalueSubgroup_semisimplePart γ)).toEquiv.iSup_congr
    fun z ↦ by simp [DiagonalizableGroup.pairing_def]

end Weight

end HopfAlgebra

end TauCeti
