/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
public import TauCeti.RepresentationTheory.Continuous.Semisimplification
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Continuity
import TauCeti.RepresentationTheory.Semisimple

/-!
# The Brauer–Nesbitt theorem for continuous representations

For jointly continuous finite-dimensional semisimple representations on modules with their module
topologies, over any topological field, the equivalence given by Brauer–Nesbitt
(`Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation`) is automatically a
homeomorphism (`TauCeti.ContinuousRep.nonempty_iso_of_charpoly_eq`). Without semisimplicity, two
such representations have isomorphic continuous semisimplifications exactly when their
characteristic polynomials agree
(`TauCeti.ContinuousRep.nonempty_iso_semisimplification_iff_charpoly_eq`).

Over a topological field, continuity can also be detected on characteristic polynomials: a
semisimple representation with the characteristic polynomials of a continuous representation is
continuous, and so are the factors when the characteristic polynomials are those of a sum of two
semisimple representations.

## Main results

* `TauCeti.ContinuousRep.nonempty_iso_of_charpoly_eq`: Brauer–Nesbitt for continuous
  representations over any topological field.
* `TauCeti.ContinuousRep.nonempty_iso_semisimplification_iff_charpoly_eq`: Brauer–Nesbitt for
  the semisimplifications of continuous representations.
* `TauCeti.ContinuousRep.exists_toRepresentation_eq_of_charpoly_eq`: a semisimple representation
  with the characteristic polynomials of a continuous representation is continuous.
* `TauCeti.ContinuousRep.exists_toRepresentation_eq_of_charpoly_eq_mul`: semisimple factors of a
  continuous representation, in the sense of characteristic polynomials, are continuous.
* `TauCeti.ContinuousRep.exists_ofGL_eq_of_charpoly_eq_mul`: the same for matrix representations,
  as continuous homomorphisms to `GL_n(k)`.
-/

public section

open scoped MatrixGroups

namespace TauCeti.ContinuousRep

variable {Γ k V W : Type*} [Monoid Γ] [TopologicalSpace Γ] [Field k]
  [TopologicalSpace k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [TopologicalSpace V]
  [IsModuleTopology k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [TopologicalSpace W] [IsModuleTopology k W]

/-- **Brauer–Nesbitt for continuous representations.** Over any topological field, two
jointly continuous finite-dimensional semisimple representations with their module topologies and
the same characteristic polynomial at every element are isomorphic as continuous representations. -/
theorem nonempty_iso_of_charpoly_eq (ρ : ContinuousRep Γ k V) (σ : ContinuousRep Γ k W)
    [ρ.toRepresentation.IsSemisimpleRepresentation] [σ.toRepresentation.IsSemisimpleRepresentation]
    (h : ∀ g, (ρ g).charpoly = (σ g).charpoly) : Nonempty (Iso ρ σ) :=
  (Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation _ _ h).map Iso.ofEquiv

/-- **Brauer–Nesbitt for semisimplifications of continuous representations.** Over any
topological field, two continuous representations of a monoid on finite-dimensional spaces with
their module topologies have isomorphic semisimplifications, as continuous representations, if
and only if every element of the monoid has the same characteristic polynomial on both. -/
theorem nonempty_iso_semisimplification_iff_charpoly_eq [ContinuousAdd V] [ContinuousAdd W]
    (ρ : ContinuousRep Γ k V) (σ : ContinuousRep Γ k W) :
    Nonempty (Iso ρ.semisimplification σ.semisimplification) ↔
      ∀ g, (ρ g).charpoly = (σ g).charpoly := by
  have h := Representation.nonempty_equiv_semisimplification_iff_charpoly_eq ρ.toRepresentation
    σ.toRepresentation
  rw [← toRepresentation_semisimplification ρ, ← toRepresentation_semisimplification σ] at h
  exact ⟨fun ⟨e⟩ ↦ h.1 ⟨e.toRepresentationEquiv⟩, fun hg ↦ (h.2 hg).map Iso.ofEquiv⟩

section Continuity

variable [IsTopologicalRing k] {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]

/-- **Continuity from characteristic polynomials.** A semisimple representation `σ` with the
characteristic polynomials of a continuous representation `ρ` is continuous. Semisimplicity of `σ`
is needed, but `ρ` can be arbitrary. -/
theorem exists_toRepresentation_eq_of_charpoly_eq (ρ : ContinuousRep Γ k V)
    (σ : Representation k Γ W) [σ.IsSemisimpleRepresentation]
    (h : ∀ g, (ρ g).charpoly = (σ g).charpoly) :
    ∃ σ' : ContinuousRep Γ k W, σ'.toRepresentation = σ := by
  have := IsModuleTopology.toContinuousAdd k V
  have := IsModuleTopology.toContinuousAdd k W
  have := IsModuleTopology.toContinuousSMul k W
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation
    ρ.semisimplification.toRepresentation σ
      fun g ↦ (ρ.charpoly_semisimplification_apply g).trans (h g)
  -- The orbit maps of `σ` are linear images of those of the semisimplification of `ρ`.
  refine ⟨ofOrbit σ fun w ↦ ((IsModuleTopology.continuous_of_linearMap e.toLinearMap).comp
    (ρ.semisimplification.continuous_orbit (e.symm w))).congr fun g ↦ ?_,
    toRepresentation_ofOrbit σ _⟩
  simpa using Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (e.symm w)

/-- **Continuity of semisimple factors.** If the characteristic polynomials of a continuous
representation `ρ` are those of `σ ⊕ τ`, with `σ` and `τ` semisimple, then `σ` is continuous. -/
theorem exists_toRepresentation_eq_of_charpoly_eq_mul (ρ : ContinuousRep Γ k V)
    (σ : Representation k Γ W) (τ : Representation k Γ U) [σ.IsSemisimpleRepresentation]
    [τ.IsSemisimpleRepresentation] (h : ∀ g, (ρ g).charpoly = (σ g).charpoly * (τ g).charpoly) :
    ∃ σ' : ContinuousRep Γ k W, σ'.toRepresentation = σ := by
  let _ : TopologicalSpace U := moduleTopology k U
  have : IsModuleTopology k U := ⟨rfl⟩
  obtain ⟨π, hπ⟩ := exists_toRepresentation_eq_of_charpoly_eq ρ (σ.prod τ) fun g ↦ by
    rw [Representation.charpoly_prod_apply, h]
  refine ⟨ofOrbit σ fun w ↦ (continuous_fst.comp (π.continuous_orbit (w, 0))).congr fun g ↦ ?_,
    toRepresentation_ofOrbit σ _⟩
  rw [Function.comp_apply, ← coe_toRepresentation, hπ, Representation.prod_apply_apply]

/-- **Continuity of semisimple factors, for matrix representations.** If the characteristic
polynomials of a continuous homomorphism `R` to `GL_ι(k)` are those of `σ ⊕ τ`, with `σ` and `τ`
semisimple and `σ` a representation on `n → k`, then `σ` is given by a continuous homomorphism to
`GL_n(k)`. This includes continuity of the inverse matrices, although `Γ` is only a monoid. -/
theorem exists_ofGL_eq_of_charpoly_eq_mul {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] (R : Γ →ₜ* GL ι k) (σ : Representation k Γ (n → k)) (τ : Representation k Γ U)
    [σ.IsSemisimpleRepresentation] [τ.IsSemisimpleRepresentation]
    (h : ∀ g, (R g : Matrix ι ι k).charpoly = (σ g).charpoly * (τ g).charpoly) :
    ∃ r : Γ →ₜ* GL n k, Representation.ofGL (r : Γ →* GL n k) = σ := by
  let _ : TopologicalSpace U := moduleTopology k U
  have : IsModuleTopology k U := ⟨rfl⟩
  replace h (g : Γ) : (ofFramed R g).charpoly = (σ g).charpoly * (τ g).charpoly :=
    (charpoly_ofFramed_apply R g).trans (h g)
  obtain ⟨σ', rfl⟩ := exists_toRepresentation_eq_of_charpoly_eq_mul (ofFramed R) σ τ h
  obtain ⟨τ', rfl⟩ := exists_toRepresentation_eq_of_charpoly_eq_mul (ofFramed R) τ
    σ'.toRepresentation fun g ↦ (h g).trans (mul_comm _ _)
  -- The determinants of `σ` divide those of `R`, with the determinants of `τ` as quotients.
  have hdet (g : Γ) : LinearMap.det (σ' g) * LinearMap.det (τ' g) =
      (Matrix.GeneralLinearGroup.det (R g) : k) := by
    rw [← LinearMap.det_prodMap, Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.det_mulVecLin,
      ← Matrix.toLin'_apply', ← ofFramed_apply_eq_toLin']
    exact LinearMap.det_eq_of_charpoly_eq <|
      (Representation.charpoly_prod_apply _ _ g).trans (h g).symm
  obtain ⟨r, rfl⟩ := exists_ofFramed_eq_of_det_mul_eq σ'
    (Matrix.GeneralLinearGroup.continuous_det.comp R.continuous)
    ((τ'.continuous_toMatrix (Module.finBasis k U)).matrix_det.congr
      fun g ↦ LinearMap.det_toMatrix _ _) hdet
  exact ⟨r, (toRepresentation_ofFramed r).symm⟩

end Continuity

end TauCeti.ContinuousRep
