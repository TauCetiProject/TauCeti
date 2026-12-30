/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Localization
public import Mathlib.RingTheory.DedekindDomain.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Descent of Lagrangians over Dedekind domains

For a finite module over a Dedekind domain, a Lagrangian over the fraction field
contracts to a Lagrangian, and extending scalars recovers the original subspace.
This is the descent step in the proof of symmetric Witt injectivity in Calmès et al.,
*Hermitian K-theory for stable ∞-categories III*, Proposition 2.3.1.

Contraction means preimage along `x ↦ 1 ⊗ₜ x`, so it works even for modules with torsion.
Testing orthogonality on generators avoids any symmetry or perfection assumption.
-/

public section

open TensorProduct
open scoped nonZeroDivisors

namespace LinearMap.BilinForm

variable {R M K : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing K] [Algebra R K] [IsFractionRing R K] {B : LinearMap.BilinForm R M}

/-- A Lagrangian is saturated, so its generic fibre determines it uniquely. -/
theorem IsLagrangian.comap_mk_baseChange (K : Type*) [CommRing K] [Algebra R K]
    [IsFractionRing R K] {L : Submodule R M} (h : B.IsLagrangian L) :
    ((L.baseChange K).restrictScalars R).comap (TensorProduct.mk R K M 1) = L := by
  rw [Submodule.comap_mk_baseChange K R⁰]
  apply ClosureOperator.IsClosed.closure_eq
  rw [Submodule.isClosed_saturation_nonZeroDivisors_iff, ← h.orthogonal_eq]
  infer_instance

variable [IsDedekindDomain R] [Module.Finite R M]

/-- Every perpendicular in a finite module over a Dedekind domain splits. -/
theorem isComplemented_orthogonal (B : LinearMap.BilinForm R M) (L : Submodule R M) :
    IsComplemented (B.orthogonal L) := by
  have : Module.FinitePresentation R (M ⧸ B.orthogonal L) :=
    Module.finitePresentation_of_finite R _
  have : Module.Projective R (M ⧸ B.orthogonal L) := Module.Flat.projective_of_finitePresentation
  exact (B.orthogonal L).isComplemented_of_projective_quotient

/-- On finite modules over Dedekind domains the perpendicular equality alone
characterizes Lagrangians. -/
theorem isLagrangian_iff_orthogonal_eq {L : Submodule R M} :
    B.IsLagrangian L ↔ B.orthogonal L = L :=
  ⟨IsLagrangian.orthogonal_eq, fun h ↦ ⟨h ▸ B.isComplemented_orthogonal L, h⟩⟩

/-- Every isotropic submodule for an alternating form on a finite module over
a Dedekind domain lies in a Lagrangian. -/
theorem IsAlt.exists_le_isLagrangian (hB : B.IsAlt) {U : Submodule R M}
    (hU : U ≤ B.orthogonal U) : ∃ L, U ≤ L ∧ B.IsLagrangian L := by
  obtain ⟨L, hUL, hL⟩ := hB.exists_le_eq_orthogonal hU
  exact ⟨L, hUL, isLagrangian_iff_orthogonal_eq.mpr hL.symm⟩

/-- A generic Lagrangian intersects a finite module over a Dedekind domain in
a direct summand equal to its right orthogonal. -/
theorem IsLagrangian.comap_mk {V : Submodule K (K ⊗[R] M)}
    (h : (B.baseChange K).IsLagrangian V) :
    B.IsLagrangian ((V.restrictScalars R).comap (TensorProduct.mk R K M 1)) := by
  apply isLagrangian_iff_orthogonal_eq.mpr
  rw [orthogonal_comap_mk K R⁰, h.orthogonal_eq]

/-- A form on a finite module over a Dedekind domain admits a Lagrangian exactly
when its generic fibre does, including in characteristic two. -/
theorem exists_isLagrangian_baseChange_iff (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (B : LinearMap.BilinForm R M) :
    (∃ V, (B.baseChange K).IsLagrangian V) ↔ ∃ L, B.IsLagrangian L := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨_, hV.comap_mk⟩
  · rintro ⟨L, hL⟩
    exact ⟨L.baseChange K, Submodule.exists_isCompl _, by
      rw [orthogonal_baseChange_of_isLocalization K R⁰, hL.orthogonal_eq]⟩

end LinearMap.BilinForm
