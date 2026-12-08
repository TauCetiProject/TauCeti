/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Reductive.ChevalleyRestriction
public import TauCeti.LinearAlgebra.TensorProduct.Filtration.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration
import TauCeti.LinearAlgebra.SymmetricAlgebra.HomogeneousBasis
import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod.Filtration
import TauCeti.LinearAlgebra.TensorProduct.Filtration.Basis
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Degrees under Chevalley's restriction isomorphism of a reductive Lie algebra

Let `L` be a finite-dimensional reductive Lie algebra over a field `K` of characteristic zero.
Filter `S(z(L)) ⊗ S([L, L])^{[L, L]}` by the total tensor filtration of the degree filtration of
`S(z(L))` and the degree filtration of `S([L, L])` restricted to the invariants. The isomorphism
`S(L)^L ≃ₐ S(z(L)) ⊗ S([L, L])^{[L, L]}`
(`TauCeti.SymmetricAlgebra.reductiveLieInvariantsEquiv`) identifies the degree filtration of
`S(L)` with this total filtration
(`TauCeti.SymmetricAlgebra.reductiveLieInvariantsEquiv_mem_tensorFiltration_iff`): the splitting
`L ≃ z(L) × [L, L]` preserves degrees, `S(z(L) × [L, L]) ≃ S(z(L)) ⊗ S([L, L])` carries degree to
total degree (`TauCeti.SymmetricAlgebra.prodEquiv_mem_tensorFiltration_iff`), and the total
filtration is strict along the inclusion of the invariants in the second factor
(`TauCeti.lTensor_mem_tensorFiltration_iff_of_basis`, for a monomial basis of `S(z(L))`).

For `K` algebraically closed and a Cartan subalgebra `H` of `[L, L]`, Chevalley's restriction
isomorphism of `[L, L]` preserves degrees in both directions
(`LieSubalgebra.lieChevalleyRestrictionIso_mem_wordFiltration_iff`), so Chevalley's restriction
isomorphism of `L`, `S(L)^L ≃ₐ S(z(L)) ⊗ S(H)^W`, identifies the degree filtration of `S(L)` with
the total filtration of the degree filtrations of `S(z(L))` and `S(H)`
(`LieSubalgebra.reductiveLieChevalleyRestrictionIso_mem_tensorFiltration_iff`).

## Main results

* `TauCeti.SymmetricAlgebra.reductiveLieInvariantsEquiv_mem_tensorFiltration_iff`: the
  invariants of `L` and of `z(L) × [L, L]` have the same degrees.
* `LieSubalgebra.reductiveLieChevalleyRestrictionIso_mem_tensorFiltration_iff` and
  `LieSubalgebra.reductiveLieChevalleyRestrictionIso_symm_mem_wordFiltration_iff`: Chevalley's
  restriction isomorphism of `L` identifies degree with total degree, in both directions.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

open _root_.LieAlgebra TauCeti.Algebra

variable {K : Type*} [Field K] [CharZero K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L]

/-- The degree filtration of `S(z(L))`. -/
local notation "FZ" => wordFiltration (_root_.SymmetricAlgebra.ι K (center K L))

/-- **The invariants of a reductive Lie algebra keep their degrees**: an invariant `p ∈ S(L)^L`
has degree at most `n` exactly when its image in `S(z(L)) ⊗ S([L, L])^{[L, L]}` has total degree
at most `n`, for the degree filtration of `S(z(L))` and the degree filtration of `S([L, L])`
restricted to the invariants. -/
theorem reductiveLieInvariantsEquiv_mem_tensorFiltration_iff {n : ℕ} {p : lieInvariants K L L} :
    reductiveLieInvariantsEquiv K L p ∈ tensorFiltration FZ (fun j ↦
      (wordFiltration (_root_.SymmetricAlgebra.ι K (derivedSeries K L 1)) j).comap
        (lieInvariants K (derivedSeries K L 1) (derivedSeries K L 1)).val.toLinearMap) n ↔
      (p : _root_.SymmetricAlgebra K L) ∈ wordFiltration (_root_.SymmetricAlgebra.ι K L) n := by
  have he : (TauCeti.centerDerivedEquiv K L).toLieHom.toLinearMap =
      (TauCeti.centerDerivedEquiv K L).toLinearEquiv.toLinearMap :=
    LinearMap.ext fun x ↦ by simp
  rw [← lTensor_mem_tensorFiltration_iff_of_basis
    (Module.Basis.ofVectorSpace K (center K L)).symmetricAlgebra Finsupp.degree
    (wordFiltration_eq_span_basis_image
      (Module.Basis.ofVectorSpace K (center K L)).symmetricAlgebra_mem_homogeneousSubmodule)
    (wordFiltration_mono _) Subtype.val_injective,
    AlgHom.lTensor_toLinearMap_apply, map_val_reductiveLieInvariantsEquiv_apply,
    prodEquiv_mem_tensorFiltration_iff, he, map_mem_wordFiltration_iff]

end TauCeti.SymmetricAlgebra

namespace LieSubalgebra

open LieAlgebra TauCeti TauCeti.Algebra TauCeti.SymmetricAlgebra

variable {K : Type*} [Field K] [CharZero K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L]
  (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra] [IsAlgClosed K]

/-- The degree filtration of `S(z(L))`. -/
local notation "FZ" => wordFiltration (_root_.SymmetricAlgebra.ι K (center K L))

/-- **Chevalley's restriction isomorphism of a reductive Lie algebra preserves degrees**: an
invariant `p ∈ S(L)^L` has degree at most `n` exactly when its image in `S(z(L)) ⊗ S(H)^W` has
total degree at most `n`, for the degree filtration of `S(z(L))` and the degree filtration of
`S(H)` restricted to the invariants. -/
theorem reductiveLieChevalleyRestrictionIso_mem_tensorFiltration_iff {n : ℕ}
    {p : lieInvariants K L L} :
    H.reductiveLieChevalleyRestrictionIso p ∈ tensorFiltration FZ (fun j ↦
      (wordFiltration (_root_.SymmetricAlgebra.ι K H) j).comap
        (linearInvariants H).val.toLinearMap) n ↔
      (p : _root_.SymmetricAlgebra K L) ∈ wordFiltration (_root_.SymmetricAlgebra.ι K L) n := by
  rw [← reductiveLieInvariantsEquiv_mem_tensorFiltration_iff,
    reductiveLieChevalleyRestrictionIso_apply, Algebra.TensorProduct.congr_apply,
    AlgEquiv.refl_toAlgHom, ← AlgHom.lTensor_toLinearMap_apply]
  exact lTensor_mem_tensorFiltration_iff_of_linearEquiv H.lieChevalleyRestrictionIso.toLinearEquiv
    (fun _ _ ↦ lieChevalleyRestrictionIso_mem_wordFiltration_iff H)

/-- **The inverse of Chevalley's restriction isomorphism of a reductive Lie algebra preserves
degrees**: `y ∈ S(z(L)) ⊗ S(H)^W` has total degree at most `n` exactly when the corresponding
invariant in `S(L)^L` has degree at most `n`. -/
theorem reductiveLieChevalleyRestrictionIso_symm_mem_wordFiltration_iff {n : ℕ}
    {y : _root_.SymmetricAlgebra K (center K L) ⊗[K] linearInvariants H} :
    (H.reductiveLieChevalleyRestrictionIso.symm y : _root_.SymmetricAlgebra K L) ∈
        wordFiltration (_root_.SymmetricAlgebra.ι K L) n ↔
      y ∈ tensorFiltration FZ (fun j ↦ (wordFiltration (_root_.SymmetricAlgebra.ι K H) j).comap
        (linearInvariants H).val.toLinearMap) n := by
  rw [← reductiveLieChevalleyRestrictionIso_mem_tensorFiltration_iff H, AlgEquiv.apply_symm_apply]

end LieSubalgebra
