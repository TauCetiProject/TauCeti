/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Contragredient
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Invariant

/-!
# Conjugate self-duality from an invariant pairing

Let `G` be a group with an automorphism `c`, `K` a field, `χ : G →* K` a character and
`R : G →* Matrix ι ι K` a matrix representation. A *pairing realising conjugate self-duality with
twist `t`* is a nondegenerate bilinear form `B` on `ι → K` with
`B (R(g) v₁) (R(g^c) v₂) = χ(g)^(t - 1) B v₁ v₂` for all `g`, `v₁`, `v₂`, as a polarisation of `R`
gives one, its multiplier restricted to `G` being `χ^(t - 1)`. Its Gram matrix `P` then satisfies
`ᵀR(g) P R(g^c) = χ(g)^(t - 1) P`, which says that `P⁻¹` conjugates `g ↦ R(g^c)` to the twisted
contragredient `g ↦ χ(g)^(t - 1) • ᵀR(g⁻¹)`. So, in characteristic zero, a continuous semisimple
representation with such a pairing is conjugate self-dual in the sense of
`TauCeti.ConjSelfDual.IsConjSelfDual`, and every conjugate self-dual representation has one. The
notion records only the isomorphism class of `g ↦ R(g^c)`: neither a pairing that realises it nor
its sign.

The clause on the trace form in `IsConjSelfDual` cannot be dropped. If every `R(g)` is upper
triangular and two of them do not commute, their commutator `R(gh) - R(hg)` is a nonzero strictly
upper triangular matrix in the span of `R(G)`, orthogonal to all of `R(G)` for the trace form. So
an upper triangular conjugate self-dual representation has commutative image. For instance, a
non-split extension `g ↦ [[1, z(g)], [0, χ(g)]]` of a nontrivial character `χ` with
`χ(g^c) = χ(g)` by the trivial character has the traces of `1 ⊕ χ`, so it satisfies the trace
relation for `t = 2`, but its image does not commute, so it is not conjugate self-dual.

## Main results

* `TauCeti.ConjSelfDual.IsConjSelfDual.of_bilinForm`: a continuous semisimple representation with
  a nondegenerate pairing `B (R(g) v₁) (R(g^c) v₂) = χ(g)^(t - 1) B v₁ v₂` is conjugate self-dual.
* `TauCeti.ConjSelfDual.isConjSelfDual_iff_exists_bilinForm`: in characteristic zero, conjugate
  self-duality is continuity, semisimplicity and such a pairing.
* `TauCeti.ConjSelfDual.commute_of_isUpperTriangular`: a representation by upper triangular
  matrices whose trace form is nondegenerate on the span of its image has commutative image.
* `TauCeti.ConjSelfDual.IsConjSelfDual.commute_of_isUpperTriangular`: a conjugate self-dual
  representation by upper triangular matrices has commutative image.

The Gram matrix computations are `LinearMap.BilinForm.transpose_mul_toMatrix'_mul_eq_smul_iff`
and `Matrix.GeneralLinearGroup.transpose_mul_mul_eq_smul_iff`.

## References

* These statements compare the form on traces of `New.Selmer.IsConjSelfDual`
  (`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC) with
  polarisations; that repository has no proof of them, and the proofs here are new.
-/

public section

namespace TauCeti.ConjSelfDual

open Matrix

variable {G K ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] {c : G ≃* G} {t : ℕ}

section Triangular

variable [CommRing K]

/-- **Upper triangular representations with a nondegenerate trace form have commutative image.**
If every `R(g)` is upper triangular and the trace form is nondegenerate on the span of the image
of `R`, then any two `R(g)`, `R(h)` commute. -/
theorem commute_of_isUpperTriangular [LinearOrder ι] (R : G →* Matrix ι ι K)
    (hnd : ((traceBilinForm K ι).restrict (Submodule.span K (Set.range R))).Nondegenerate)
    (hR : ∀ g, (R g).IsUpperTriangular) (g₁ g₂ : G) : Commute (R g₁) (R g₂) := by
  have hnd := (traceBilinForm_restrict_span_range_nondegenerate_iff R).mp hnd
  have hN : R (g₁ * g₂) - R (g₂ * g₁) ∈ Submodule.span K (Set.range R) :=
    sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  rw [map_mul, map_mul] at hN
  -- the commutator is strictly upper triangular: the diagonals of the two products agree
  have hstrict : (R g₁ * R g₂ - R g₂ * R g₁).IsStrictlyUpperTriangular := by
    refine strictBlockTriangular_iff_blockTriangular_and_eq_zero.2
      ⟨((hR g₁).mul (hR g₂)).sub ((hR g₂).mul (hR g₁)), fun i j (hij : i = j) ↦ ?_⟩
    subst hij
    have h₁ := congrFun (IsUpperTriangular.diag_mul (hR g₁) (hR g₂)) i
    have h₂ := congrFun (IsUpperTriangular.diag_mul (hR g₂) (hR g₁)) i
    simp only [diag_apply, Pi.mul_apply] at h₁ h₂
    rw [Matrix.sub_apply, h₁, h₂, mul_comm, sub_self]
  -- the commutator is orthogonal to every `R(x)` for the trace form
  refine sub_eq_zero.mp (hnd _ hN fun x ↦ ?_)
  exact (hstrict.mul_blockTriangular (hR x)).trace_eq_zero

/-- **Upper triangular conjugate self-dual representations have commutative image.** If `R` is
conjugate self-dual and every `R(g)` is upper triangular, then any two `R(g)`, `R(h)` commute. So
the clause on the trace form in `IsConjSelfDual` is not implied by the trace relation: a non-split
extension of a nontrivial character by the trivial character has the traces of their sum, but
its image does not commute, so it is not conjugate self-dual. -/
theorem IsConjSelfDual.commute_of_isUpperTriangular [TopologicalSpace G] [TopologicalSpace K]
    [LinearOrder ι] {χ : G →* K} {R : G →* Matrix ι ι K} (h : IsConjSelfDual c χ t R)
    (hR : ∀ g, (R g).IsUpperTriangular) (g₁ g₂ : G) : Commute (R g₁) (R g₂) :=
  ConjSelfDual.commute_of_isUpperTriangular R h.nondegenerate hR g₁ g₂

end Triangular

section Field

variable [Field K] [TopologicalSpace G] [TopologicalSpace K] {χ : G →* K}
  {R : G →* Matrix ι ι K}

/-- **An invariant perfect pairing makes a representation conjugate self-dual.** Over a field of
characteristic zero, let `R` be continuous and semisimple, and let `B` be a nondegenerate bilinear
form on `ι → K` with `B (R(g) v₁) (R(g^c) v₂) = χ(g)^(t - 1) B v₁ v₂` for all `g`, `v₁`, `v₂`, as
for a polarisation of `R` with multiplier `χ^(t - 1)` on `G`. Then `R` is conjugate self-dual with
twist `t`. -/
theorem IsConjSelfDual.of_bilinForm [CharZero K] (hcont : Continuous R)
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R)]
    (B : LinearMap.BilinForm K (ι → K)) (hB : B.Nondegenerate)
    (hR : ∀ g v₁ v₂, B (R g *ᵥ v₁) (R (c g) *ᵥ v₂) = χ g ^ (t - 1) * B v₁ v₂) :
    IsConjSelfDual c χ t R := by
  have hdet : B.toMatrix'.det ≠ 0 := by
    rwa [← LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, Matrix.toBilin'_toMatrix']
  obtain ⟨P, hP⟩ : IsUnit B.toMatrix' := (Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit
  refine IsConjSelfDual.of_mul_eq_mul hcont P⁻¹ fun g ↦ ?_
  have hinv : (((R.toHomUnits g)⁻¹ : GL ι K) : Matrix ι ι K) = R g⁻¹ := by
    rw [← map_inv, MonoidHom.coe_toHomUnits]
  rw [← hinv, ← GeneralLinearGroup.transpose_mul_mul_eq_smul_iff, MonoidHom.coe_toHomUnits, hP]
  exact (LinearMap.BilinForm.transpose_mul_toMatrix'_mul_eq_smul_iff B _ _ _).2 (hR g)

/-- **Conjugate self-duality through an invariant pairing.** Over a field of characteristic zero,
`R` is conjugate self-dual with twist `t` exactly when it is continuous and semisimple and some
nondegenerate bilinear form `B` on `ι → K` has `B (R(g) v₁) (R(g^c) v₂) = χ(g)^(t - 1) B v₁ v₂` for
all `g`, `v₁`, `v₂`. -/
theorem isConjSelfDual_iff_exists_bilinForm [CharZero K] :
    IsConjSelfDual c χ t R ↔ Continuous R ∧
      Representation.IsSemisimpleRepresentation
        ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R) ∧
      ∃ B : LinearMap.BilinForm K (ι → K), B.Nondegenerate ∧
        ∀ g v₁ v₂, B (R g *ᵥ v₁) (R (c g) *ᵥ v₂) = χ g ^ (t - 1) * B v₁ v₂ := by
  refine ⟨fun h ↦ ⟨h.continuous, h.isSemisimpleRepresentation, ?_⟩,
    fun ⟨hcont, _, B, hB, hR⟩ ↦ IsConjSelfDual.of_bilinForm hcont B hB hR⟩
  obtain ⟨P, hP⟩ := h.exists_mul_eq_mul
  -- the pairing with Gram matrix `P⁻¹`
  refine ⟨Matrix.toBilin' ((P⁻¹ : GL ι K) : Matrix ι ι K), ?_, fun g ↦ ?_⟩
  · rw [LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit P⁻¹)).ne_zero
  · have hinv : (((R.toHomUnits g)⁻¹ : GL ι K) : Matrix ι ι K) = R g⁻¹ := by
      rw [← map_inv, MonoidHom.coe_toHomUnits]
    rw [← LinearMap.BilinForm.transpose_mul_toMatrix'_mul_eq_smul_iff,
      LinearMap.BilinForm.toMatrix'_toBilin', ← MonoidHom.coe_toHomUnits R g,
      GeneralLinearGroup.transpose_mul_mul_eq_smul_iff, inv_inv, hinv]
    exact hP g

end Field

end TauCeti.ConjSelfDual
