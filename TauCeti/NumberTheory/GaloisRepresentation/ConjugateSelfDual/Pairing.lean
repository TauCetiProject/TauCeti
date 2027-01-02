/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Contragredient
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Invariant
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.RepresentationTheory.Semisimple.TraceForm

/-!
# Conjugate self-duality from an invariant pairing

Let `G` be a group with an automorphism `c`, `K` a field, `χ : G →* K` a character and
`R : G →* Matrix ι ι K` a matrix representation. A *pairing realising conjugate self-duality with
twist `t`* is a nondegenerate bilinear form `B` on `ι → K` with
`B (R(g) v₁) (R(g^c) v₂) = χ(g)^(t - 1) B v₁ v₂` for all `g`, `v₁`, `v₂`, as a polarisation of `R`
whose multiplier restricts to `χ^(t - 1)` on `G` gives one. Its Gram matrix `P` then satisfies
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

* `TauCeti.ConjSelfDual.exists_bilinForm_iff_exists_mul_eq_mul`: over any field, a nondegenerate
  pairing `B (R(g) v₁) (R(g^c) v₂) = χ(g)^(t - 1) B v₁ v₂` exists exactly when `g ↦ R(g^c)` is
  conjugate to the twisted contragredient `g ↦ χ(g)^(t - 1) • ᵀR(g⁻¹)`.
* `TauCeti.ConjSelfDual.IsConjSelfDual.of_bilinForm`: over a field of characteristic zero, a
  continuous semisimple representation with a nondegenerate pairing
  `B (R(g) v₁) (R(g^c) v₂) = χ(g)^(t - 1) B v₁ v₂` is conjugate self-dual.
* `TauCeti.ConjSelfDual.isConjSelfDual_iff_exists_bilinForm`: in characteristic zero, conjugate
  self-duality is continuity, semisimplicity and such a pairing.
* `TauCeti.ConjSelfDual.IsConjSelfDual.commute_of_isUpperTriangular`: a conjugate self-dual
  representation by upper triangular matrices has commutative image.

The Gram matrix computations are `LinearMap.BilinForm.transpose_mul_toMatrix'_mul_eq_smul_iff`
and `Matrix.GeneralLinearGroup.transpose_mul_mul_eq_smul_iff`, and the commutation of upper
triangular representations is `MonoidHom.commute_of_isUpperTriangular`.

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

/-- **Upper triangular conjugate self-dual representations have commutative image.** If `R` is
conjugate self-dual and every `R(g)` is upper triangular, then any two `R(g)`, `R(h)` commute.
For instance, over a field, a non-split extension of a character `χ` with `χ(g^c) = χ(g)` by the
trivial character has the traces of `1 ⊕ χ`, so it satisfies the trace relation for `χ` and
`t = 2`; when its image does not commute, it is not conjugate self-dual. -/
theorem IsConjSelfDual.commute_of_isUpperTriangular [TopologicalSpace G] [TopologicalSpace K]
    [LinearOrder ι] {χ : G →* K} {R : G →* Matrix ι ι K} (h : IsConjSelfDual c χ t R)
    (hR : ∀ g, (R g).IsUpperTriangular) (g₁ g₂ : G) : Commute (R g₁) (R g₂) :=
  R.commute_of_isUpperTriangular
    ((traceBilinForm_restrict_span_range_nondegenerate_iff R).mp h.nondegenerate) hR g₁ g₂

end Triangular

section Field

variable [Field K] {χ : G →* K} {R : G →* Matrix ι ι K}

/-- **Invariant pairings are intertwiners with the twisted contragredient.** Over any field, a
nondegenerate bilinear form `B` on `ι → K` with `B (R(g) v₁) (R(g^c) v₂) = χ(g)^(t - 1) B v₁ v₂`
for all `g`, `v₁`, `v₂` exists exactly when some `P ∈ GL_ι(K)` has
`R(g^c) P = P (χ(g)^(t - 1) • ᵀR(g⁻¹))` for all `g`. The inverse of the Gram matrix of `B` is
such a `P`, and the form with Gram matrix `P⁻¹` is such a `B`. -/
theorem exists_bilinForm_iff_exists_mul_eq_mul :
    (∃ B : LinearMap.BilinForm K (ι → K), B.Nondegenerate ∧
        ∀ g v₁ v₂, B (R g *ᵥ v₁) (R (c g) *ᵥ v₂) = χ g ^ (t - 1) * B v₁ v₂) ↔
      ∃ P : GL ι K, ∀ g, R (c g) * P = P * (χ g ^ (t - 1) • (R g⁻¹)ᵀ) := by
  have hinv (g : G) : (((R.toHomUnits g)⁻¹ : GL ι K) : Matrix ι ι K) = R g⁻¹ :=
    R.val_inv_toHomUnits g
  constructor
  · rintro ⟨B, hB, hR⟩
    have hdet : B.toMatrix'.det ≠ 0 := by
      rwa [← LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, Matrix.toBilin'_toMatrix']
    obtain ⟨P, hP⟩ : IsUnit B.toMatrix' := (Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit
    refine ⟨P⁻¹, fun g ↦ ?_⟩
    rw [← hinv, ← GeneralLinearGroup.transpose_mul_mul_eq_smul_iff, MonoidHom.coe_toHomUnits, hP]
    exact (LinearMap.BilinForm.transpose_mul_toMatrix'_mul_eq_smul_iff B _ _ _).2 (hR g)
  · rintro ⟨P, hP⟩
    -- the pairing with Gram matrix `P⁻¹`
    refine ⟨Matrix.toBilin' ((P⁻¹ : GL ι K) : Matrix ι ι K), ?_, fun g ↦ ?_⟩
    · rw [LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit P⁻¹)).ne_zero
    · rw [← LinearMap.BilinForm.transpose_mul_toMatrix'_mul_eq_smul_iff,
        LinearMap.BilinForm.toMatrix'_toBilin', ← MonoidHom.coe_toHomUnits R g,
        GeneralLinearGroup.transpose_mul_mul_eq_smul_iff, inv_inv, hinv]
      exact hP g

variable [TopologicalSpace G] [TopologicalSpace K]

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
  obtain ⟨P, hP⟩ := exists_bilinForm_iff_exists_mul_eq_mul.mp ⟨B, hB, hR⟩
  exact IsConjSelfDual.of_mul_eq_mul hcont P hP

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
  rw [isConjSelfDual_iff, exists_bilinForm_iff_exists_mul_eq_mul]

end Field

end TauCeti.ConjSelfDual
