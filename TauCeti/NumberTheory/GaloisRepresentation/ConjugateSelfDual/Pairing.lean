/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Contragredient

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

* `TauCeti.ConjSelfDual.transpose_mul_mul_eq_smul_iff`: `ᵀR(g) P X = a P` exactly when
  `X P⁻¹ = P⁻¹ (a • ᵀR(g⁻¹))`.
* `TauCeti.ConjSelfDual.transpose_mul_toMatrix'_mul_eq_smul_iff`: a bilinear form satisfies
  `B (R(g) v₁) (X v₂) = a B v₁ v₂` exactly when its Gram matrix `P` has `ᵀR(g) P X = a P`.
* `TauCeti.ConjSelfDual.IsConjSelfDual.of_bilinForm`: a continuous semisimple representation with
  a nondegenerate pairing `B (R(g) v₁) (R(g^c) v₂) = χ(g)^(t - 1) B v₁ v₂` is conjugate self-dual.
* `TauCeti.ConjSelfDual.isConjSelfDual_iff_exists_bilinForm`: in characteristic zero, conjugate
  self-duality is continuity, semisimplicity and such a pairing.
* `TauCeti.ConjSelfDual.IsConjSelfDual.commute_of_isUpperTriangular`: a conjugate self-dual
  representation by upper triangular matrices has commutative image.

## References

* The ShortGRH roadmap of Tau Ceti, CongruencesOfTwistedThetaLifts §8.1 (b) and its Check. These
  statements compare the form on traces of `New.Selmer.IsConjSelfDual`
  (`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC) with
  polarisations; that repository has no proof of them, and the proofs here are new.
-/

public section

namespace TauCeti.ConjSelfDual

open Matrix

variable {G K ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] {c : G ≃* G} {t : ℕ}

section Pairing

variable [CommRing K] {χ : G →* K} {R : G →* Matrix ι ι K}

/-- **A Gram matrix of an invariant pairing conjugates to the contragredient.** For `P ∈ GL_ι(K)`,
a matrix `X` and a scalar `a`, `ᵀR(g) P X = a P` exactly when `X P⁻¹ = P⁻¹ (a • ᵀR(g⁻¹))`. For
`X = R(g^c)` and `a = χ(g)^(t - 1)`, the left side says that the pairing with Gram matrix `P`
satisfies `⟨R(g) v₁, R(g^c) v₂⟩ = χ(g)^(t - 1) ⟨v₁, v₂⟩`, and the right side that `P⁻¹` conjugates
`R(g^c)` to the twisted contragredient. -/
theorem transpose_mul_mul_eq_smul_iff (P : GL ι K) (g : G) (X : Matrix ι ι K) (a : K) :
    (R g)ᵀ * P * X = a • (P : Matrix ι ι K) ↔
      X * ((P⁻¹ : GL ι K) : Matrix ι ι K) =
        ((P⁻¹ : GL ι K) : Matrix ι ι K) * (a • (R g⁻¹)ᵀ) := by
  have hQT : (R g⁻¹)ᵀ * (R g)ᵀ = 1 := by
    rw [← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one]
  have hTQ : (R g)ᵀ * (R g⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one]
  -- both sides say `P X = a • (ᵀR(g⁻¹) P)`
  have key : (R g)ᵀ * P * X = a • (P : Matrix ι ι K) ↔
      (P : Matrix ι ι K) * X = a • ((R g⁻¹)ᵀ * P) := by
    constructor
    · intro h
      calc (P : Matrix ι ι K) * X = (R g⁻¹)ᵀ * ((R g)ᵀ * P * X) := by
            rw [← mul_assoc, ← mul_assoc, hQT, one_mul]
        _ = a • ((R g⁻¹)ᵀ * P) := by rw [h, mul_smul_comm]
    · intro h
      rw [mul_assoc, h, mul_smul_comm, ← mul_assoc, hTQ, one_mul]
  rw [key]
  constructor
  · intro h
    calc X * ((P⁻¹ : GL ι K) : Matrix ι ι K) =
          ((P⁻¹ : GL ι K) : Matrix ι ι K) * (P * X) * ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by
          rw [h, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, Units.mul_inv, mul_one,
            mul_smul_comm]
  · intro h
    calc (P : Matrix ι ι K) * X =
          P * (X * ((P⁻¹ : GL ι K) : Matrix ι ι K)) * P := by
          rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one]
      _ = a • ((R g⁻¹)ᵀ * P) := by
          rw [h, ← mul_assoc, Units.mul_inv, one_mul, smul_mul_assoc]

/-- **The Gram matrix of an invariant pairing.** A bilinear form `B` on `ι → K` satisfies
`B (R(g) v₁) (X v₂) = a B v₁ v₂` for all `v₁`, `v₂` exactly when its Gram matrix `P` satisfies
`ᵀR(g) P X = a P`. -/
theorem transpose_mul_toMatrix'_mul_eq_smul_iff (B : LinearMap.BilinForm K (ι → K)) (g : G)
    (X : Matrix ι ι K) (a : K) :
    (R g)ᵀ * B.toMatrix' * X = a • B.toMatrix' ↔
      ∀ v₁ v₂, B (R g *ᵥ v₁) (X *ᵥ v₂) = a * B v₁ v₂ := by
  rw [LinearMap.BilinForm.mul_toMatrix'_mul, transpose_transpose, ← map_smul,
    LinearMap.BilinForm.toMatrix'.injective.eq_iff]
  constructor
  · intro h v₁ v₂
    simpa using LinearMap.congr_fun₂ h v₁ v₂
  · intro h
    refine LinearMap.ext₂ fun v₁ v₂ ↦ ?_
    simpa using h v₁ v₂

end Pairing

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
  rw [← transpose_mul_mul_eq_smul_iff, hP]
  exact (transpose_mul_toMatrix'_mul_eq_smul_iff B g _ _).2 (hR g)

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
  · rw [← transpose_mul_toMatrix'_mul_eq_smul_iff, LinearMap.BilinForm.toMatrix'_toBilin',
      transpose_mul_mul_eq_smul_iff, inv_inv]
    exact hP g

/-- **Upper triangular conjugate self-dual representations have commutative image.** If `R` is
conjugate self-dual and every `R(g)` is upper triangular, then any two `R(g)`, `R(h)` commute. So
the clause on the trace form in `IsConjSelfDual` is not implied by the trace relation: a non-split
extension of a nontrivial character by the trivial character has the traces of their sum, but
its image does not commute, so it is not conjugate self-dual. -/
theorem IsConjSelfDual.commute_of_isUpperTriangular [LinearOrder ι] (h : IsConjSelfDual c χ t R)
    (hR : ∀ g, (R g).IsUpperTriangular) (g₁ g₂ : G) : Commute (R g₁) (R g₂) := by
  have hnd := (traceBilinForm_restrict_span_range_nondegenerate_iff R).mp h.nondegenerate
  have hN : R (g₁ * g₂) - R (g₂ * g₁) ∈ Submodule.span K (Set.range R) :=
    sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  rw [map_mul, map_mul] at hN
  -- the commutator is orthogonal to every `R(x)` for the trace form
  -- the commutator is strictly upper triangular: the diagonals of the two products agree
  have hstrict : (R g₁ * R g₂ - R g₂ * R g₁).IsStrictlyUpperTriangular := by
    refine strictBlockTriangular_iff_blockTriangular_and_eq_zero.2
      ⟨((hR g₁).mul (hR g₂)).sub ((hR g₂).mul (hR g₁)), fun i j (hij : i = j) ↦ ?_⟩
    subst hij
    have h₁ := congrFun (IsUpperTriangular.diag_mul (hR g₁) (hR g₂)) i
    have h₂ := congrFun (IsUpperTriangular.diag_mul (hR g₂) (hR g₁)) i
    simp only [diag_apply, Pi.mul_apply] at h₁ h₂
    rw [Matrix.sub_apply, h₁, h₂, mul_comm, sub_self]
  refine sub_eq_zero.mp (hnd _ hN fun x ↦ ?_)
  rw [trace, (hstrict.mul_blockTriangular (hR x)).diag_eq_zero]
  simp

end Field

end TauCeti.ConjSelfDual
