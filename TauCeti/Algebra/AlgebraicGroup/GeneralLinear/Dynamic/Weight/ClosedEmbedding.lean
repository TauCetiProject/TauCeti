/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points

/-!
# Closed embeddings into `GL_n` that diagonalize a cocharacter

Let `G` be an affine group of finite type over a field `k` and `λ` a cocharacter of `G`. Then `G` is
a closed subgroup of some `GL_n`, and a conjugate of this embedding sends `λ` to a diagonal
cocharacter `t ↦ diag(t ^ w i)`. On points with values in a commutative T1 topological `k`-algebra
`A` this gives a closed embedding `ψ : G(A) → GL_n(A)` for which the dynamic subgroups `U(λ)(A)`,
`Z(λ)(A)` and `U(-λ)(A)` are the preimages of groups of block matrices.

In this way topological statements about `G(A)` and `λ` can be deduced from statements about
matrices. In `TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.LocalField`
this is applied to the principal congruence subgroups of `GL_n` over a local field.

## Main results

* `BialgHom.exists_isClosedEmbedding_generalLinearGroup`: the embedding.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open Matrix OrderDual Topology WithConv TauCeti TauCeti.Cocharacter
open scoped TauCeti.PointTopology

universe u

namespace BialgHom

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (A : Type*) [CommRing A] [Algebra k A] [TopologicalSpace A] [IsTopologicalRing A] [T1Space A]

/-- **Diagonalizing a cocharacter in a closed embedding.** Let `λ` be a cocharacter of an affine
group `G = Spec H` of finite type over a field `k`, and let `A` be a commutative T1 topological
`k`-algebra. There are weights `w : Fin n → ℤ` and a closed embedding `ψ : G(A) → GL_n(A)` with
`ψ (λ(t)) = diag(t ^ w i)` for `t ∈ Aˣ`. The subgroups `U(λ)(A)`, `U(-λ)(A)` and `Z(λ)(A)` are the
preimages of the block upper unitriangular, block lower unitriangular and block diagonal matrices,
for the blocks of equal weight in the order of decreasing weight. -/
theorem exists_isClosedEmbedding_generalLinearGroup (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (n : ℕ) (w : Fin n → ℤ) (ψ : WithConv (H →ₐ[k] A) →* GL (Fin n) A), IsClosedEmbedding ψ ∧
      unipotent A l = (unitriangularSubgroup (toDual ∘ w) A).comap ψ ∧
      unipotent A l.oppositeCocharacter =
        (unitriangularSubgroup (toDual ∘ toDual ∘ w) A).comap ψ ∧
      levi A l = (leviSubgroup (toDual ∘ w) A).comap ψ ∧
      ∀ t : Aˣ, ψ (pointsHom A l t) = blockCocharacter (toDual ∘ w) t ofDual := by
  obtain ⟨n, φ, hφ⟩ := Classical.arbitrary (GeneralLinear.ClosedImmersion k H)
  obtain ⟨p, w, hw⟩ := (l.comp φ).exists_eq_conjCocharacter_weightCocharacter
  -- Conjugate the embedding given by `φ` by the image `pA` of `p` in `GL_n(A)`, so that the image
  -- of `λ` becomes diagonal.
  let pA := AlgHom.mapValue (Algebra.ofId k A) p
  let ψ : WithConv (H →ₐ[k] A) →* GL (Fin n) A :=
    (MulAut.conj (GeneralLinear.pointsMulEquiv n pA)⁻¹).toMonoidHom.comp
      (GeneralLinear.ClosedImmersion.onPoints ⟨n, φ, hφ⟩ A)
  have hψ (x : WithConv (H →ₐ[k] A)) :
      ψ x = GeneralLinear.pointsMulEquiv n (pA⁻¹ * mapDomain φ x * pA) := by
    have h := GeneralLinear.ClosedImmersion.onPoints_eq ⟨n, φ, hφ⟩ A x
    rw [map_mul, map_mul, map_inv, ← h]
    simp [ψ]
  have hw' : l.oppositeCocharacter.comp φ =
      (GeneralLinear.weightCocharacter (-w)).conjCocharacter p := by
    rw [← oppositeCocharacter_comp, hw, oppositeCocharacter_conjCocharacter,
      GeneralLinear.oppositeCocharacter_weightCocharacter]
  refine ⟨n, w, ψ, ?_, ?_, ?_, ?_, fun t ↦ ?_⟩
  · have h := ((Homeomorph.mulLeft (GeneralLinear.pointsMulEquiv n pA)⁻¹).trans
      (Homeomorph.mulRight (GeneralLinear.pointsMulEquiv n pA))).isClosedEmbedding.comp
        (GeneralLinear.ClosedImmersion.isClosedEmbedding_onPoints ⟨n, φ, hφ⟩ A)
    convert h using 1
    ext x : 1
    simp [ψ]
  · ext x
    rw [mem_unipotent_iff_of_surjective φ hφ, hw, mem_unipotent_conjCocharacter_iff,
      GeneralLinear.Dynamic.mem_unipotent_weightCocharacter_iff, Subgroup.mem_comap, hψ,
      mem_unitriangularSubgroup, blockUnitriangular_iff]
    simp [pA]
  · ext x
    rw [mem_unipotent_iff_of_surjective φ hφ, hw', mem_unipotent_conjCocharacter_iff,
      GeneralLinear.Dynamic.mem_unipotent_weightCocharacter_iff, Subgroup.mem_comap, hψ,
      mem_unitriangularSubgroup, blockUnitriangular_iff]
    simp [pA, BlockTriangular]
  · ext x
    rw [mem_levi_iff_of_surjective φ hφ, hw, mem_levi_conjCocharacter_iff,
      GeneralLinear.Dynamic.mem_levi_weightCocharacter_iff, Subgroup.mem_comap, hψ,
      mem_leviSubgroup]
    simp [pA]
  · -- `λ` is mapped to the conjugate by `pA` of the cocharacter with weights `w`.
    have h : mapDomain φ (pointsHom A l t) =
        pA * pointsHom A (GeneralLinear.weightCocharacter w) t * pA⁻¹ := by
      simpa only [← hw, pointsHom_comp] using
        pointsHom_conjCocharacter (A := A) (GeneralLinear.weightCocharacter w) p t
    rw [hψ, h, mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left,
      GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter, blockCocharacter_def]
    exact congrArg _ (funext fun i ↦ by simp)

end BialgHom
