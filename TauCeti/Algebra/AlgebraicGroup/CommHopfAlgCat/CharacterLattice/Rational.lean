/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Galois

/-!
# Rational characters are the Galois-fixed geometric characters

Let `G = Spec A` be an affine group over a perfect field `k`. Its characters defined over `k`, the
rational characters `X*_k(G)`, are the group-like elements of `A`. Its geometric characters
`X*(G_k^al)` are the group-like elements of `k^al ⊗[k] A`, on which the absolute Galois group of
`k` acts through the scalar factor. Scalar extension `χ ↦ 1 ⊗ χ` is injective
(`TauCeti.groupLikeBaseChange_injective`), and its image is exactly the subgroup of geometric
characters fixed by the absolute Galois group. So `X*_k(G)` is the Galois-fixed subgroup of
`X*(G_k^al)`; over a number field this describes the rational character group of an algebraic
group inside its geometric character group.

Perfectness makes `k^al / k` a Galois extension, so this is the general statement
`TauCeti.exists_groupLikeBaseChange_eq_iff_forall_smul_eq` for `L = k^al`. No finiteness,
smoothness or connectedness of `G` is needed. Groups of multiplicative type satisfy the same
description over every field
(`TauCeti.multiplicativeTypeCommHopfAlgProperty.groupLikeEquivFixedPoints`).

## Main declarations

* `TauCeti.CommHopfAlgCat.exists_groupLikeBaseChange_eq_iff`: over a perfect field, a geometric
  character is the scalar extension of a rational character exactly when it is fixed by the
  absolute Galois group.
* `TauCeti.CommHopfAlgCat.groupLikeEquivFixedPoints`: over a perfect field, scalar extension
  identifies the rational characters with the Galois-fixed geometric characters.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §8.12.
* J. S. Milne, *Algebraic Groups* (2017), §12.c and Appendix A.64.
-/

public section

open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

variable {k A : Type*} [Field k]

/-- Being fixed by the absolute Galois group is being fixed by every automorphism of the
algebraic closure, `Field.absoluteGaloisGroup k` being these automorphisms. -/
private theorem forall_absoluteGaloisGroup_smul_eq_iff [Semiring A] [Bialgebra k A]
    (χ : GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :
    (∀ σ : Field.absoluteGaloisGroup k, σ • χ = χ) ↔
      ∀ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, σ • χ = χ := by
  refine ⟨fun h σ ↦ ?_, fun h τ ↦ ?_⟩
  · rw [← AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike, h]
  · rw [← Field.absoluteGaloisGroup.toAlgEquiv.symm_apply_apply τ,
      AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike, h]

variable [PerfectField k]

/-- **Rational characters are the Galois-fixed geometric characters.** Over a perfect field `k`,
a geometric character of `Spec A`, a group-like element of `k^al ⊗[k] A`, is the scalar
extension `1 ⊗ χ` of a character `χ` defined over `k` exactly when it is fixed by the absolute
Galois group. -/
theorem exists_groupLikeBaseChange_eq_iff [Ring A] [Bialgebra k A]
    (χ : GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :
    (∃ g : GroupLike k A, groupLikeBaseChange g = χ) ↔
      ∀ σ : Field.absoluteGaloisGroup k, σ • χ = χ := by
  have : IsGalois k (AlgebraicClosure k) := {}
  rw [exists_groupLikeBaseChange_eq_iff_forall_smul_eq, forall_absoluteGaloisGroup_smul_eq_iff]

variable (k A) in
/-- Over a perfect field `k`, scalar extension identifies the characters of `Spec A` defined over
`k` with the geometric characters fixed by the absolute Galois group:
`X*_k(G) ≃* X*(G_k^al)^{Gal(k^al/k)}`. -/
noncomputable def groupLikeEquivFixedPoints [Ring A] [HopfAlgebra k A] :
    GroupLike k A ≃*
      FixedPoints.subgroup (Field.absoluteGaloisGroup k)
        (GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) :=
  have : IsGalois k (AlgebraicClosure k) := {}
  (TauCeti.groupLikeEquivFixedPoints (AlgebraicClosure k)).trans <|
    MulEquiv.subgroupCongr <| Subgroup.ext fun χ ↦ by
      simp only [FixedPoints.mem_subgroup, forall_absoluteGaloisGroup_smul_eq_iff]

/-- The identification of rational characters with Galois-fixed geometric characters is scalar
extension. -/
@[simp]
theorem coe_groupLikeEquivFixedPoints_apply [Ring A] [HopfAlgebra k A] (g : GroupLike k A) :
    (groupLikeEquivFixedPoints k A g :
        GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) =
      groupLikeBaseChange g := by
  simp [groupLikeEquivFixedPoints]

/-- The inverse of `TauCeti.CommHopfAlgCat.groupLikeEquivFixedPoints` descends a Galois-fixed
geometric character to the rational character whose scalar extension it is. -/
@[simp]
theorem groupLikeBaseChange_groupLikeEquivFixedPoints_symm [Ring A] [HopfAlgebra k A]
    (χ : FixedPoints.subgroup (Field.absoluteGaloisGroup k)
      (GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A))) :
    groupLikeBaseChange ((groupLikeEquivFixedPoints k A).symm χ) =
      (χ : GroupLike (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)) := by
  rw [← coe_groupLikeEquivFixedPoints_apply, MulEquiv.apply_symm_apply]

end TauCeti.CommHopfAlgCat
