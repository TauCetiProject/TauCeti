/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.AdjointWeight
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative

/-!
# Absolute roots and the absolute Weyl group of a torus, with their Galois action

Let `G = Spec H` be an affine group of finite type over a field `k`, and `T` a torus in `G`, not
necessarily split, cut out by a Hopf ideal of `H`. Over an algebraic closure `T` is split, with
character lattice `X*(T)` (`TauCeti.CommHopfAlgCat.additiveCharacterGroup`), on which the absolute
Galois group acts. This file names

* the *absolute roots* of `T` in `G` (`TauCeti.HopfIdeal.absoluteRoots`), the nonzero weights of `T`
  on the Lie algebra of `G` over the algebraic closure, and
* the *absolute Weyl group* (`TauCeti.HopfIdeal.absoluteWeylGroup`), the group of automorphisms of
  `X*(T)` induced by the points of the normalizer of `T` over the algebraic closure.

Both are finite and stable under the absolute Galois group. Nothing here assumes that `G` is
reductive or that `T` is maximal; if so, these are the roots and the Weyl group of the absolute root
datum.

## Main definitions

* `TauCeti.HopfIdeal.absoluteRoots`, `TauCeti.HopfIdeal.absoluteWeylGroup`.

## Main results

* `TauCeti.HopfIdeal.smul_mem_absoluteRoots_iff`: the Galois action permutes the absolute roots.
* `TauCeti.HopfIdeal.conj_mem_absoluteWeylGroup`: it normalizes the absolute Weyl group.
* `TauCeti.HopfIdeal.absoluteRoots_eq_empty_of_isCocomm` and
  `TauCeti.HopfIdeal.absoluteWeylGroup_eq_bot_of_isCocomm`: both are trivial if `G` is commutative.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- On characters over the algebraic closure, an absolute Galois automorphism acts as the underlying
automorphism of the algebraic closure. -/
theorem CommHopfAlgCat.toMulAut_absoluteGaloisGroup (H : _root_.CommHopfAlgCat.{u} k)
    (σ : Field.absoluteGaloisGroup k) :
    MulDistribMulAction.toMulAut (Field.absoluteGaloisGroup k)
        (CommHopfAlgCat.geometricCharacterGroup H) σ =
      MulDistribMulAction.toMulAut (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) _
        (Field.absoluteGaloisGroup.toAlgEquiv σ) := by
  ext1 χ
  rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulAut_apply,
    MulDistribMulAction.toMulEquiv_apply, MulDistribMulAction.toMulEquiv_apply,
    ← AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike, MulEquiv.symm_apply_apply]

namespace HopfIdeal

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} (T : HopfIdeal k H.obj)
  (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))

/-- **The absolute roots** of a torus `T` in `G`: the nonzero characters of `T` over the algebraic
closure which are weights of the adjoint action on the Lie algebra of `G`. -/
noncomputable def absoluteRoots :
    Set (CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :=
  Additive.toMul ⁻¹' Derivation.nontrivialAdjointWeights
    ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
      (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top)

/-- An absolute root is a nontrivial adjoint weight of the torus over the algebraic closure. -/
theorem mem_absoluteRoots_iff
    {χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj T)} :
    χ ∈ T.absoluteRoots hT ↔ χ.toMul ∈ Derivation.nontrivialAdjointWeights
      ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
        (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top) :=
  Iff.rfl

/-- **The absolute Weyl group** of a torus `T` in `G`: the automorphisms of the characters of `T`
over the algebraic closure which are induced by points of `G` normalizing `T`. -/
noncomputable def absoluteWeylGroup :
    Subgroup (MulAut (CommHopfAlgCat.geometricCharacterGroup
      (CommHopfAlgCat.quotient H.obj T))) :=
  BialgHom.weylGroup ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
    (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top)
    (BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _))

/-- The absolute Weyl group is the Weyl group of the torus over the algebraic closure. -/
theorem absoluteWeylGroup_def :
    T.absoluteWeylGroup hT =
      BialgHom.weylGroup ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
        (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top)
        (BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)) :=
  (rfl)

/-- There are finitely many absolute roots. -/
theorem finite_absoluteRoots : (T.absoluteRoots hT).Finite :=
  (Derivation.finite_nontrivialAdjointWeights _).preimage Additive.toMul.injective.injOn

/-- The absolute Weyl group is finite. -/
instance finite_absoluteWeylGroup : Finite (T.absoluteWeylGroup hT) :=
  BialgHom.finite_weylGroup _ _

/-- **The absolute Galois group permutes the absolute roots.** -/
@[simp]
theorem smul_mem_absoluteRoots_iff (σ : Field.absoluteGaloisGroup k)
    {χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj T)} :
    σ • χ ∈ T.absoluteRoots hT ↔ χ ∈ T.absoluteRoots hT := by
  rw [mem_absoluteRoots_iff, mem_absoluteRoots_iff, CommHopfAlgCat.toMul_smul,
    ← Field.absoluteGaloisGroup.toAlgEquiv.symm_apply_apply σ,
    AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike]
  exact BialgHom.smul_mem_nontrivialAdjointWeights_iff _ _ _ _

/-- **The absolute Galois group normalizes the absolute Weyl group.** -/
theorem conj_mem_absoluteWeylGroup (σ : Field.absoluteGaloisGroup k)
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T))}
    (hw : w ∈ T.absoluteWeylGroup hT) :
    MulDistribMulAction.toMulAut _ _ σ * w * (MulDistribMulAction.toMulAut _ _ σ)⁻¹ ∈
      T.absoluteWeylGroup hT := by
  rw [absoluteWeylGroup_def] at hw ⊢
  rw [CommHopfAlgCat.toMulAut_absoluteGaloisGroup]
  exact BialgHom.conj_toMulAut_mem_weylGroup _ (CommHopfAlgCat.mkQuotient_surjective _ _) _ hw

/-- A torus in a commutative group has no absolute roots. -/
theorem absoluteRoots_eq_empty_of_isCocomm [Coalgebra.IsCocomm k H.obj] :
    T.absoluteRoots hT = ∅ := by
  rw [absoluteRoots, Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm, Set.preimage_empty]

/-- A torus in a commutative group has trivial absolute Weyl group. -/
theorem absoluteWeylGroup_eq_bot_of_isCocomm [Coalgebra.IsCocomm k H.obj] :
    T.absoluteWeylGroup hT = ⊥ :=
  BialgHom.weylGroup_eq_bot_of_isCocomm _ _

end HopfIdeal

end TauCeti
