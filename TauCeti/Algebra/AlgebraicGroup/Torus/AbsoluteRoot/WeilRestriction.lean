/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Product
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Product
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Splitting

/-!
# The absolute roots and the absolute Weyl group of a Weil restriction

Let `L/K` be a finite separable extension, let `G` be an affine group of finite type over `L`, and
let `T` be a torus of `G`. An embedding `σ` of `L` in a separable closure of `K` identifies the
absolute Galois group of `L` with an open subgroup `U` of the absolute Galois group `Γ` of `K`. The
characters of the torus `Res_{L/K} T` of `Res_{L/K} G` are the families of characters of `T` indexed
by `Γ ⧸ U`, and the Galois action on them is the induced one. This file determines the absolute
roots of `Res_{L/K} T` in these terms, and shows that its absolute Weyl group contains the products
of the absolute Weyl groups of `T`.

Over an algebraic closure `Ω` of `K` the group `Res_{L/K} G` is the product of the conjugates of
`G` along the embeddings of `L` in `Ω`, and these embeddings correspond to the cosets of `U`. So the
roots are the roots of the conjugates of `T`, each of which is the image of a root of `T`.

## Main definitions

* `TauCeti.HopfIdeal.weilRestrictionCharacterEquiv`: the characters of `Res_{L/K} T` as families of
  characters of `T`.

## Main results

* `TauCeti.HopfIdeal.weilRestrictionCharacterEquiv_symm_smul`: the Galois action on the characters.
* `TauCeti.HopfIdeal.weilRestrictionCharacterEquiv_mem_absoluteRoots_iff`: the absolute roots.
* `TauCeti.HopfIdeal.mem_absoluteWeylGroup_weilRestriction`: elements of the absolute Weyl group.

## References

* A. Borel, *Automorphic L-functions*, §5.1.
* T. A. Springer, *Reductive groups*, §3.3.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

open _root_.Subgroup Field.absoluteGaloisGroup

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] (σ : L →ₐ[K] SeparableClosure K)
  [FiniteDimensional K L] {U : Subgroup (Field.absoluteGaloisGroup K)}
  (hU : (absoluteGaloisGroupExtend K L σ).range = U)

section Character

variable {H : _root_.CommHopfAlgCat.{u} L} (T : HopfIdeal L H) (s : U.LeftTransversal)

/-- **The characters of `Res_{L/K} T`**, for a closed subgroup `T` of `G`, are the families of
characters of `T` indexed by the cosets of `U`. This is
`TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv` for the group `T`, where `Res_{L/K} T` is
regarded as a closed subgroup of `Res_{L/K} G`. -/
noncomputable def weilRestrictionCharacterEquiv :
    (Field.absoluteGaloisGroup K ⧸ U →
        CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H T)) ≃ₗ[ℤ]
      CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient
        (.of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K)) :=
  (CommHopfAlgCat.weilRestrictionCharacterEquiv σ hU (CommHopfAlgCat.quotient H T) s).trans
    (CommHopfAlgCat.additiveCharacterLinearEquiv
      (CommHopfAlgCat.quotientWeilRestrictionIso K H T).symm)

/-- The identification of the characters is
`TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv`, followed by the pullback along the
isomorphism of `Res_{L/K} T` with the closed subgroup of `Res_{L/K} G`. -/
theorem weilRestrictionCharacterEquiv_apply (x : Field.absoluteGaloisGroup K ⧸ U →
    CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H T)) :
    weilRestrictionCharacterEquiv σ hU T s x = CommHopfAlgCat.additiveCharacterLinearEquiv
      (CommHopfAlgCat.quotientWeilRestrictionIso K H T).symm
        (CommHopfAlgCat.weilRestrictionCharacterEquiv σ hU (CommHopfAlgCat.quotient H T) s x) :=
  (rfl)

/-- The family of characters of `T` attached to a character `χ` of `Res_{L/K} T` is the one given by
`TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv`, after the pullback along the isomorphism of
`Res_{L/K} T` with the closed subgroup of `Res_{L/K} G`. -/
theorem weilRestrictionCharacterEquiv_symm_apply
    (χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient
      (.of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K))) :
    (weilRestrictionCharacterEquiv σ hU T s).symm χ =
      (CommHopfAlgCat.weilRestrictionCharacterEquiv σ hU (CommHopfAlgCat.quotient H T) s).symm
        (CommHopfAlgCat.additiveCharacterMap
          (CommHopfAlgCat.quotientWeilRestrictionIso K H T).hom χ) := by
  rw [weilRestrictionCharacterEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    CommHopfAlgCat.additiveCharacterLinearEquiv_symm_apply, Iso.symm_inv]

/-- **The characters of `Res_{L/K} T` are the Galois module induced from the characters of `T`.**
See `TauCeti.CommHopfAlgCat.weilRestrictionCharacterEquiv_symm_smul`. -/
theorem weilRestrictionCharacterEquiv_symm_smul (γ : Field.absoluteGaloisGroup K)
    (χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient
      (.of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K)))
    (t : Field.absoluteGaloisGroup K ⧸ U) :
    (weilRestrictionCharacterEquiv σ hU T s).symm (γ • χ) t =
      (absoluteGaloisGroupExtendEquiv K L σ hU).symm ((U.monomialHom s γ).left t) •
        (weilRestrictionCharacterEquiv σ hU T s).symm χ (γ⁻¹ • t) := by
  rw [weilRestrictionCharacterEquiv_symm_apply, weilRestrictionCharacterEquiv_symm_apply,
    CommHopfAlgCat.additiveCharacterMap_smul,
    CommHopfAlgCat.weilRestrictionCharacterEquiv_symm_smul]

end Character

section Factor

variable (K) in
/-- The pullback of characters along the projection `(Res_{L/K} T)_Ω → T_τ`, for the algebraic
closure `Ω` of `K` and an embedding `τ` of `L` in it. -/
private noncomputable def factorCharacter {H : _root_.CommHopfAlgCat.{u} L} (T : HopfIdeal L H)
    (τ : L →ₐ[K] AlgebraicClosure K) :
    GroupLike (AlgebraicClosure K) (CommHopfAlgCat.conjugate τ (CommHopfAlgCat.quotient H T)) →*
      CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient
        (.of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K)) :=
  (CommHopfAlgCat.conjugateProjection K L (AlgebraicClosure K) (CommHopfAlgCat.quotient H T) τ ≫
    CommHopfAlgCat.baseChangeMap
      (CommHopfAlgCat.quotientWeilRestrictionIso K H T).inv).hom.mapGroupLike

/-- The projection `(Res_{L/K} T)_Ω → T_τ` has a section, so pulling back characters is
injective. -/
private theorem factorCharacter_injective [Algebra.IsSeparable K L]
    {H : _root_.CommHopfAlgCat.{u} L} (T : HopfIdeal L H)
    (τ : L →ₐ[K] AlgebraicClosure K) : Function.Injective (factorCharacter K T τ) := by
  have hi : Function.Injective (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure K)
      (CommHopfAlgCat.quotientWeilRestrictionIso K H T).inv).hom :=
    CommHopfAlgCat.baseChangeMap_injective _
      (ConcreteCategory.bijective_of_isIso (CommHopfAlgCat.quotientWeilRestrictionIso K H T).inv).1
  intro χ ψ h
  have h' := congrArg GroupLike.val h
  rw [factorCharacter, BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike] at h'
  exact GroupLike.val_injective (CommHopfAlgCat.conjugateProjection_injective K L _ _ τ (hi h'))

variable {H : FiniteTypeCommHopfAlgCat.{u, u} L} {T : HopfIdeal L H.obj}
  (hT : torusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.quotient H T))

omit [FiniteDimensional K L] in
include hT in
private theorem span_groupLike_conjugate (τ : L →ₐ[K] AlgebraicClosure K) :
    letI := (τ : L →+* AlgebraicClosure K).toAlgebra
    Submodule.span (AlgebraicClosure K) (Set.range (GroupLike.val (R := AlgebraicClosure K)
      (A := AlgebraicClosure K ⊗[L] CommHopfAlgCat.quotient H.obj T))) = ⊤ := by
  let _ := (τ : L →+* AlgebraicClosure K).toAlgebra
  let φ : AlgebraicClosure L →ₐ[L] AlgebraicClosure K := IsAlgClosed.lift
  let _ := (φ : AlgebraicClosure L →+* AlgebraicClosure K).toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure K) :=
    .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  exact span_groupLike_eq_top_of_scalarTower
    (hT.multiplicativeType L _).span_groupLike_algebraicClosure_eq_top

/-- Restriction of functions on the conjugate `G_τ` to the conjugate `T_τ`, in terms of
characters. -/
private noncomputable def factorRestriction (τ : L →ₐ[K] AlgebraicClosure K) :
    CommHopfAlgCat.conjugate τ H.obj →ₐc[AlgebraicClosure K] MonoidAlgebra (AlgebraicClosure K)
      (GroupLike (AlgebraicClosure K)
        (CommHopfAlgCat.conjugate τ (CommHopfAlgCat.quotient H.obj T))) :=
  letI := (τ : L →+* AlgebraicClosure K).toAlgebra
  -- `conjugate τ H` is by definition `baseChange H`, for the algebra structure given by `τ`. The
  -- same identification is used for `T`, here and below.
  (CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction (span_groupLike_conjugate hT τ)

omit [FiniteDimensional K L] in
private theorem factorRestriction_surjective (τ : L →ₐ[K] AlgebraicClosure K) :
    Function.Surjective (factorRestriction hT τ) :=
  letI := (τ : L →+* AlgebraicClosure K).toAlgebra
  BialgHom.characterRestriction_surjective _ (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- Restriction of functions to `Res_{L/K} T` is compatible with the projections to the
conjugates. -/
private theorem characterRestriction_comp_conjugateProjection [Algebra.IsSeparable K L]
    (τ : L →ₐ[K] AlgebraicClosure K) :
    ((CommHopfAlgCat.mkQuotient (.of K (Algebra.WeilRestriction K L H.obj))
        (T.weilRestriction K)).hom.characterRestriction
        ((torus_quotient_weilRestriction K hT).multiplicativeType
          K _).span_groupLike_algebraicClosure_eq_top).comp
        (CommHopfAlgCat.conjugateProjection K L (AlgebraicClosure K) H.obj τ).hom =
      (MonoidAlgebra.mapDomainBialgHom _ (factorCharacter K T τ)).comp
        (factorRestriction hT τ) := by
  let _ := (τ : L →+* AlgebraicClosure K).toAlgebra
  refine BialgHom.characterRestriction_comp _ (span_groupLike_conjugate hT τ) _ ?_
  have h : CommHopfAlgCat.conjugateProjection K L (AlgebraicClosure K) H.obj τ ≫
      CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure K) (CommHopfAlgCat.mkQuotient
        (.of K (Algebra.WeilRestriction K L H.obj)) (T.weilRestriction K)) =
      CommHopfAlgCat.conjugateMap τ (CommHopfAlgCat.mkQuotient H.obj T) ≫
        CommHopfAlgCat.conjugateProjection K L (AlgebraicClosure K)
          (CommHopfAlgCat.quotient H.obj T) τ ≫ CommHopfAlgCat.baseChangeMap
            (CommHopfAlgCat.quotientWeilRestrictionIso K H.obj T).inv := by
    rw [← CommHopfAlgCat.conjugateProjection_naturality_assoc,
      ← CommHopfAlgCat.baseChangeMap_comp,
      CommHopfAlgCat.mapBialgHom_mkQuotient_comp_quotientWeilRestrictionIso_inv]
  have h' := congrArg _root_.CommHopfAlgCat.Hom.hom h
  rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.hom_baseChangeMap, CommHopfAlgCat.hom_conjugateMap] at h'
  exact h'

/-- The characters of `T` over the algebraic closure of `L`, as characters of the conjugate `T_τ`,
where the embedding `τ` of `L` is the restriction of an embedding `φ` of the algebraic closure. -/
private noncomputable def conjugateCharacter (φ : AlgebraicClosure L →ₐ[K] AlgebraicClosure K) :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
      GroupLike (AlgebraicClosure K) (CommHopfAlgCat.conjugate
        (φ.comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L)))
        (CommHopfAlgCat.quotient H.obj T)) :=
  letI := (φ.comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) :
    L →+* AlgebraicClosure K).toAlgebra
  letI := (φ : AlgebraicClosure L →+* AlgebraicClosure K).toAlgebra
  haveI : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure K) := .of_algebraMap_eq' rfl
  groupLikeScalarTowerEquiv (hT.multiplicativeType L _).span_groupLike_algebraicClosure_eq_top

omit [FiniteDimensional K L] in
private theorem conjugateCharacter_mem_nontrivialAdjointWeights_iff
    (φ : AlgebraicClosure L →ₐ[K] AlgebraicClosure K)
    (χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :
    conjugateCharacter hT φ χ.toMul ∈
        Derivation.nontrivialAdjointWeights (factorRestriction hT _) ↔ χ ∈ T.absoluteRoots hT := by
  let _ := (φ.comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) :
    L →+* AlgebraicClosure K).toAlgebra
  let _ := (φ : AlgebraicClosure L →+* AlgebraicClosure K).toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure K) := .of_algebraMap_eq' rfl
  rw [mem_absoluteRoots_iff]
  exact BialgHom.groupLikeScalarTowerEquiv_mem_nontrivialAdjointWeights_iff
    (CommHopfAlgCat.mkQuotient H.obj T).hom _ (span_groupLike_conjugate (K := K) hT _) χ.toMul

omit [FiniteDimensional K L] in
private theorem conj_conjugateCharacter_mem_weylGroup
    (φ : AlgebraicClosure L →ₐ[K] AlgebraicClosure K)
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T))}
    (hw : w ∈ T.absoluteWeylGroup hT) :
    ((conjugateCharacter hT φ).symm.trans w).trans (conjugateCharacter hT φ) ∈
      BialgHom.weylGroup (factorRestriction hT _) (factorRestriction_surjective hT _) := by
  let _ := (φ.comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) :
    L →+* AlgebraicClosure K).toAlgebra
  let _ := (φ : AlgebraicClosure L →+* AlgebraicClosure K).toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure K) := .of_algebraMap_eq' rfl
  rw [absoluteWeylGroup_def] at hw
  exact BialgHom.symm_trans_trans_groupLikeScalarTowerEquiv_mem_weylGroup _
    (CommHopfAlgCat.mkQuotient_surjective H.obj T) (span_groupLike_conjugate hT _) hw

/-- The pullback to `Res_{L/K} T` of the conjugate of a character of `T`, in terms of the projection
to the factor of the structure map over the algebraic closure of `L`. -/
private theorem val_factorCharacter_conjugateCharacter
    (φ : AlgebraicClosure L →ₐ[K] AlgebraicClosure K)
    (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :
    (factorCharacter K T _ (conjugateCharacter hT φ χ)).val =
      (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.quotientWeilRestrictionIso K H.obj T).inv).hom
        (Algebra.TensorProduct.map φ (.id K _) (Algebra.WeilRestriction.factorProjection K L
          (CommHopfAlgCat.quotient H.obj T) (AlgebraicClosure L) χ.val)) := by
  let _ := (φ.comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) :
    L →+* AlgebraicClosure K).toAlgebra
  let _ := (φ : AlgebraicClosure L →+* AlgebraicClosure K).toAlgebra
  have : IsScalarTower L (AlgebraicClosure L) (AlgebraicClosure K) := .of_algebraMap_eq' rfl
  have : IsScalarTower K L (AlgebraicClosure K) := .of_algebraMap_eq fun x ↦
    ((φ.comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L))).commutes x).symm
  rw [factorCharacter, BialgHom.val_mapGroupLike, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, CommHopfAlgCat.hom_conjugateProjection]
  -- The underlying element of `conjugateCharacter` is given by `groupLikeScalarTowerEquiv`.
  refine congrArg _ ((congrArg _ (val_groupLikeScalarTowerEquiv _ χ)).trans ?_)
  exact Algebra.WeilRestriction.factorProjection_map
    (IsScalarTower.toAlgHom L (AlgebraicClosure L) (AlgebraicClosure K)) χ.val

end Factor

section Main

variable {H : FiniteTypeCommHopfAlgCat.{u, u} L} {T : HopfIdeal L H.obj}
  (hT : torusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.quotient H T)) (s : U.LeftTransversal)

/-- The embedding of the algebraic closure of `L` in that of `K` attached to a coset `t`: the
identification of the algebraic closures attached to `σ`, followed by the representative of `t`. -/
private noncomputable def cosetEmbedding (t : Field.absoluteGaloisGroup K ⧸ U) :
    AlgebraicClosure L →ₐ[K] AlgebraicClosure K :=
  (toAlgEquiv (leftTransversalRep U s t)).toAlgHom.comp
    (algebraicClosureAlgEquivOfEmbedding K L σ).toAlgHom

include hU in
/-- The embeddings of `L` attached to the cosets are the distinct ones. -/
private theorem bijective_cosetEmbedding_comp : Function.Bijective fun t ↦
    (cosetEmbedding σ s t).comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) := by
  convert σ.bijective_leftTransversalRep_smul hU s using 2 with t
  rw [smul_algHom_def]
  ext x
  simp [cosetEmbedding, algebraicClosureRingEquiv_algebraMap]

/-- The pullback along the projection to the factor of the coset `t` is the family concentrated at
`t`. -/
private theorem factorCharacter_conjugateCharacter [DecidableEq (Field.absoluteGaloisGroup K ⧸ U)]
    (t : Field.absoluteGaloisGroup K ⧸ U)
    (χ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :
    factorCharacter K T _ (conjugateCharacter hT (cosetEmbedding σ s t) χ.toMul) =
      (weilRestrictionCharacterEquiv σ hU T s (Pi.single t χ)).toMul := by
  have : U.FiniteIndex := hU ▸ inferInstance
  let _ := Fintype.ofFinite (Field.absoluteGaloisGroup K ⧸ U)
  refine GroupLike.val_injective ((val_factorCharacter_conjugateCharacter hT _ _).trans ?_)
  rw [weilRestrictionCharacterEquiv_apply, CommHopfAlgCat.additiveCharacterLinearEquiv_apply,
    CommHopfAlgCat.toMul_additiveCharacterMap, CommHopfAlgCat.val_geometricCharacterMap,
    Iso.symm_hom,
    CommHopfAlgCat.val_weilRestrictionCharacterEquiv]
  refine congrArg _ ?_
  rw [Finset.prod_eq_single t, Pi.single_eq_same]
  · rw [← ScalarAut.algebraTensorProductMap_eq_smul, ← AlgHom.comp_apply,
      ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, cosetEmbedding]
  · intro t' _ ht'
    rw [Pi.single_eq_of_ne ht', toMul_zero, GroupLike.val_one, map_one, map_one,
      ← ScalarAut.algebraTensorProductMap_eq_smul, map_one]
  · exact fun h ↦ absurd (Finset.mem_univ t) h

variable [Algebra.IsSeparable K L]

/-- **The absolute roots of a Weil restriction.** The roots of `Res_{L/K} T` in `Res_{L/K} G` are
the families of characters of `T` concentrated at one coset, with a root of `T` in `G` as value
there. -/
theorem weilRestrictionCharacterEquiv_mem_absoluteRoots_iff
    [DecidableEq (Field.absoluteGaloisGroup K ⧸ U)]
    {x : Field.absoluteGaloisGroup K ⧸ U →
      CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj T)} :
    weilRestrictionCharacterEquiv σ hU T s x ∈ HopfIdeal.absoluteRoots
        (H := .of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K)
        (torus_quotient_weilRestriction K hT) ↔
      ∃ t, ∃ α ∈ T.absoluteRoots hT, Pi.single t α = x := by
  have := Algebra.IsFiniteSplit.finite_algHom K (AlgebraicClosure K) L
  have := CommHopfAlgCat.isIso_iteratedTensorProductDesc_conjugateProjection K L
    (AlgebraicClosure K) H.obj
  rw [mem_absoluteRoots_iff]
  refine (CommHopfAlgCat.mem_nontrivialAdjointWeights_iff_exists_factor
    (CommHopfAlgCat.conjugateProjection K L (AlgebraicClosure K) H.obj)
    (characterRestriction_comp_conjugateProjection hT) (factorCharacter_injective T)).trans ?_
  rw [(bijective_cosetEmbedding_comp σ hU s).surjective.exists]
  refine exists_congr fun t ↦ ?_
  rw [(conjugateCharacter hT (cosetEmbedding σ s t)).surjective.exists,
    Additive.toMul.surjective.exists]
  refine exists_congr fun α ↦ and_congr
    (conjugateCharacter_mem_nontrivialAdjointWeights_iff hT _ α) ?_
  rw [factorCharacter_conjugateCharacter σ hU, Additive.toMul.injective.eq_iff,
    (weilRestrictionCharacterEquiv σ hU T s).injective.eq_iff]

/-- **The absolute Weyl group of a Weil restriction** contains the products of the absolute Weyl
groups: a family of elements of the Weyl group of `T` in `G`, indexed by the cosets, acts on the
characters of `Res_{L/K} T` through an element of the Weyl group of `Res_{L/K} T` in
`Res_{L/K} G`. -/
theorem mem_absoluteWeylGroup_weilRestriction
    {w : Field.absoluteGaloisGroup K ⧸ U →
      MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T))}
    (hw : ∀ t, w t ∈ T.absoluteWeylGroup hT)
    {v : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient
      (.of K (Algebra.WeilRestriction K L H.obj)) (T.weilRestriction K)))}
    (hv : ∀ x, v (weilRestrictionCharacterEquiv σ hU T s x).toMul =
      (weilRestrictionCharacterEquiv σ hU T s fun t ↦ .ofMul (w t (x t).toMul)).toMul) :
    v ∈ HopfIdeal.absoluteWeylGroup (H := .of K (Algebra.WeilRestriction K L H))
      (T.weilRestriction K) (torus_quotient_weilRestriction K hT) := by
  classical
  have := Algebra.IsFiniteSplit.finite_algHom K (AlgebraicClosure K) L
  have := CommHopfAlgCat.isIso_iteratedTensorProductDesc_conjugateProjection K L
    (AlgebraicClosure K) H.obj
  have h (τ : L →ₐ[K] AlgebraicClosure K) : ∃ u ∈ BialgHom.weylGroup (factorRestriction hT τ)
      (factorRestriction_surjective hT τ),
      ∀ y, v (factorCharacter K T τ y) = factorCharacter K T τ (u y) := by
    obtain ⟨t, rfl⟩ := (bijective_cosetEmbedding_comp σ hU s).surjective τ
    refine ⟨_, conj_conjugateCharacter_mem_weylGroup hT (cosetEmbedding σ s t) (hw t), fun y ↦ ?_⟩
    obtain ⟨χ, rfl⟩ := (conjugateCharacter hT (cosetEmbedding σ s t)).surjective y
    obtain ⟨χ, rfl⟩ := Additive.toMul.surjective χ
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
      ← toMul_ofMul (w t χ.toMul), factorCharacter_conjugateCharacter σ hU,
      factorCharacter_conjugateCharacter σ hU, hv]
    congr 2
    funext t'
    rcases eq_or_ne t' t with rfl | ht
    · simp
    · simp [Pi.single_eq_of_ne ht]
  choose u hu huv using h
  rw [absoluteWeylGroup_def]
  exact CommHopfAlgCat.mem_weylGroup_of_forall_factor
    (CommHopfAlgCat.conjugateProjection K L (AlgebraicClosure K) H.obj) _ _
    (characterRestriction_comp_conjugateProjection hT) hu huv

end Main

end TauCeti.HopfIdeal
