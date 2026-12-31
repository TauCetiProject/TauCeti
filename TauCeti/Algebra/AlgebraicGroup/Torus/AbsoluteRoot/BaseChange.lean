/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

/-!
# Absolute roots and extension of the ground field

Let `T` be a torus in an affine group `G` of finite type over a field `k`, and let `K / k` be a
field extension. An embedding `φ` over `k` of the algebraic closure of `k` in that of `K` identifies
the characters of `T` with those of `T_K` (`TauCeti.HopfIdeal.characterBaseChangeEquiv`). This file
shows that this identification is Galois equivariant, matches the absolute roots, and carries the
absolute Weyl group of `T` in `G` into that of `T_K` in `G_K`. The identification of the characters
and its equivariance hold for every closed subgroup `T` of multiplicative type.

## Main definitions

* `TauCeti.HopfIdeal.characterBaseChangeEquiv`: the isomorphism between the characters of `T` and of
  `T_K` given by `φ`.

## Main results

* `TauCeti.HopfIdeal.characterBaseChangeEquiv_smul`: it is Galois equivariant.
* `TauCeti.HopfIdeal.characterBaseChangeEquiv_comp_toAlgEquiv`: its dependence on `φ`.
* `TauCeti.HopfIdeal.characterBaseChangeEquiv_mem_absoluteRoots_iff`: it matches the absolute roots.
* `TauCeti.HopfIdeal.conj_characterBaseChangeEquiv_mem_absoluteWeylGroup`: it carries the absolute
  Weyl group into the absolute Weyl group.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  (T : HopfIdeal k H.obj)

section Characters

variable (hT : multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
  (φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K)

/-- **The characters of `T` and of `T_K` are the same**, for a closed subgroup `T` of multiplicative
type, through extension of coefficients along an embedding `φ` of the algebraic closures. -/
noncomputable def characterBaseChangeEquiv :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T) ≃*
      CommHopfAlgCat.geometricCharacterGroup
        (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := K) H.obj)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)) :=
  (CommHopfAlgCat.geometricCharacterBaseChangeEquiv
    hT.span_groupLike_algebraicClosure_eq_top φ).trans
    (MulEquiv.toAdditive.symm (CommHopfAlgCat.additiveCharacterLinearEquiv
      (CommHopfAlgCat.quotientBaseChangeIso (K := K) T).symm).toAddEquiv)

/-- The isomorphism between the characters of `T` and of `T_K` is that between the characters of `T`
and of the base change of `T`, up to the identification of the base change of `T` with the closed
subgroup `T_K` of `G_K`. -/
theorem characterBaseChangeEquiv_apply
    (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :
    T.characterBaseChangeEquiv hT φ χ =
      CommHopfAlgCat.geometricCharacterMap (CommHopfAlgCat.quotientBaseChangeIso (K := K) T).inv
        (CommHopfAlgCat.geometricCharacterBaseChangeEquiv
          hT.span_groupLike_algebraicClosure_eq_top φ χ) := by
  rw [characterBaseChangeEquiv, MulEquiv.trans_apply]
  simp [MulEquiv.toAdditive]

/-- **The identification of the characters of `T` and of `T_K` is Galois equivariant**: an element
`σ` of the absolute Galois group of `K` acts on the characters of `T_K` as its restriction along `φ`
acts on those of `T`. -/
theorem characterBaseChangeEquiv_smul (σ : Field.absoluteGaloisGroup K)
    (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :
    T.characterBaseChangeEquiv hT φ (Field.absoluteGaloisGroup.mapOfProlongation φ σ • χ) =
      σ • T.characterBaseChangeEquiv hT φ χ := by
  rw [characterBaseChangeEquiv_apply, characterBaseChangeEquiv_apply,
    CommHopfAlgCat.geometricCharacterBaseChangeEquiv_smul,
    CommHopfAlgCat.geometricCharacterMap_smul]

/-- **Dependence on the embedding of algebraic closures**: precomposing `φ` with an element `γ` of
the absolute Galois group of `k` amounts to acting by `γ` first. -/
theorem characterBaseChangeEquiv_comp_toAlgEquiv (γ : Field.absoluteGaloisGroup k)
    (χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)) :
    T.characterBaseChangeEquiv (K := K) hT
        (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom) χ =
      T.characterBaseChangeEquiv hT φ (γ • χ) := by
  rw [characterBaseChangeEquiv_apply, characterBaseChangeEquiv_apply,
    CommHopfAlgCat.geometricCharacterBaseChangeEquiv_comp_toAlgEquiv]

end Characters

section Tower

variable [Algebra (AlgebraicClosure k) (AlgebraicClosure K)]
  [IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K)]

variable (K H) in
/-- The group over the algebraic closure of `K`, extended through the algebraic closure of `k` or
through `K`. -/
private noncomputable abbrev towerEquiv :
    AlgebraicClosure K ⊗[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] H.obj) ≃ₐc[AlgebraicClosure K]
      AlgebraicClosure K ⊗[K] (K ⊗[k] H.obj) :=
  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k (AlgebraicClosure k) H.obj
      (AlgebraicClosure K)).trans
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H.obj (AlgebraicClosure K)).symm

/-- For `T` of multiplicative type, the restriction from `G_K` to `T_K`, in terms of characters, is
the extension of coefficients of the restriction from `G` to `T`. -/
private theorem characterRestriction_towerEquiv_one_tmul
    (hT : multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
    (hT' : multiplicativeTypeCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)))
    (x : AlgebraicClosure k ⊗[k] H.obj) :
    (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.baseChange (K := K) H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)).hom.characterRestriction
        hT'.span_groupLike_algebraicClosure_eq_top (towerEquiv K H (1 ⊗ₜ x)) =
      MonoidAlgebra.domCongr (AlgebraicClosure K) (AlgebraicClosure K)
        (T.characterBaseChangeEquiv hT
          (IsScalarTower.toAlgHom k (AlgebraicClosure k) (AlgebraicClosure K)))
        (MonoidAlgebra.mapAlgHom _ (Algebra.ofId (AlgebraicClosure k) (AlgebraicClosure K))
          ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
            hT.span_groupLike_algebraicClosure_eq_top x)) := by
  let ι := (CommHopfAlgCat.quotientBaseChangeIso (K := K) T).symm
  let b := (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K
      (CommHopfAlgCat.quotient H.obj T) (AlgebraicClosure K)).symm.trans
    (CommHopfAlgCat.ofIso (CommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure K) |>.mapIso ι))
  have hspan := hT.span_groupLike_algebraicClosure_eq_top
  have hb : T.characterBaseChangeEquiv hT
      (IsScalarTower.toAlgHom k (AlgebraicClosure k) (AlgebraicClosure K)) =
      (groupLikeScalarTowerEquiv hspan).trans b.mapGroupLike := by
    ext χ
    rw [characterBaseChangeEquiv_apply, CommHopfAlgCat.val_geometricCharacterMap,
      CommHopfAlgCat.val_geometricCharacterBaseChangeEquiv, MulEquiv.trans_apply,
      BialgEquiv.val_mapGroupLike, val_groupLikeScalarTowerEquiv]
    rfl
  -- Restriction to the torus over the algebraic closure of `K` does not depend on whether `G` is
  -- extended through `K`.
  have h (y : AlgebraicClosure K ⊗[k] H.obj) :
      Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure K) (AlgebraicClosure K))
          (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.baseChange (K := K) H.obj)
            (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)).hom
          ((Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H.obj
            (AlgebraicClosure K)).symm y) =
        b (Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure K) (AlgebraicClosure K))
          (CommHopfAlgCat.mkQuotient H.obj T).hom y) := by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a h =>
      have hq : (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.baseChange (K := K) H.obj)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)).hom (1 ⊗ₜ h) =
          ι.hom.hom (1 ⊗ₜ (CommHopfAlgCat.mkQuotient H.obj T).hom h) := by
        have h' := congrArg (fun f ↦ f.hom (1 ⊗ₜ h)) ((Iso.eq_comp_inv _).mpr
          (CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom (K := K) T))
        simpa [ι] using h'
      rw [Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul,
        Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.map_tmul, hq,
        BialgEquiv.trans_apply, Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul]
      exact (CommHopfAlgCat.baseChangeMap_apply_tmul ι.hom a _).symm
  rw [BialgEquiv.trans_apply, TensorProduct.baseChangeTowerBialgEquiv_one_tmul]
  refine (BialgHom.characterRestriction_apply_of_comp_eq
    (span_groupLike_eq_top_of_scalarTower hspan) _
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H.obj
      (AlgebraicClosure K)).symm.toBialgHom b h _).trans ?_
  rw [BialgHom.characterRestriction_baseChange _ hspan, hb,
    ← MonoidAlgebra.trans_domCongr_domCongr, AlgEquiv.trans_apply]

end Tower

variable (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
  (φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K)

/-- **The identification of the characters of `T` and of `T_K` matches the absolute roots.** -/
@[simp]
theorem characterBaseChangeEquiv_mem_absoluteRoots_iff
    {χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T)} :
    Additive.ofMul (T.characterBaseChangeEquiv (hT.multiplicativeType k _) φ χ) ∈
        absoluteRoots (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T) (hT.quotient_baseChangeHopfIdeal K) ↔
      Additive.ofMul χ ∈ T.absoluteRoots hT := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  rw [mem_absoluteRoots_iff, mem_absoluteRoots_iff, toMul_ofMul, toMul_ofMul,
    ← Derivation.nontrivialAdjointWeights_comp_bialgEquiv (towerEquiv K H)]
  exact Derivation.apply_mem_nontrivialAdjointWeights_iff_of_baseChange _ _ _
    (T.characterRestriction_towerEquiv_one_tmul (hT.multiplicativeType k _)
      ((hT.quotient_baseChangeHopfIdeal K).multiplicativeType K _))

/-- **The identification of the characters of `T` and of `T_K` carries the absolute Weyl group of
`T` into that of `T_K`.** -/
theorem conj_characterBaseChangeEquiv_mem_absoluteWeylGroup
    {w : MulAut (CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T))}
    (hw : w ∈ T.absoluteWeylGroup hT) :
    (T.characterBaseChangeEquiv (hT.multiplicativeType k _) φ).symm.trans
        (MulEquiv.trans w (T.characterBaseChangeEquiv (hT.multiplicativeType k _) φ)) ∈
      absoluteWeylGroup (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T) (hT.quotient_baseChangeHopfIdeal K) := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  rw [absoluteWeylGroup_def] at hw ⊢
  rw [← BialgHom.mem_weylGroup_comp_bialgEquiv_iff _ (towerEquiv K H)]
  exact BialgHom.conj_mem_weylGroup_of_baseChange _ _ _
    (T.characterRestriction_towerEquiv_one_tmul (hT.multiplicativeType k _)
      ((hT.quotient_baseChangeHopfIdeal K).multiplicativeType K _)) hw

end TauCeti.HopfIdeal
