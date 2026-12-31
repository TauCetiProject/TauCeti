/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

/-!
# Absolute roots and extension of the ground field

Let `T` be a torus in an affine group `G` of finite type over a field `k`, and let `K / k` be a
field extension. An embedding `φ` over `k` of the algebraic closure of `k` in that of `K` identifies
the characters of `T` with those of `T_K` (`TauCeti.HopfIdeal.characterBaseChangeEquiv`). This file
shows that this identification matches the absolute roots, and carries the absolute Weyl group of
`T` in `G` into that of `T_K` in `G_K`.

## Main results

* `TauCeti.HopfIdeal.characterBaseChangeEquiv_mem_absoluteRoots_iff`: the identification of the
  characters matches the absolute roots.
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

variable (K H) in
/-- The group over the algebraic closure of `K`, extended through the algebraic closure of `k` or
through `K`. -/
private noncomputable abbrev towerEquiv [Algebra (AlgebraicClosure k) (AlgebraicClosure K)]
    [IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K)] :
    AlgebraicClosure K ⊗[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] H.obj) ≃ₐc[AlgebraicClosure K]
      AlgebraicClosure K ⊗[K] (K ⊗[k] H.obj) :=
  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k (AlgebraicClosure k) H.obj
      (AlgebraicClosure K)).trans
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H.obj (AlgebraicClosure K)).symm

variable (K) in
/-- The base change of `T` to the algebraic closure of `K`, directly or as the closed subgroup `T_K`
of `G_K`. -/
private noncomputable def quotientTowerEquiv :
    AlgebraicClosure K ⊗[k] CommHopfAlgCat.quotient H.obj T ≃ₐc[AlgebraicClosure K]
      AlgebraicClosure K ⊗[K] CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := K) H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T) :=
  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K
      (CommHopfAlgCat.quotient H.obj T) (AlgebraicClosure K)).symm.trans
    (CommHopfAlgCat.ofIso (CommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure K) |>.mapIso
      (CommHopfAlgCat.quotientBaseChangeIso (K := K) T).symm))

private theorem quotientTowerEquiv_apply
    (y : AlgebraicClosure K ⊗[k] CommHopfAlgCat.quotient H.obj T) :
    T.quotientTowerEquiv K y =
      (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.quotientBaseChangeIso (K := K) T).inv).hom
        ((Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K (CommHopfAlgCat.quotient H.obj T)
          (AlgebraicClosure K)).symm y) := by
  rw [quotientTowerEquiv, BialgEquiv.trans_apply, CommHopfAlgCat.ofIso_apply, Functor.mapIso_hom,
    CommHopfAlgCat.baseChangeFunctor_map, Iso.symm_hom]

/-- Restriction to the torus over the algebraic closure of `K` does not depend on whether `G` is
extended through `K`. -/
private theorem map_mkQuotient_baseChangeTowerBialgEquiv_symm
    (y : AlgebraicClosure K ⊗[k] H.obj) :
    Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure K) (AlgebraicClosure K))
        (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.baseChange (K := K) H.obj)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)).hom
        ((Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H.obj
          (AlgebraicClosure K)).symm y) =
      T.quotientTowerEquiv K
        (Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure K) (AlgebraicClosure K))
          (CommHopfAlgCat.mkQuotient H.obj T).hom y) := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a h =>
    have hq : (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.baseChange (K := K) H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)).hom (1 ⊗ₜ h) =
        (CommHopfAlgCat.quotientBaseChangeIso (K := K) T).inv.hom
          (1 ⊗ₜ (CommHopfAlgCat.mkQuotient H.obj T).hom h) := by
      have h' := congrArg (fun f ↦ f.hom (1 ⊗ₜ h)) ((Iso.eq_comp_inv _).mpr
        (CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom (K := K) T))
      simpa using h'
    rw [Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul,
      Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.map_tmul, hq,
      quotientTowerEquiv_apply, Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul,
      CommHopfAlgCat.baseChangeMap_apply_tmul]

/-- For `T` of multiplicative type, the restriction from `G_K` to `T_K`, in terms of characters, is
the extension of coefficients along `φ` of the restriction from `G` to `T`. -/
private theorem characterRestriction_towerEquiv_one_tmul
    (hT : multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T))
    (hT' : multiplicativeTypeCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)))
    (φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K) (x : AlgebraicClosure k ⊗[k] H.obj) :
    letI : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
    haveI : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
    (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.baseChange (K := K) H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) T)).hom.characterRestriction
        hT'.span_groupLike_algebraicClosure_eq_top (towerEquiv K H (1 ⊗ₜ x)) =
      MonoidAlgebra.domCongr (AlgebraicClosure K) (AlgebraicClosure K)
        (T.characterBaseChangeEquiv hT φ)
        (MonoidAlgebra.mapAlgHom _ (Algebra.ofId (AlgebraicClosure k) (AlgebraicClosure K))
          ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
            hT.span_groupLike_algebraicClosure_eq_top x)) := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
  -- The structure map of the algebra structure just defined is `φ`.
  have hφ : IsScalarTower.toAlgHom k (AlgebraicClosure k) (AlgebraicClosure K) = φ :=
    AlgHom.ext fun _ ↦ rfl
  have hspan := hT.span_groupLike_algebraicClosure_eq_top
  have hb : T.characterBaseChangeEquiv hT φ =
      (groupLikeScalarTowerEquiv hspan).trans (T.quotientTowerEquiv K).mapGroupLike := by
    ext χ
    rw [characterBaseChangeEquiv_apply, CommHopfAlgCat.val_geometricCharacterMap,
      CommHopfAlgCat.val_geometricCharacterBaseChange, MulEquiv.trans_apply,
      BialgEquiv.val_mapGroupLike, val_groupLikeScalarTowerEquiv, hφ,
      quotientTowerEquiv_apply]
  rw [BialgEquiv.trans_apply, TensorProduct.baseChangeTowerBialgEquiv_one_tmul]
  refine (BialgHom.characterRestriction_eq_domCongr_of_map_eq
    (span_groupLike_eq_top_of_scalarTower hspan) _ (T.quotientTowerEquiv K)
    (T.map_mkQuotient_baseChangeTowerBialgEquiv_symm _)).trans ?_
  rw [BialgHom.characterRestriction_baseChange _ hspan, hb,
    ← MonoidAlgebra.trans_domCongr_domCongr, AlgEquiv.trans_apply]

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
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
  rw [mem_absoluteRoots_iff, mem_absoluteRoots_iff, toMul_ofMul, toMul_ofMul,
    ← Derivation.nontrivialAdjointWeights_comp_bialgEquiv (towerEquiv K H)]
  exact Derivation.apply_mem_nontrivialAdjointWeights_iff_of_baseChange _ _ _
    (T.characterRestriction_towerEquiv_one_tmul _
      ((hT.quotient_baseChangeHopfIdeal K).multiplicativeType K _) φ)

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
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
  rw [absoluteWeylGroup_def] at hw ⊢
  rw [← BialgHom.mem_weylGroup_comp_bialgEquiv_iff _ (towerEquiv K H)]
  exact BialgHom.conj_mem_weylGroup_of_baseChange _ _ _
    (T.characterRestriction_towerEquiv_one_tmul _
      ((hT.quotient_baseChangeHopfIdeal K).multiplicativeType K _) φ) hw

end TauCeti.HopfIdeal
