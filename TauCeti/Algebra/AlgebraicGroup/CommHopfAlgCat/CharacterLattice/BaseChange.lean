/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Restriction
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

/-!
# Geometric characters under extension of the ground field

Let `G = Spec H` be an affine group over a field `k`, let `K / k` be a field extension, and let
`φ` be an embedding of the algebraic closure of `k` in that of `K` over `k`. Extension of
coefficients along `φ` carries the geometric characters of `G` to those of `G_K`
(`TauCeti.CommHopfAlgCat.geometricCharacterBaseChange`). It intertwines the action of the absolute
Galois group of `K` with that of `k` through restriction along `φ`. Another embedding is `φ ∘ γ` for
an element `γ` of the absolute Galois group of `k`, and this changes the homomorphism by the action
of `γ`. If `G` is diagonalizable over the algebraic closure of `k`, the homomorphism is an
isomorphism (`TauCeti.CommHopfAlgCat.geometricCharacterBaseChangeEquiv`).

## Main definitions

* `TauCeti.CommHopfAlgCat.geometricCharacterBaseChange`: the homomorphism from the geometric
  characters of `G` to those of `G_K` given by `φ`.
* `TauCeti.CommHopfAlgCat.geometricCharacterBaseChangeEquiv`: the same as an isomorphism, for `G`
  diagonalizable over the algebraic closure of `k`.

## Main results

* `TauCeti.CommHopfAlgCat.geometricCharacterBaseChange_injective`: it is injective.
* `TauCeti.CommHopfAlgCat.geometricCharacterBaseChange_smul`: it is Galois equivariant.
* `TauCeti.CommHopfAlgCat.geometricCharacterBaseChange_comp_toAlgEquiv`: its dependence on `φ`.
* `TauCeti.CommHopfAlgCat.geometricCharacterMap_geometricCharacterBaseChange`: it is natural.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {H L : _root_.CommHopfAlgCat.{u} k}
  (φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K)

/-- **Extension of geometric characters** from `G` to `G_K`, along an embedding `φ` of the algebraic
closures. -/
noncomputable def geometricCharacterBaseChange :
    geometricCharacterGroup H →* geometricCharacterGroup (baseChange (K := K) H) :=
  letI : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H
    (AlgebraicClosure K)).symm.mapGroupLike.toMonoidHom.comp groupLikeScalarTowerHom

/-- The character of `G_K` attached to `χ` is obtained by applying `φ` to the coefficients
of `χ`. -/
@[simp]
theorem val_geometricCharacterBaseChange (χ : geometricCharacterGroup H) :
    (geometricCharacterBaseChange φ χ).val =
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H (AlgebraicClosure K)).symm
        (Algebra.TensorProduct.map φ (AlgHom.id k H) χ.val) := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
  -- The structure map of the algebra structure just defined is `φ`.
  have hφ : IsScalarTower.toAlgHom k (AlgebraicClosure k) (AlgebraicClosure K) = φ :=
    AlgHom.ext fun _ ↦ rfl
  rw [geometricCharacterBaseChange, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    BialgEquiv.val_mapGroupLike, val_groupLikeScalarTowerHom, hφ]

/-- Extension of characters along `φ` is injective. -/
theorem geometricCharacterBaseChange_injective :
    Function.Injective (geometricCharacterBaseChange (H := H) φ) := fun χ ψ h ↦ by
  have h := congrArg GroupLike.val h
  rw [val_geometricCharacterBaseChange, val_geometricCharacterBaseChange,
    EmbeddingLike.apply_eq_iff_eq] at h
  -- As a linear map, `Algebra.TensorProduct.map φ (AlgHom.id k H)` is `φ.toLinearMap.rTensor H` by
  -- definition.
  exact GroupLike.val_injective <|
    Module.Flat.rTensor_preserves_injective_linearMap φ.toLinearMap φ.injective h

/-- **Extension of characters along `φ` is Galois equivariant**: an element `σ` of the absolute
Galois group of `K` acts on the characters of `G_K` as its restriction along `φ` acts on those
of `G`. -/
theorem geometricCharacterBaseChange_smul (σ : Field.absoluteGaloisGroup K)
    (χ : geometricCharacterGroup H) :
    geometricCharacterBaseChange φ
        (Field.absoluteGaloisGroup.toAlgEquiv.symm (φ.restrictAbsoluteGaloisGroup σ) • χ) =
      σ • geometricCharacterBaseChange φ χ := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
  let τ := Field.absoluteGaloisGroup.toAlgEquiv σ
  -- The structure map of the algebra structure just defined is `φ`, and the actions of the absolute
  -- Galois groups are those of the algebra automorphisms, by definition.
  have h : groupLikeScalarTowerHom (K := AlgebraicClosure K)
      (Field.absoluteGaloisGroup.toAlgEquiv.symm (φ.restrictAbsoluteGaloisGroup σ) • χ) =
        τ.restrictScalars k • groupLikeScalarTowerHom χ :=
    groupLikeScalarTowerHom_smul _ _ (fun a ↦ (φ.restrictAbsoluteGaloisGroup_commutes σ a).symm) χ
  apply GroupLike.val_injective
  rw [geometricCharacterBaseChange, MonoidHom.comp_apply, MonoidHom.comp_apply, h, val_smul,
    MulEquiv.coe_toMonoidHom, BialgEquiv.val_mapGroupLike, BialgEquiv.val_mapGroupLike,
    ScalarAut.val_smul, ← ScalarAut.algebraTensorProductMap_eq_smul,
    ← ScalarAut.algebraTensorProductMap_eq_smul, AlgEquiv.toAlgHom_restrictScalars,
    TensorProduct.baseChangeTowerBialgEquiv_symm_map]
  -- `val_smul` states the action of `σ` without `Field.absoluteGaloisGroup.toAlgEquiv`,
  -- which is the identity by definition.
  rfl

/-- **Dependence on the embedding of algebraic closures**: precomposing `φ` with an element `γ` of
the absolute Galois group of `k` amounts to acting by `γ` first. -/
theorem geometricCharacterBaseChange_comp_toAlgEquiv (γ : Field.absoluteGaloisGroup k)
    (χ : geometricCharacterGroup H) :
    geometricCharacterBaseChange (K := K)
        (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom) χ =
      geometricCharacterBaseChange φ (γ • χ) := by
  apply GroupLike.val_injective
  rw [val_geometricCharacterBaseChange, val_geometricCharacterBaseChange, val_smul]
  congr 1
  induction χ.val using TensorProduct.inductionOn with
  | add x y hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, hx, hy]
  | tmul a h =>
    rw [ScalarAut.smul_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    -- Both sides are `φ (γ a) ⊗ h`, where `val_smul` states the action of `γ` without
    -- `Field.absoluteGaloisGroup.toAlgEquiv`, which is the identity by definition.
    rfl

/-- Extension of characters along `φ` is natural in the group. -/
theorem geometricCharacterMap_geometricCharacterBaseChange (f : H ⟶ L)
    (χ : geometricCharacterGroup H) :
    geometricCharacterMap (baseChangeMap (K := K) f) (geometricCharacterBaseChange φ χ) =
      geometricCharacterBaseChange φ (geometricCharacterMap f χ) := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
  apply GroupLike.val_injective
  simp only [geometricCharacterBaseChange, geometricCharacterMap_eq_mapGroupLike, hom_baseChangeMap,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, BialgHom.groupLikeScalarTowerHom_mapGroupLike,
    BialgHom.val_mapGroupLike, BialgEquiv.val_mapGroupLike]
  refine (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K L (AlgebraicClosure K)).injective <|
    (DFunLike.congr_fun (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_naturality K
      (AlgebraicClosure K) f.hom) _).trans ?_
  simp [-val_groupLikeScalarTowerHom]

variable (hH : Submodule.span (AlgebraicClosure k)
  (Set.range (GroupLike.val (R := AlgebraicClosure k) (A := AlgebraicClosure k ⊗[k] H))) = ⊤)

/-- **The geometric characters of `G` and of `G_K` are the same**, if `G` is diagonalizable over the
algebraic closure of `k`, by extension along an embedding `φ` of the algebraic closures. -/
noncomputable def geometricCharacterBaseChangeEquiv :
    geometricCharacterGroup H ≃* geometricCharacterGroup (baseChange (K := K) H) :=
  letI : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
  (groupLikeScalarTowerEquiv hH).trans
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H (AlgebraicClosure K)).symm.mapGroupLike

/-- The isomorphism between the characters of `G` and of `G_K` is extension along `φ`. -/
@[simp]
theorem geometricCharacterBaseChangeEquiv_apply (χ : geometricCharacterGroup H) :
    geometricCharacterBaseChangeEquiv φ hH χ = geometricCharacterBaseChange φ χ := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) := .of_algHom φ
  rw [geometricCharacterBaseChangeEquiv, geometricCharacterBaseChange, MulEquiv.trans_apply,
    groupLikeScalarTowerEquiv_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

end TauCeti.CommHopfAlgCat
