/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Prolongation
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

/-!
# Geometric characters under extension of the ground field

Let `G = Spec H` be an affine group over a field `k`, let `K / k` be a field extension, and let
`φ` be an embedding of the algebraic closure of `k` in that of `K` over `k`. Extension of
coefficients along `φ` carries the geometric characters of `G` to those of `G_K`. If `G` is
diagonalizable over the algebraic closure of `k`, this is an isomorphism
(`TauCeti.CommHopfAlgCat.geometricCharacterBaseChangeEquiv`). It intertwines the action of the
absolute Galois group of `K` with that of `k` through restriction along `φ`. Another embedding is
`φ ∘ γ` for an element `γ` of the absolute Galois group of `k`, and this changes the isomorphism by
the action of `γ`.

## Main definitions

* `TauCeti.CommHopfAlgCat.geometricCharacterBaseChangeEquiv`: the isomorphism between the geometric
  characters of `G` and of `G_K` given by `φ`.

## Main results

* `TauCeti.CommHopfAlgCat.geometricCharacterBaseChangeEquiv_smul`: it is Galois equivariant.
* `TauCeti.CommHopfAlgCat.geometricCharacterBaseChangeEquiv_comp_toAlgEquiv`: its dependence on `φ`.
* `TauCeti.CommHopfAlgCat.geometricCharacterMap_geometricCharacterBaseChangeEquiv`: it is natural.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {H L : _root_.CommHopfAlgCat.{u} k}
  (hH : Submodule.span (AlgebraicClosure k)
    (Set.range (GroupLike.val (R := AlgebraicClosure k) (A := AlgebraicClosure k ⊗[k] H))) = ⊤)
  (hL : Submodule.span (AlgebraicClosure k)
    (Set.range (GroupLike.val (R := AlgebraicClosure k) (A := AlgebraicClosure k ⊗[k] L))) = ⊤)
  (φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K)

/-- **The geometric characters of `G` and of `G_K` are the same**, if `G` is diagonalizable over the
algebraic closure of `k`: extension of coefficients along an embedding `φ` of the algebraic
closures. -/
noncomputable def geometricCharacterBaseChangeEquiv :
    geometricCharacterGroup H ≃* geometricCharacterGroup (baseChange (K := K) H) :=
  letI : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  (groupLikeScalarTowerEquiv hH).trans
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H (AlgebraicClosure K)).symm.mapGroupLike

/-- The character of `G_K` attached to `χ` is obtained by applying `φ` to the coefficients
of `χ`. -/
@[simp]
theorem val_geometricCharacterBaseChangeEquiv (χ : geometricCharacterGroup H) :
    (geometricCharacterBaseChangeEquiv hH φ χ).val =
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K H (AlgebraicClosure K)).symm
        (Algebra.TensorProduct.map φ (AlgHom.id k H) χ.val) := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  -- The structure map of the algebra structure just defined is `φ`.
  have hφ : IsScalarTower.toAlgHom k (AlgebraicClosure k) (AlgebraicClosure K) = φ :=
    AlgHom.ext fun _ ↦ rfl
  rw [geometricCharacterBaseChangeEquiv, MulEquiv.trans_apply, BialgEquiv.val_mapGroupLike,
    val_groupLikeScalarTowerEquiv, hφ]

/-- **Extension of characters along `φ` is Galois equivariant**: an element `σ` of the absolute
Galois group of `K` acts on the characters of `G_K` as its restriction along `φ` acts on those
of `G`. -/
@[simp]
theorem geometricCharacterBaseChangeEquiv_smul (σ : Field.absoluteGaloisGroup K)
    (χ : geometricCharacterGroup H) :
    geometricCharacterBaseChangeEquiv hH φ (Field.absoluteGaloisGroup.mapOfProlongation φ σ • χ) =
      σ • geometricCharacterBaseChangeEquiv hH φ χ := by
  apply GroupLike.val_injective
  rw [val_smul, val_geometricCharacterBaseChangeEquiv, val_geometricCharacterBaseChangeEquiv,
    val_smul]
  induction χ.val using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [ScalarAut.smul_add_tensor, map_add, map_add, hx, hy, map_add, map_add,
      ScalarAut.smul_add_tensor]
  | tmul a h =>
    rw [ScalarAut.smul_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul,
      Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul, ScalarAut.smul_tmul]
    -- `val_smul` states the action through `Field.absoluteGaloisGroup` as a type of algebra
    -- automorphisms, which is `Field.absoluteGaloisGroup.toAlgEquiv` by definition.
    exact congrArg (· ⊗ₜ[K] _) (Field.absoluteGaloisGroup.mapOfProlongation_commutes φ σ a)

/-- **Dependence on the embedding of algebraic closures**: precomposing `φ` with an element `γ` of
the absolute Galois group of `k` amounts to acting by `γ` first. -/
theorem geometricCharacterBaseChangeEquiv_comp_toAlgEquiv (γ : Field.absoluteGaloisGroup k)
    (χ : geometricCharacterGroup H) :
    geometricCharacterBaseChangeEquiv (K := K) hH
        (φ.comp (Field.absoluteGaloisGroup.toAlgEquiv γ).toAlgHom) χ =
      geometricCharacterBaseChangeEquiv hH φ (γ • χ) := by
  apply GroupLike.val_injective
  rw [val_geometricCharacterBaseChangeEquiv, val_geometricCharacterBaseChangeEquiv, val_smul]
  congr 1
  induction χ.val using TensorProduct.inductionOn with
  | add x y hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, hx, hy]
  | tmul a h =>
    rw [ScalarAut.smul_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    -- Both sides are `φ (γ a) ⊗ h`, where `val_smul` states the action of `γ` without
    -- `Field.absoluteGaloisGroup.toAlgEquiv`, which is the identity by definition.
    rfl

/-- Extension of characters along `φ` is natural in the group. -/
theorem geometricCharacterMap_geometricCharacterBaseChangeEquiv (f : H ⟶ L)
    (χ : geometricCharacterGroup H) :
    geometricCharacterMap (baseChangeMap (K := K) f) (geometricCharacterBaseChangeEquiv hH φ χ) =
      geometricCharacterBaseChangeEquiv hL φ (geometricCharacterMap f χ) := by
  apply GroupLike.val_injective
  rw [val_geometricCharacterMap, val_geometricCharacterBaseChangeEquiv,
    val_geometricCharacterBaseChangeEquiv, val_geometricCharacterMap]
  induction χ.val using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h =>
    rw [Algebra.TensorProduct.map_tmul,
      Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul, baseChangeMap_apply_tmul,
      baseChangeMap_apply_tmul, baseChangeMap_apply_tmul, Algebra.TensorProduct.map_tmul,
      Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul, AlgHom.id_apply, AlgHom.id_apply]

end TauCeti.CommHopfAlgCat
