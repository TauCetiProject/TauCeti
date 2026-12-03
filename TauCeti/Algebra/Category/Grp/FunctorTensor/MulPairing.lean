/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.Algebra.Category.Grp.FunctorTensor
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Structural isomorphisms and ring multiplication pairings for objectwise tensor products

This file equips `CategoryTheory.objectwiseTensor` on `C ⥤ AddCommGrpCat` with its associativity
and commutativity natural isomorphisms, shows that `CategoryTheory.Functor.HasFlatValues` is
closed under objectwise tensor products, and constructs the multiplication pairing
`CategoryTheory.Functor.mulPairing` for any ring-valued functor `Φ : C ⥤ RingCat`.

## Main definitions and results

* `CategoryTheory.objectwiseTensor.instHasFlatValues`: closure of `HasFlatValues` under `⊗`.
* `CategoryTheory.objectwiseTensor.hom_ext₃`: triple-tensor extensionality out of `(M ⊗ N) ⊗ K`.
* `CategoryTheory.objectwiseTensor.assoc`, `CategoryTheory.objectwiseTensor.assoc_hom_app_tmul`,
  `CategoryTheory.objectwiseTensor.assoc_inv_app_tmul`,
  `CategoryTheory.objectwiseTensor.assoc_naturality`: associativity isomorphism
  `(M ⊗ N) ⊗ K ≅ M ⊗ (N ⊗ K)`, its pure-tensor evaluations, and naturality.
* `CategoryTheory.objectwiseTensor.comm`, `CategoryTheory.objectwiseTensor.comm_hom_app_tmul`,
  `CategoryTheory.objectwiseTensor.comm_inv_app_tmul`,
  `CategoryTheory.objectwiseTensor.comm_naturality`: symmetry isomorphism `M ⊗ N ≅ N ⊗ M`, its
  pure-tensor evaluations, and naturality.
* `CategoryTheory.Functor.mulPairing`, `CategoryTheory.Functor.mulPairing_app_tmul`,
  `CategoryTheory.Functor.mulPairing_naturality`, `CategoryTheory.Functor.whiskerLeft_mulPairing`,
  `CategoryTheory.Functor.mulPairing_assoc`, `CategoryTheory.Functor.comm_comp_mulPairing`:
  multiplication pairing `(Φ ⋙ U) ⊗ (Φ ⋙ U) ⟶ Φ ⋙ U` for `Φ : C ⥤ RingCat` (with
  `U := forget₂ RingCat AddCommGrpCat`), its evaluation, naturality, restriction compatibility,
  associativity, and commutativity for `C ⥤ CommRingCat`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `e4a38e1fd292c45690e455458c58cca52d646a87`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/Hodge/Site.lean` (`CategoryTheory.Functor.mulPairing`), generalized here from
  `AlgCat k` to `RingCat` together with the structural isomorphisms of `objectwiseTensor`.
-/

public section

open CategoryTheory TensorProduct

universe w v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

local notation "T" => objectwiseTensor C

namespace objectwiseTensor

variable {M M' N N' K K' L : C ⥤ AddCommGrpCat.{w}}

/-- The objectwise tensor product of two functors with flat values has flat values. -/
instance instHasFlatValues (M N : C ⥤ AddCommGrpCat.{w}) [M.HasFlatValues] [N.HasFlatValues] :
    (((T).obj M).obj N).HasFlatValues where
  flat c := by
    have : Module.Flat ℤ (M.obj c) := Functor.HasFlatValues.flat c
    have : Module.Flat ℤ (N.obj c) := Functor.HasFlatValues.flat c
    convert Module.Flat.instTensorProduct (R := ℤ) (S := ℤ) (M := M.obj c) (N := N.obj c)
    · rfl
    · rfl
    · exact heq_of_eq (Subsingleton.elim _ _)

/-- Two maps out of `(M ⊗ N) ⊗ K` agree if they agree on pure triple tensors. -/
lemma hom_ext₃ {f g : ((T).obj (((T).obj M).obj N)).obj K ⟶ L}
    (h : ∀ (c : C) (m : M.obj c) (n : N.obj c) (k : K.obj c),
      f.app c (show (((T).obj (((T).obj M).obj N)).obj K).obj c
        from (show (((T).obj M).obj N).obj c from m ⊗ₜ n) ⊗ₜ k) =
      g.app c (show (((T).obj (((T).obj M).obj N)).obj K).obj c
        from (show (((T).obj M).obj N).obj c from m ⊗ₜ n) ⊗ₜ k)) :
    f = g :=
  NatTrans.ext (funext fun c ↦
    AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective
      (TensorProduct.ext_threefold (h c))))

/-- The associativity isomorphism `(M ⊗ N) ⊗ K ≅ M ⊗ (N ⊗ K)` for objectwise tensor products. -/
noncomputable def assoc (M N K : C ⥤ AddCommGrpCat.{w}) :
    ((T).obj (((T).obj M).obj N)).obj K ≅ ((T).obj M).obj (((T).obj N).obj K) :=
  NatIso.ofComponents
    (fun c ↦ (TensorProduct.assoc ℤ (M.obj c) (N.obj c) (K.obj c)).toAddEquiv.toAddCommGrpIso)
    fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective
      (TensorProduct.ext_threefold fun _ _ _ ↦ rfl))

/-- Evaluation of `(assoc M N K).hom` on a pure triple tensor. -/
@[simp]
lemma assoc_hom_app_tmul (M N K : C ⥤ AddCommGrpCat.{w}) (c : C)
    (m : M.obj c) (n : N.obj c) (k : K.obj c) :
    ((assoc M N K).hom.app c) (show (((T).obj (((T).obj M).obj N)).obj K).obj c
        from (show (((T).obj M).obj N).obj c from m ⊗ₜ n) ⊗ₜ k) =
      (show (((T).obj M).obj (((T).obj N).obj K)).obj c
        from m ⊗ₜ (show (((T).obj N).obj K).obj c from n ⊗ₜ k)) :=
  TensorProduct.assoc_tmul m n k

/-- Evaluation of `(assoc M N K).inv` on a pure triple tensor. -/
@[simp]
lemma assoc_inv_app_tmul (M N K : C ⥤ AddCommGrpCat.{w}) (c : C)
    (m : M.obj c) (n : N.obj c) (k : K.obj c) :
    ((assoc M N K).inv.app c) (show (((T).obj M).obj (((T).obj N).obj K)).obj c
        from m ⊗ₜ (show (((T).obj N).obj K).obj c from n ⊗ₜ k)) =
      (show (((T).obj (((T).obj M).obj N)).obj K).obj c
        from (show (((T).obj M).obj N).obj c from m ⊗ₜ n) ⊗ₜ k) :=
  TensorProduct.assoc_symm_tmul m n k

/-- Naturality of `assoc` in all three variables. -/
lemma assoc_naturality (α : M ⟶ M') (β : N ⟶ N') (γ : K ⟶ K') :
    (((T).map (((T).map α).app N ≫ ((T).obj M').map β)).app K ≫
      ((T).obj (((T).obj M').obj N')).map γ) ≫ (assoc M' N' K').hom =
      (assoc M N K).hom ≫ (((T).map α).app (((T).obj N).obj K) ≫
        ((T).obj M').map (((T).map β).app K ≫ ((T).obj N').map γ)) :=
  hom_ext₃ fun c m n k ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, map_app_app_tmul, NatTrans.comp_app,
      ConcreteCategory.comp_apply, map_app_app_tmul, obj_map_app_tmul, obj_map_app_tmul,
      assoc_hom_app_tmul, NatTrans.comp_app, ConcreteCategory.comp_apply, assoc_hom_app_tmul,
      NatTrans.comp_app, ConcreteCategory.comp_apply, map_app_app_tmul, obj_map_app_tmul,
      NatTrans.comp_app, ConcreteCategory.comp_apply, map_app_app_tmul, obj_map_app_tmul]

/-- The symmetry isomorphism `M ⊗ N ≅ N ⊗ M` for objectwise tensor products. -/
noncomputable def comm (M N : C ⥤ AddCommGrpCat.{w}) : ((T).obj M).obj N ≅ ((T).obj N).obj M :=
  NatIso.ofComponents
    (fun c ↦ (TensorProduct.comm ℤ (M.obj c) (N.obj c)).toAddEquiv.toAddCommGrpIso)
    fun _ ↦ AddCommGrpCat.tensor_hom_ext fun _ _ ↦ rfl

/-- Evaluation of `(comm M N).hom` on a pure tensor. -/
@[simp]
lemma comm_hom_app_tmul (M N : C ⥤ AddCommGrpCat.{w}) (c : C) (m : M.obj c) (n : N.obj c) :
    ((comm M N).hom.app c) (show (((T).obj M).obj N).obj c from m ⊗ₜ n) =
      (show (((T).obj N).obj M).obj c from n ⊗ₜ m) :=
  TensorProduct.comm_tmul ℤ (M.obj c) (N.obj c) m n

/-- Evaluation of `(comm M N).inv` on a pure tensor. -/
@[simp]
lemma comm_inv_app_tmul (M N : C ⥤ AddCommGrpCat.{w}) (c : C) (n : N.obj c) (m : M.obj c) :
    ((comm M N).inv.app c) (show (((T).obj N).obj M).obj c from n ⊗ₜ m) =
      (show (((T).obj M).obj N).obj c from m ⊗ₜ n) :=
  TensorProduct.comm_symm_tmul ℤ (M.obj c) (N.obj c) m n

/-- Naturality of `comm` in both variables. -/
lemma comm_naturality (α : M ⟶ M') (β : N ⟶ N') :
    (((T).map α).app N ≫ ((T).obj M').map β) ≫ (comm M' N').hom =
      (comm M N).hom ≫ (((T).map β).app M ≫ ((T).obj N').map α) :=
  hom_ext fun c m n ↦ by
    have hL : ((((T).map α).app N ≫ ((T).obj M').map β) ≫ (comm M' N').hom).app c
        (show (((T).obj M).obj N).obj c from m ⊗ₜ n) =
        (show (((T).obj N').obj M').obj c from β.app c n ⊗ₜ α.app c m) := by
      rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, map_app_app_tmul, obj_map_app_tmul, comm_hom_app_tmul]
    have hR : ((comm M N).hom ≫ (((T).map β).app M ≫ ((T).obj N').map α)).app c
        (show (((T).obj M).obj N).obj c from m ⊗ₜ n) =
        (show (((T).obj N').obj M').obj c from β.app c n ⊗ₜ α.app c m) := by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, comm_hom_app_tmul, NatTrans.comp_app,
        ConcreteCategory.comp_apply, map_app_app_tmul, obj_map_app_tmul]
    exact hL.trans hR.symm

end objectwiseTensor

namespace Functor

local notation "U" => forget₂ RingCat AddCommGrpCat

/-- For `Φ : C ⥤ RingCat`, the multiplication pairing `(Φ ⋙ U) ⊗ (Φ ⋙ U) ⟶ Φ ⋙ U` in
`C ⥤ AddCommGrpCat` sending `a ⊗ₜ b` to `a * b`. -/
noncomputable def mulPairing (Φ : C ⥤ RingCat.{w}) :
    ((T).obj (Φ ⋙ U)).obj (Φ ⋙ U) ⟶ Φ ⋙ U where
  app c := AddCommGrpCat.ofHom (LinearMap.mul' ℤ (Φ.obj c)).toAddMonoidHom
  naturality _ _ f := AddCommGrpCat.tensor_hom_ext fun (a b : Φ.obj _) ↦
    (map_mul (Φ.map f).hom a b).symm

/-- Evaluation of `Φ.mulPairing` on a pure tensor is ring multiplication. -/
lemma mulPairing_app_tmul (Φ : C ⥤ RingCat.{w}) (c : C) (a b : Φ.obj c) :
    (Φ.mulPairing.app c) (show (((T).obj (Φ ⋙ U)).obj (Φ ⋙ U)).obj c from a ⊗ₜ b) = a * b :=
  LinearMap.mul'_apply (R := ℤ) (A := Φ.obj c)

/-- Naturality of `mulPairing` with respect to natural transformations of ring-valued functors. -/
lemma mulPairing_naturality {Φ Ψ : C ⥤ RingCat.{w}} (η : Φ ⟶ Ψ) :
    (((T).map (Functor.whiskerRight η U)).app (Φ ⋙ U) ≫
      ((T).obj (Ψ ⋙ U)).map (Functor.whiskerRight η U)) ≫ Ψ.mulPairing =
      Φ.mulPairing ≫ Functor.whiskerRight η U :=
  objectwiseTensor.hom_ext fun c (a b : Φ.obj c) ↦ by
    have hL : ((((T).map (Functor.whiskerRight η U)).app (Φ ⋙ U) ≫
        ((T).obj (Ψ ⋙ U)).map (Functor.whiskerRight η U)) ≫ Ψ.mulPairing).app c
        (show (((T).obj (Φ ⋙ U)).obj (Φ ⋙ U)).obj c from a ⊗ₜ b) =
        (η.app c).hom a * (η.app c).hom b := by
      rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, objectwiseTensor.map_app_app_tmul,
        objectwiseTensor.obj_map_app_tmul, Functor.whiskerRight_app, mulPairing_app_tmul]
      rfl
    have hR : (Φ.mulPairing ≫ Functor.whiskerRight η U).app c
        (show (((T).obj (Φ ⋙ U)).obj (Φ ⋙ U)).obj c from a ⊗ₜ b) = (η.app c).hom (a * b) := by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, mulPairing_app_tmul,
        Functor.whiskerRight_app]
      rfl
    exact hL.trans ((map_mul (η.app c).hom a b).symm.trans hR.symm)

/-- Restricting `mulPairing` along a functor `φ : C' ⥤ C` gives `mulPairing` of `φ ⋙ Φ`. -/
lemma whiskerLeft_mulPairing {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
    (Φ : C ⥤ RingCat.{w}) : φ.whiskerLeft Φ.mulPairing = (φ ⋙ Φ).mulPairing :=
  NatTrans.ext (funext fun c ↦ AddCommGrpCat.tensor_hom_ext fun (a b : Φ.obj (φ.obj c)) ↦
    (mulPairing_app_tmul Φ (φ.obj c) a b).trans (mulPairing_app_tmul (φ ⋙ Φ) c a b).symm)

/-- Associativity of `mulPairing` with respect to `objectwiseTensor.assoc`. -/
lemma mulPairing_assoc (Φ : C ⥤ RingCat.{w}) :
    ((T).map Φ.mulPairing).app (Φ ⋙ U) ≫ Φ.mulPairing =
      (objectwiseTensor.assoc (Φ ⋙ U) (Φ ⋙ U) (Φ ⋙ U)).hom ≫
        ((T).obj (Φ ⋙ U)).map Φ.mulPairing ≫ Φ.mulPairing :=
  objectwiseTensor.hom_ext₃ fun c (a b d : Φ.obj c) ↦ by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, objectwiseTensor.map_app_app_tmul,
      mulPairing_app_tmul, mulPairing_app_tmul, NatTrans.comp_app, ConcreteCategory.comp_apply,
      objectwiseTensor.assoc_hom_app_tmul, NatTrans.comp_app, ConcreteCategory.comp_apply,
      objectwiseTensor.obj_map_app_tmul, mulPairing_app_tmul, mulPairing_app_tmul]
    exact mul_assoc a b d

/-- For `Φ : C ⥤ CommRingCat`, `mulPairing` is symmetric with respect to `objectwiseTensor.comm`. -/
lemma comm_comp_mulPairing (Φ : C ⥤ CommRingCat.{w}) :
    (objectwiseTensor.comm (Φ ⋙ forget₂ CommRingCat.{w} RingCat.{w} ⋙ U)
        (Φ ⋙ forget₂ CommRingCat.{w} RingCat.{w} ⋙ U)).hom ≫
      (Φ ⋙ forget₂ CommRingCat.{w} RingCat.{w}).mulPairing =
      (Φ ⋙ forget₂ CommRingCat.{w} RingCat.{w}).mulPairing :=
  objectwiseTensor.hom_ext fun c (a b : Φ.obj c) ↦ by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, objectwiseTensor.comm_hom_app_tmul,
      mulPairing_app_tmul, mulPairing_app_tmul]
    exact mul_comm b a

end Functor

end CategoryTheory
