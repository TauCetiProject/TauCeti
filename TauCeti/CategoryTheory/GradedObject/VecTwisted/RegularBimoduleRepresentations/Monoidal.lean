/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.RegularBimoduleRepresentations.Basic

/-!
# Monoidal comparison for regular graded bimodules

For a finite group `G` and a field `k`, let `A = k[G]` be the regular algebra object in the
trivially twisted category `VecTwisted k G 1`. This file proves that reconstruction from
finite-dimensional representations is strong monoidal for the native relative tensor product.
On homogeneous representatives its tensorator is
`(u ⊗ e_g) ⊗ₐ (v ⊗ e_h) ↦ (u ⊗ ρ_V(g) v) ⊗ e_(gh)`.

No semisimplicity assumption is used, so the construction also applies when the characteristic
divides the order of `G`.

## References

* C. Douglas, C. Schommer-Pries, N. Snyder, *The balanced tensor product of module categories*,
  Example 3.6 and Remarks 3.5, 3.7.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Examples 9.7.2 and 9.7.4.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj
open CategoryTheory.GradedObject

universe u

namespace TauCeti.VecTwisted.RegularBimoduleRepresentations

variable (k G : Type u) [Field k] [Group G] [Finite G] [DecidableEq G]
section MonoidalComparison

variable {k G}

/-- Morphisms out of a left-associated triple native relative tensor product are determined on
unbalanced representatives. -/
theorem tensorTensorBimod_hom_ext {U V W : FDRep k G}
    {P : Bimod (regularAlgebra k G) (regularAlgebra k G)}
    {f f' : (representationBimodule U ⊗ representationBimodule V) ⊗
        representationBimodule W ⟶ P}
    (h : Bimod.tensorπ (representationBimodule U) (representationBimodule V) ▷
          (representationBimodule W).X ≫
        Bimod.tensorπ (representationBimodule U ⊗ representationBimodule V)
          (representationBimodule W) ≫ f.hom =
      Bimod.tensorπ (representationBimodule U) (representationBimodule V) ▷
          (representationBimodule W).X ≫
        Bimod.tensorπ (representationBimodule U ⊗ representationBimodule V)
          (representationBimodule W) ≫ f'.hom) :
    f = f' := by
  apply Bimod.hom_ext; apply Bimod.tensor_hom_ext
  exact (cancel_epi (Bimod.tensorπ (representationBimodule U)
    (representationBimodule V) ▷ (representationBimodule W).X)).1 h

/-- On the summand of degrees `g` and `h`, the tensor comparison applies `g` to the second
representation. This is the map underlying
`(u ⊗ e_g) ⊗ₐ (v ⊗ e_h) ↦ (u ⊗ ρ_V(g)v) ⊗ e_(gh)`. -/
@[expose] def representationTensorHomogeneous (U V : FDRep k G) (g _h : Additive G) :
    ModuleCat.of k U ⊗ ModuleCat.of k V ⟶
      ModuleCat.of k ((U ⊗ V : FDRep k G) : Type u) :=
  ModuleCat.ofHom <| TensorProduct.map LinearMap.id (V.ρ g.toMul)

omit [Finite G] [DecidableEq G] in
@[simp]
lemma representationTensorHomogeneous_tmul (U V : FDRep k G) (g h : Additive G)
    (u : U) (v : V) :
    (representationTensorHomogeneous U V g h).hom (u ⊗ₜ[k] v) =
      u ⊗ₜ[k] V.ρ g.toMul v := by
  change (TensorProduct.map LinearMap.id (V.ρ g.toMul)) (u ⊗ₜ[k] v) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]

/-- The tensor comparison before imposing the balanced relation, assembled over all pairs of
homogeneous degrees. -/
@[expose] def representationTensorMap (U V : FDRep k G) :
    representationObject U ⊗ representationObject V ⟶ representationObject (U ⊗ V) :=
  ObjectProperty.homMk fun _ ↦ Monoidal.tensorObjDesc fun g h _ ↦
    representationTensorHomogeneous U V g h

/-- The assembled tensor comparison restricts to its defining homogeneous map. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_representationTensorMap (U V : FDRep k G) (g h n : Additive G)
    (hgh : g + h = n) :
    Monoidal.ιTensorObj (representationObject U).obj (representationObject V).obj g h n hgh ≫
        (representationTensorMap U V).hom n = representationTensorHomogeneous U V g h :=
  by
    change Monoidal.ιTensorObj _ _ g h n hgh ≫
      Monoidal.tensorObjDesc (fun i j _ ↦ representationTensorHomogeneous U V i j) = _
    exact Monoidal.ι_tensorObjDesc _ _ _ _

/-- Formula for the unbalanced tensor comparison on a homogeneous pure tensor. -/
@[simp]
lemma representationTensorMap_hom_tmul (U V : FDRep k G) (g h n : Additive G)
    (hgh : g + h = n) (u : U) (v : V) :
    ((representationTensorMap U V).hom n).hom
        (tmul (representationObject U) (representationObject V) hgh u v) =
      u ⊗ₜ[k] V.ρ g.toMul v := by
  rewrite (config := { transparency := .default }) [tmul_def]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    (congrArg (fun f ↦ f.hom (TensorProduct.tmul k u v))
      (ιTensorObj_representationTensorMap U V g h n hgh)).trans
        (representationTensorHomogeneous_tmul U V g h u v)

/-- Before passing to the balanced quotient, the tensor comparison is natural in both
representations. -/
lemma representationTensorMap_natural {U U' V V' : FDRep k G}
    (f : U ⟶ U') (g : V ⟶ V') :
    (representationObjectMap f ⊗ₘ representationObjectMap g) ≫
        representationTensorMap U' V' =
      representationTensorMap U V ≫ representationObjectMap (f ⊗ₘ g) := by
  refine tensor_hom_ext fun i j n hij u v ↦ ?_
  rw [comp_hom_hom_apply, tensorHom_hom_tmul,
    representationTensorMap_hom_tmul, comp_hom_hom_apply,
    representationTensorMap_hom_tmul, representationObjectMap_hom]
  change f.hom.hom.hom u ⊗ₜ[k] V'.ρ i.toMul (g.hom.hom.hom v) =
    (TensorProduct.map f.hom.hom.hom g.hom.hom.hom)
      (u ⊗ₜ[k] V.ρ i.toMul v)
  rw [TensorProduct.map_tmul]
  congr 1
  exact (LinearMap.congr_fun (FDRep.hom_hom_hom_comm g i.toMul) v).symm

/-- The left side of balancedness on a homogeneous regular basis vector. -/
lemma representationTensorMap_balanced_lhs_basis (U V : FDRep k G)
    (i j l : Additive G) (u : U) (v : V) :
    (((((representationBimodule U).actRight ▷ representationObject V) ≫
        representationTensorMap U V).hom ((i + j) + l)).hom
      (tmul (representationObject U ⊗ (regularAlgebra k G).X) (representationObject V) rfl
        (tmul (representationObject U) (regularAlgebra k G).X rfl
          u (regularBasis k G j)) v)) =
      (FDRep.tprodEquiv U V).symm (u ⊗ₜ[k] V.ρ (i + j).toMul v) := by
  have hw := whiskerRight_hom_tmul (representationBimodule U).actRight
    (representationObject V) (i := i + j) (j := l) (n := (i + j) + l) rfl
      (tmul (representationObject U) (regularAlgebra k G).X rfl
        u (regularBasis k G j)) v
  have hr := representationActRight_hom_tmul_regularBasis U i j (i + j) rfl u
  have ht := representationTensorMap_hom_tmul U V (i + j) l ((i + j) + l) rfl u v
  change ((representationTensorMap U V).hom ((i + j) + l)).hom
      (((((representationBimodule U).actRight ▷ representationObject V).hom
        ((i + j) + l)).hom
          (tmul (representationObject U ⊗ (regularAlgebra k G).X)
            (representationObject V) rfl
              (tmul (representationObject U) (regularAlgebra k G).X rfl
                u (regularBasis k G j)) v))) = _
  rewrite (config := { transparency := .default }) [hw]
  rewrite (config := { transparency := .default }) [hr]
  rewrite (config := { transparency := .default }) [ht]
  rw [FDRep.tprodEquiv_symm_apply]

/-- The right side of balancedness on a homogeneous regular basis vector. -/
lemma representationTensorMap_balanced_rhs_basis (U V : FDRep k G)
    (i j l : Additive G) (u : U) (v : V) :
    (((((α_ (representationObject U) (regularAlgebra k G).X
          (representationObject V)).hom ≫
        (representationObject U) ◁ (representationBimodule V).actLeft ≫
          representationTensorMap U V)).hom ((i + j) + l)).hom
      (tmul (representationObject U ⊗ (regularAlgebra k G).X) (representationObject V) rfl
        (tmul (representationObject U) (regularAlgebra k G).X rfl
          u (regularBasis k G j)) v)) =
      (FDRep.tprodEquiv U V).symm (u ⊗ₜ[k] V.ρ (i + j).toMul v) := by
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply]
  have ha := associator_hom_hom_tmul (representationObject U)
    (regularAlgebra k G).X (representationObject V) rfl rfl rfl
      (add_assoc i j l).symm u (regularBasis k G j) v
  simp only [representationObject_obj, ModuleCat.of_coe, ObjectProperty.tensorObj_obj,
      regularAlgebra_obj, ObjectProperty.associator_def, ObjectProperty.isoMk_hom,
      ObjectProperty.homMk_hom, FGModuleCat.obj_carrier, AddMonoidHom.id_apply] at ha
  rewrite (config := { transparency := .default }) [ha, map_smul, one_smul]
  have hw := whiskerLeft_hom_tmul (representationObject U)
    (representationBimodule V).actLeft (i := i) (j := j + l)
      (n := (i + j) + l) (add_assoc i j l).symm u
        (tmul (regularAlgebra k G).X (representationObject V) rfl
          (regularBasis k G j) v)
  have hj := representationActLeft_hom_tmul_regularBasis V j l (j + l) rfl v
  have ht := representationTensorMap_hom_tmul U V i (j + l) ((i + j) + l)
    (add_assoc i j l).symm u (V.ρ j.toMul v)
  rewrite (config := { transparency := .default }) [hw]
  rewrite (config := { transparency := .default }) [hj]
  rewrite (config := { transparency := .default }) [ht]
  rw [FDRep.tprodEquiv_symm_apply]
  apply congrArg (fun z ↦ u ⊗ₜ[k] z)
  exact (congrArg (fun f ↦ f v) (map_mul V.ρ i.toMul j.toMul)).symm

/-- The comparison identifies the right regular action on its first input with the left regular
action on its second input. -/
lemma representationTensorMap_balanced (U V : FDRep k G) :
    (representationBimodule U).actRight ▷ (representationObject V) ≫
        representationTensorMap U V =
      (α_ (representationObject U) (regularAlgebra k G).X
        (representationObject V)).hom ≫
        (representationObject U) ◁ (representationBimodule V).actLeft ≫
          representationTensorMap U V := by
  refine tensorTensor_hom_ext fun i j l p n hij hpl u x v ↦ ?_
  rw [eq_regularCoefficient_smul_regularBasis k G j x]
  rewrite (config := { transparency := .default })
    [map_smul, map_smul, map_smul, map_smul]
  apply congrArg (fun z ↦ regularCoefficient k G j x • z)
  subst p
  subst n
  exact (representationTensorMap_balanced_lhs_basis U V i j l u v).trans
    (representationTensorMap_balanced_rhs_basis U V i j l u v).symm

/-- The outer-left compatibility's left side on homogeneous regular basis vectors. -/
lemma representationTensorMap_left_act_lhs_basis (U V : FDRep k G)
    (i j l : Additive G) (u : U) (v : V) :
    (((((α_ (regularAlgebra k G).X (representationObject U)
          (representationObject V)).inv ≫
        (representationBimodule U).actLeft ▷ representationObject V ≫
          representationTensorMap U V)).hom (i + (j + l))).hom
      (tmul (regularAlgebra k G).X (representationObject U ⊗ representationObject V) rfl
        (regularBasis k G i)
          (tmul (representationObject U) (representationObject V) rfl u v))) =
      (FDRep.tprodEquiv U V).symm
        (U.ρ i.toMul u ⊗ₜ[k] V.ρ (i + j).toMul v) := by
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply]
  have ha := associator_inv_hom_tmul (regularAlgebra k G).X
    (representationObject U) (representationObject V) rfl (add_assoc i j l) rfl rfl
      (regularBasis k G i) u v
  simp only [representationObject_obj, ModuleCat.of_coe, ObjectProperty.tensorObj_obj,
      regularAlgebra_obj, ObjectProperty.associator_def, ObjectProperty.isoMk_inv,
      ObjectProperty.homMk_hom, AddMonoidHom.id_apply, FGModuleCat.obj_carrier] at ha
  rewrite (config := { transparency := .default }) [ha, map_smul, one_smul]
  have hw := whiskerRight_hom_tmul (representationBimodule U).actLeft
    (representationObject V) (i := i + j) (j := l) (n := i + (j + l))
      (add_assoc i j l)
        (tmul (regularAlgebra k G).X (representationObject U) rfl
          (regularBasis k G i) u) v
  have hi := representationActLeft_hom_tmul_regularBasis U i j (i + j) rfl u
  have ht := representationTensorMap_hom_tmul U V (i + j) l (i + (j + l))
    (add_assoc i j l) (U.ρ i.toMul u) v
  rewrite (config := { transparency := .default }) [hw]
  rewrite (config := { transparency := .default }) [hi]
  rewrite (config := { transparency := .default }) [ht]
  rw [FDRep.tprodEquiv_symm_apply]

/-- The outer-left compatibility's right side on homogeneous regular basis vectors. -/
lemma representationTensorMap_left_act_rhs_basis (U V : FDRep k G)
    (i j l : Additive G) (u : U) (v : V) :
    (((((regularAlgebra k G).X ◁ representationTensorMap U V) ≫
        (representationBimodule (U ⊗ V)).actLeft).hom (i + (j + l))).hom
      (tmul (regularAlgebra k G).X (representationObject U ⊗ representationObject V) rfl
        (regularBasis k G i)
          (tmul (representationObject U) (representationObject V) rfl u v))) =
      (FDRep.tprodEquiv U V).symm
        (U.ρ i.toMul u ⊗ₜ[k] V.ρ (i + j).toMul v) := by
  rewrite (config := { transparency := .default }) [comp_hom_hom_apply]
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X
    (representationTensorMap U V) (i := i) (j := j + l) (n := i + (j + l)) rfl
      (regularBasis k G i)
        (tmul (representationObject U) (representationObject V) rfl u v)
  have ht := representationTensorMap_hom_tmul U V j l (j + l) rfl u v
  have hi := representationActLeft_hom_tmul_regularBasis (U ⊗ V) i (j + l)
    (i + (j + l)) rfl (u ⊗ₜ[k] V.ρ j.toMul v)
  rewrite (config := { transparency := .default }) [hw]
  rewrite (config := { transparency := .default }) [ht]
  rewrite (config := { transparency := .default }) [hi]
  rw [FDRep.tensor_ρ, TensorProduct.map_tmul, FDRep.tprodEquiv_symm_apply]
  apply congrArg (fun z ↦ U.ρ i.toMul u ⊗ₜ[k] z)
  exact (congrArg (fun f ↦ f v) (map_mul V.ρ i.toMul j.toMul)).symm

/-- The comparison intertwines the outer left regular actions. -/
lemma representationTensorMap_left_act (U V : FDRep k G) :
    (α_ (regularAlgebra k G).X (representationObject U)
        (representationObject V)).inv ≫
        (representationBimodule U).actLeft ▷ (representationObject V) ≫
          representationTensorMap U V =
      (regularAlgebra k G).X ◁ representationTensorMap U V ≫
        (representationBimodule (U ⊗ V)).actLeft := by
  refine tensorTensorRight_hom_ext fun i j l q n hjl hiq x u v ↦ ?_
  rw [eq_regularCoefficient_smul_regularBasis k G i x]
  rewrite (config := { transparency := .default })
    [map_smul, map_smul, map_smul]
  apply congrArg (fun z ↦ regularCoefficient k G i x • z)
  subst q
  subst n
  exact (representationTensorMap_left_act_lhs_basis U V i j l u v).trans
    (representationTensorMap_left_act_rhs_basis U V i j l u v).symm

/-- The outer-right compatibility's left side on homogeneous regular basis vectors. -/
lemma representationTensorMap_right_act_lhs_basis (U V : FDRep k G)
    (i j l : Additive G) (u : U) (v : V) :
    (((((α_ (representationObject U) (representationObject V)
          (regularAlgebra k G).X).hom ≫
        (representationObject U) ◁ (representationBimodule V).actRight ≫
          representationTensorMap U V)).hom ((i + j) + l)).hom
      (tmul (representationObject U ⊗ representationObject V)
        (regularAlgebra k G).X rfl
          (tmul (representationObject U) (representationObject V) rfl u v)
            (regularBasis k G l))) =
      (FDRep.tprodEquiv U V).symm (u ⊗ₜ[k] V.ρ i.toMul v) := by
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply]
  have ha := associator_hom_hom_tmul (representationObject U) (representationObject V)
    (regularAlgebra k G).X rfl rfl rfl (add_assoc i j l).symm
      u v (regularBasis k G l)
  simp only [representationObject_obj, ModuleCat.of_coe, ObjectProperty.tensorObj_obj,
      regularAlgebra_obj, ObjectProperty.associator_def, ObjectProperty.isoMk_hom,
      ObjectProperty.homMk_hom, AddMonoidHom.id_apply, FGModuleCat.obj_carrier] at ha
  rewrite (config := { transparency := .default }) [ha, map_smul, one_smul]
  have hw := whiskerLeft_hom_tmul (representationObject U)
    (representationBimodule V).actRight (i := i) (j := j + l)
      (n := (i + j) + l) (add_assoc i j l).symm u
        (tmul (representationObject V) (regularAlgebra k G).X rfl
          v (regularBasis k G l))
  have hl := representationActRight_hom_tmul_regularBasis V j l (j + l) rfl v
  have ht := representationTensorMap_hom_tmul U V i (j + l) ((i + j) + l)
    (add_assoc i j l).symm u v
  rewrite (config := { transparency := .default }) [hw]
  rewrite (config := { transparency := .default }) [hl]
  rewrite (config := { transparency := .default }) [ht]
  rw [FDRep.tprodEquiv_symm_apply]

/-- The outer-right compatibility's right side on homogeneous regular basis vectors. -/
lemma representationTensorMap_right_act_rhs_basis (U V : FDRep k G)
    (i j l : Additive G) (u : U) (v : V) :
    (((((representationTensorMap U V ▷ (regularAlgebra k G).X) ≫
        (representationBimodule (U ⊗ V)).actRight)).hom ((i + j) + l)).hom
      (tmul (representationObject U ⊗ representationObject V)
        (regularAlgebra k G).X rfl
          (tmul (representationObject U) (representationObject V) rfl u v)
            (regularBasis k G l))) =
      (FDRep.tprodEquiv U V).symm (u ⊗ₜ[k] V.ρ i.toMul v) := by
  rewrite (config := { transparency := .default }) [comp_hom_hom_apply]
  have hw := whiskerRight_hom_tmul (representationTensorMap U V)
    (regularAlgebra k G).X (i := i + j) (j := l) (n := (i + j) + l) rfl
      (tmul (representationObject U) (representationObject V) rfl u v)
        (regularBasis k G l)
  have ht := representationTensorMap_hom_tmul U V i j (i + j) rfl u v
  have hr := representationActRight_hom_tmul_regularBasis (U ⊗ V) (i + j) l
    ((i + j) + l) rfl (u ⊗ₜ[k] V.ρ i.toMul v)
  rewrite (config := { transparency := .default }) [hw]
  rewrite (config := { transparency := .default }) [ht]
  rewrite (config := { transparency := .default }) [hr]
  rw [FDRep.tprodEquiv_symm_apply]

/-- The comparison intertwines the outer right regular actions. -/
lemma representationTensorMap_right_act (U V : FDRep k G) :
    (α_ (representationObject U) (representationObject V)
        (regularAlgebra k G).X).hom ≫
        (representationObject U) ◁ (representationBimodule V).actRight ≫
          representationTensorMap U V =
      representationTensorMap U V ▷ (regularAlgebra k G).X ≫
        (representationBimodule (U ⊗ V)).actRight := by
  refine tensorTensor_hom_ext fun i j l p n hij hpl u v x ↦ ?_
  rw [eq_regularCoefficient_smul_regularBasis k G l x]
  rewrite (config := { transparency := .default })
    [map_smul, map_smul, map_smul]
  apply congrArg (fun z ↦ regularCoefficient k G l x • z)
  subst p
  subst n
  exact (representationTensorMap_right_act_lhs_basis U V i j l u v).trans
    (representationTensorMap_right_act_rhs_basis U V i j l u v).symm

/-- The homogeneous tensor formula as an actual balanced morphism of regular bimodules. -/
def representationTensorBalancedHom (U V : FDRep k G) :
    Bimod.BalancedHom (representationBimodule U) (representationBimodule V)
      (representationBimodule (U ⊗ V)) where
  hom := representationTensorMap U V
  balanced := representationTensorMap_balanced U V
  left_act_hom := representationTensorMap_left_act U V
  right_act_hom := representationTensorMap_right_act U V

/-- The forward strong-monoidal comparison, factored through the native relative tensor
coequalizer. -/
noncomputable def representationTensorComparison (U V : FDRep k G) :
    representationBimodule U ⊗ representationBimodule V ⟶
      representationBimodule (U ⊗ V) :=
  Bimod.tensorBimodDesc (representationTensorBalancedHom U V)

/-- On unbalanced representatives the quotient comparison is the homogeneous tensor map. -/
@[reassoc (attr := simp)]
lemma tensorπ_representationTensorComparison_hom (U V : FDRep k G) :
    Bimod.tensorπ (representationBimodule U) (representationBimodule V) ≫
        (representationTensorComparison U V).hom = representationTensorMap U V :=
  Bimod.tensorπ_tensorBimodDesc_hom _

/-- The carrier map inverse to the tensor comparison inserts degree zero in the first factor.
Thus a pure tensor in total degree `n` is represented by its two entries in degrees `0` and `n`.
-/
@[expose] noncomputable def representationTensorInverseMap (U V : FDRep k G) :
    (representationBimodule (U ⊗ V)).X ⟶
      (representationBimodule U ⊗ representationBimodule V).X :=
  ObjectProperty.homMk fun n ↦
    Monoidal.ιTensorObj (representationObject U).obj (representationObject V).obj
      0 n n (zero_add n) ≫
        (Bimod.tensorπ (representationBimodule U) (representationBimodule V)).hom n

/-- The inverse carrier map sends `u ⊗ v` in degree `n` to the native quotient class of `u`
in degree zero tensored with `v` in degree `n`. -/
@[simp]
lemma representationTensorInverseMap_hom_tmul (U V : FDRep k G) (n : Additive G)
    (u : U) (v : V) :
    ((representationTensorInverseMap U V).hom n).hom (u ⊗ₜ[k] v) =
      ((Bimod.tensorπ (representationBimodule U) (representationBimodule V)).hom n).hom
        (tmul (representationObject U) (representationObject V) (zero_add n) u v) := by
  change ((Monoidal.ιTensorObj (representationObject U).obj (representationObject V).obj
    0 n n (zero_add n) ≫
      (Bimod.tensorπ (representationBimodule U) (representationBimodule V)).hom n).hom
        (u ⊗ₜ[k] v)) = _
  rewrite (config := { transparency := .default })
    [ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

/-- Applying the quotient comparison after inserting degree zero is the identity on the
reconstructed tensor-product carrier. -/
lemma representationTensorInverseMap_comp_comparison (U V : FDRep k G) :
    representationTensorInverseMap U V ≫ (representationTensorComparison U V).hom =
      𝟙 (representationBimodule (U ⊗ V)).X := by
  refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun n ↦
    ModuleCat.hom_ext (TensorProduct.ext' fun u v ↦ ?_))
  rewrite (config := { transparency := .default }) [comp_hom_hom_apply]
  rw [representationTensorInverseMap_hom_tmul]
  have hc := congrArg
    (fun f ↦ (f.hom n).hom
      (tmul (representationObject U) (representationObject V) (zero_add n) u v))
    (tensorπ_representationTensorComparison_hom U V)
  have ht := representationTensorMap_hom_tmul U V 0 n n (zero_add n) u v
  exact hc.trans (ht.trans (by
    rw [toMul_zero, map_one]
    change u ⊗ₜ[k] v = u ⊗ₜ[k] v
    rfl))

/-- The native balanced relation moves the degree-`g` regular basis from the first reconstructed
factor to the second. This is the representative calculation behind the other inverse law. -/
lemma tensorπ_tmul_eq_zero_left (U V : FDRep k G) (g h n : Additive G)
    (hgh : g + h = n) (u : U) (v : V) :
    ((Bimod.tensorπ (representationBimodule U) (representationBimodule V)).hom n).hom
        (tmul (representationBimodule U).X (representationBimodule V).X hgh u v) =
      ((Bimod.tensorπ (representationBimodule U) (representationBimodule V)).hom n).hom
        (tmul (representationBimodule U).X (representationBimodule V).X (zero_add n) u
          (V.ρ g.toMul v)) := by
  have hb := Bimod.tensorπ_condition
    (representationBimodule U) (representationBimodule V)
  have he := congrArg
    (fun f ↦ (f.hom n).hom
      (tmul ((representationBimodule U).X ⊗ (regularAlgebra k G).X)
        (representationBimodule V).X hgh
        (tmul (representationBimodule U).X (regularAlgebra k G).X (zero_add g) u
          (regularBasis k G g)) v)) hb
  have hwr := whiskerRight_hom_tmul (representationBimodule U).actRight
    (representationBimodule V).X hgh
      (tmul (representationBimodule U).X (regularAlgebra k G).X (zero_add g) u
        (regularBasis k G g)) v
  have hr := representationActRight_hom_tmul_regularBasis U 0 g g (zero_add g) u
  have hr' :
      ((representationBimodule U).actRight.hom g).hom
        (tmul (representationBimodule U).X (regularAlgebra k G).X (zero_add g) u
          (regularBasis k G g)) = u := by
    change ((representationActRight U).hom g).hom
      (tmul (representationObject U) (regularAlgebra k G).X (zero_add g) u
        (regularBasis k G g)) = u
    exact hr
  have ha := associator_hom_hom_tmul (representationBimodule U).X
    (regularAlgebra k G).X (representationBimodule V).X (zero_add g) hgh hgh
      (zero_add n) u (regularBasis k G g) v
  simp only [representationBimodule_X, ObjectProperty.tensorObj_obj, representationObject_obj,
      ModuleCat.of_coe, FGModuleCat.obj_carrier] at ha
  have hwl := whiskerLeft_hom_tmul (representationBimodule U).X
    (representationBimodule V).actLeft (zero_add n) u
      (tmul (regularAlgebra k G).X (representationBimodule V).X hgh
        (regularBasis k G g) v)
  have hg := representationActLeft_hom_tmul_regularBasis V g h n hgh v
  have hg' :
      ((representationBimodule V).actLeft.hom n).hom
        (tmul (regularAlgebra k G).X (representationBimodule V).X hgh
          (regularBasis k G g) v) = V.ρ g.toMul v := by
    change ((representationActLeft V).hom n).hom
      (tmul (regularAlgebra k G).X (representationObject V) hgh
        (regularBasis k G g) v) = V.ρ g.toMul v
    exact hg
  simp only [comp_hom_hom_apply] at he
  rw [hwr, hr'] at he
  rewrite (config := { transparency := .default })
    [ha, map_smul, one_smul, hwl, hg'] at he
  exact he

/-- The forward comparison followed by degree-zero insertion is the identity on the native
relative tensor quotient. -/
lemma representationTensorComparison_comp_inverse (U V : FDRep k G) :
    (representationTensorComparison U V).hom ≫ representationTensorInverseMap U V =
      𝟙 ((representationBimodule U ⊗ representationBimodule V).X) := by
  apply Bimod.tensor_hom_ext
  rw [tensorπ_representationTensorComparison_hom_assoc]
  rewrite (config := { transparency := .default }) [Category.comp_id]
  refine tensor_hom_ext fun g h n hgh u v ↦ ?_
  rewrite (config := { transparency := .default }) [comp_hom_hom_apply]
  rewrite (config := { transparency := .default })
    [representationTensorMap_hom_tmul, representationTensorInverseMap_hom_tmul]
  exact (tensorπ_tmul_eq_zero_left U V g h n hgh u v).symm

/-- The forward quotient comparison and degree-zero insertion form an isomorphism of the
underlying graded carriers. -/
@[expose] noncomputable def representationTensorCarrierIso (U V : FDRep k G) :
    (representationBimodule U ⊗ representationBimodule V).X ≅
      (representationBimodule (U ⊗ V)).X where
  hom := (representationTensorComparison U V).hom
  inv := representationTensorInverseMap U V
  hom_inv_id := representationTensorComparison_comp_inverse U V
  inv_hom_id := representationTensorInverseMap_comp_comparison U V

/-- The native relative tensor comparison is an isomorphism of regular bimodules. Its inverse is
the explicit degree-zero insertion map. -/
@[expose] noncomputable def representationTensorIso (U V : FDRep k G) :
    representationBimodule U ⊗ representationBimodule V ≅
      representationBimodule (U ⊗ V) :=
  Bimod.isoOfIso (representationTensorCarrierIso U V)
    (representationTensorComparison U V).left_act_hom
    (representationTensorComparison U V).right_act_hom

@[simp]
lemma representationTensorIso_hom (U V : FDRep k G) :
    (representationTensorIso U V).hom = representationTensorComparison U V :=
  rfl

@[simp]
lemma representationTensorIso_inv_hom (U V : FDRep k G) :
    (representationTensorIso U V).inv.hom = representationTensorInverseMap U V :=
  rfl

/-- In every degree, the regular basis identifies the regular algebra with the carrier of the
trivial one-dimensional representation. -/
@[expose] def regularUnitLinearEquiv (g : Additive G) :
    monoidAlgebraObj (R := k) (regularGrading G) g ≃ₗ[k] (𝟙_ (FDRep k G) : Type u) where
  toFun := regularCoefficient k G g
  invFun r := r • regularBasis k G g
  left_inv x := (eq_regularCoefficient_smul_regularBasis k G g x).symm
  right_inv r := by
    rw [map_smul, regularCoefficient_regularBasis]
    simp
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Degreewise regular-basis identification of the regular algebra carrier with the
reconstruction of the tensor-unit representation. -/
@[expose] def representationUnitCarrierIso :
    (regularAlgebra k G).X ≅ representationObject (𝟙_ (FDRep k G)) :=
  ObjectProperty.isoMk _ <| CategoryTheory.GradedObject.isoMk _ _ fun g ↦
    (regularUnitLinearEquiv (k := k) (G := G) g).toModuleIso

@[simp]
lemma representationUnitCarrierIso_hom_apply (g : Additive G)
    (x : monoidAlgebraObj (R := k) (regularGrading G) g) :
    ((representationUnitCarrierIso (k := k) (G := G)).hom.hom g).hom x =
      regularCoefficient k G g x :=
  rfl

@[simp]
lemma representationUnitCarrierIso_inv_apply (g : Additive G)
    (r : (𝟙_ (FDRep k G) : Type u)) :
    ((representationUnitCarrierIso (k := k) (G := G)).inv.hom g).hom r =
      r • regularBasis k G g :=
  rfl

/-- The regular-basis identification respects left multiplication. -/
lemma representationUnitCarrierIso_left_act :
    (Bimod.regular (regularAlgebra k G)).actLeft ≫
        (representationUnitCarrierIso (k := k) (G := G)).hom =
      (regularAlgebra k G).X ◁
          (representationUnitCarrierIso (k := k) (G := G)).hom ≫
        (representationBimodule (𝟙_ (FDRep k G))).actLeft := by
  refine tensor_hom_ext fun g h n hgh x y ↦ ?_
  let lhs := (Bimod.regular (regularAlgebra k G)).actLeft ≫
    (representationUnitCarrierIso (k := k) (G := G)).hom
  let rhs := (regularAlgebra k G).X ◁
      (representationUnitCarrierIso (k := k) (G := G)).hom ≫
    (representationBimodule (𝟙_ (FDRep k G))).actLeft
  let fx : (regularAlgebra k G).X.obj g →ₗ[k]
      (representationObject (𝟙_ (FDRep k G))).obj n :=
    (lhs.hom n).hom.comp
      ((tmul (regularAlgebra k G).X (Bimod.regular (regularAlgebra k G)).X hgh).flip y)
  let fx' : (regularAlgebra k G).X.obj g →ₗ[k]
      (representationObject (𝟙_ (FDRep k G))).obj n :=
    (rhs.hom n).hom.comp
      ((tmul (regularAlgebra k G).X (Bimod.regular (regularAlgebra k G)).X hgh).flip y)
  change fx x = fx' x
  apply LinearMap.congr_fun (regularLinearMap_ext k G g ?_) x
  let fy : (regularAlgebra k G).X.obj h →ₗ[k]
      (representationObject (𝟙_ (FDRep k G))).obj n :=
    (lhs.hom n).hom.comp
      (tmul (regularAlgebra k G).X (Bimod.regular (regularAlgebra k G)).X hgh
        (regularBasis k G g))
  let fy' : (regularAlgebra k G).X.obj h →ₗ[k]
      (representationObject (𝟙_ (FDRep k G))).obj n :=
    (rhs.hom n).hom.comp
      (tmul (regularAlgebra k G).X (Bimod.regular (regularAlgebra k G)).X hgh
        (regularBasis k G g))
  change fy y = fy' y
  apply LinearMap.congr_fun (regularLinearMap_ext k G h ?_) y
  subst n
  change ((lhs.hom (g + h)).hom
      (tmul (regularAlgebra k G).X (Bimod.regular (regularAlgebra k G)).X rfl
        (regularBasis k G g) (regularBasis k G h))) =
    ((rhs.hom (g + h)).hom
      (tmul (regularAlgebra k G).X (Bimod.regular (regularAlgebra k G)).X rfl
        (regularBasis k G g) (regularBasis k G h)))
  dsimp [fy, fy', lhs, rhs]
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply]
  have hm := regularAlgebraMul_hom_tmul_regularBasis k G g h
  have hw := whiskerLeft_hom_tmul (regularAlgebra k G).X
    (representationUnitCarrierIso (k := k) (G := G)).hom rfl
      (regularBasis k G g) (regularBasis k G h)
  have ha := representationActLeft_hom_tmul_regularBasis (𝟙_ (FDRep k G))
    g h (g + h) rfl (1 : k)
  rewrite (config := { transparency := .default })
    [hm, representationUnitCarrierIso_hom_apply, regularCoefficient_regularBasis,
      hw, representationUnitCarrierIso_hom_apply, regularCoefficient_regularBasis, ha]
  change (1 : k) = 1
  rfl

/-- The regular-basis identification respects right multiplication. -/
lemma representationUnitCarrierIso_right_act :
    (Bimod.regular (regularAlgebra k G)).actRight ≫
        (representationUnitCarrierIso (k := k) (G := G)).hom =
      (representationUnitCarrierIso (k := k) (G := G)).hom ▷
          (regularAlgebra k G).X ≫
        (representationBimodule (𝟙_ (FDRep k G))).actRight := by
  refine tensor_hom_ext fun g h n hgh x y ↦ ?_
  let lhs := (Bimod.regular (regularAlgebra k G)).actRight ≫
    (representationUnitCarrierIso (k := k) (G := G)).hom
  let rhs := (representationUnitCarrierIso (k := k) (G := G)).hom ▷
      (regularAlgebra k G).X ≫
    (representationBimodule (𝟙_ (FDRep k G))).actRight
  let fx : (regularAlgebra k G).X.obj g →ₗ[k]
      (representationObject (𝟙_ (FDRep k G))).obj n :=
    (lhs.hom n).hom.comp
      ((tmul (Bimod.regular (regularAlgebra k G)).X (regularAlgebra k G).X hgh).flip y)
  let fx' : (regularAlgebra k G).X.obj g →ₗ[k]
      (representationObject (𝟙_ (FDRep k G))).obj n :=
    (rhs.hom n).hom.comp
      ((tmul (Bimod.regular (regularAlgebra k G)).X (regularAlgebra k G).X hgh).flip y)
  change fx x = fx' x
  apply LinearMap.congr_fun (regularLinearMap_ext k G g ?_) x
  let fy : (regularAlgebra k G).X.obj h →ₗ[k]
      (representationObject (𝟙_ (FDRep k G))).obj n :=
    (lhs.hom n).hom.comp
      (tmul (Bimod.regular (regularAlgebra k G)).X (regularAlgebra k G).X hgh
        (regularBasis k G g))
  let fy' : (regularAlgebra k G).X.obj h →ₗ[k]
      (representationObject (𝟙_ (FDRep k G))).obj n :=
    (rhs.hom n).hom.comp
      (tmul (Bimod.regular (regularAlgebra k G)).X (regularAlgebra k G).X hgh
        (regularBasis k G g))
  change fy y = fy' y
  apply LinearMap.congr_fun (regularLinearMap_ext k G h ?_) y
  subst n
  change ((lhs.hom (g + h)).hom
      (tmul (Bimod.regular (regularAlgebra k G)).X (regularAlgebra k G).X rfl
        (regularBasis k G g) (regularBasis k G h))) =
    ((rhs.hom (g + h)).hom
      (tmul (Bimod.regular (regularAlgebra k G)).X (regularAlgebra k G).X rfl
        (regularBasis k G g) (regularBasis k G h)))
  dsimp [fy, fy', lhs, rhs]
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply]
  have hm := regularAlgebraMul_hom_tmul_regularBasis k G g h
  have hw := whiskerRight_hom_tmul
    (representationUnitCarrierIso (k := k) (G := G)).hom (regularAlgebra k G).X rfl
      (regularBasis k G g) (regularBasis k G h)
  have ha := representationActRight_hom_tmul_regularBasis (𝟙_ (FDRep k G))
    g h (g + h) rfl (1 : k)
  rewrite (config := { transparency := .default })
    [hm, representationUnitCarrierIso_hom_apply, regularCoefficient_regularBasis,
      hw, representationUnitCarrierIso_hom_apply, regularCoefficient_regularBasis, ha]
  change (1 : k) = 1
  rfl

/-- The tensor unit of regular bimodules is the reconstruction of the trivial representation,
through the homogeneous regular basis. -/
@[expose] def representationUnitIso :
    𝟙_ (Bimod (regularAlgebra k G) (regularAlgebra k G)) ≅
      representationBimodule (𝟙_ (FDRep k G)) :=
  Bimod.isoOfIso (representationUnitCarrierIso (k := k) (G := G))
    (representationUnitCarrierIso_left_act (k := k) (G := G))
    (representationUnitCarrierIso_right_act (k := k) (G := G))

/-- The tensor comparison and regular-basis unit comparison satisfy left-unit coherence on the
native quotient. -/
lemma representationTensor_left_unitality (U : FDRep k G) :
    (λ_ (representationBimodule U)).hom =
      (representationUnitIso (k := k) (G := G)).hom ▷ representationBimodule U ≫
        representationTensorComparison (𝟙_ (FDRep k G)) U ≫
          representationBimoduleMap (λ_ U).hom := by
  apply Bimod.hom_ext; apply Bimod.tensor_hom_ext
  rewrite (config := { transparency := .default }) [Bimod.tensorπ_leftUnitor_hom_hom]
  simp only [Bimod.comp_hom']
  rewrite (config := { transparency := .default })
    [Bimod.tensorπ_whiskerRight_hom_assoc]
  refine tensor_hom_ext fun g h n hgh x u ↦ ?_
  let lhs := (representationBimodule U).actLeft
  let rhs := (representationUnitIso (k := k) (G := G)).hom.hom ▷
      representationObject U ≫
    Bimod.tensorπ (representationBimodule (𝟙_ (FDRep k G)))
      (representationBimodule U) ≫
    (representationTensorComparison (𝟙_ (FDRep k G)) U).hom ≫
    representationObjectMap (λ_ U).hom
  let fx : (regularAlgebra k G).X.obj g →ₗ[k] (representationObject U).obj n :=
    (lhs.hom n).hom.comp
      ((tmul (regularAlgebra k G).X (representationObject U) hgh).flip u)
  let fx' : (regularAlgebra k G).X.obj g →ₗ[k] (representationObject U).obj n :=
    (rhs.hom n).hom.comp
      ((tmul (regularAlgebra k G).X (representationObject U) hgh).flip u)
  change fx x = fx' x
  apply LinearMap.congr_fun (regularLinearMap_ext k G g ?_) x
  subst n
  change ((lhs.hom (g + h)).hom
      (tmul (regularAlgebra k G).X (representationObject U) rfl
        (regularBasis k G g) u)) =
    ((rhs.hom (g + h)).hom
      (tmul (regularAlgebra k G).X (representationObject U) rfl
        (regularBasis k G g) u))
  dsimp [fx, fx', lhs, rhs]
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply, comp_hom_hom_apply]
  have ha := representationActLeft_hom_tmul_regularBasis U g h (g + h) rfl u
  have hw := whiskerRight_hom_tmul
    (representationUnitIso (k := k) (G := G)).hom.hom (representationObject U) rfl
      (regularBasis k G g) u
  have hc := representationUnitCarrierIso_hom_apply (k := k) (G := G) g
    (regularBasis k G g)
  have ht := representationTensorMap_hom_tmul (𝟙_ (FDRep k G)) U
    g h (g + h) rfl (1 : k) u
  have hp := congrArg
    (fun f ↦ (f.hom (g + h)).hom
      (tmul (representationObject (𝟙_ (FDRep k G))) (representationObject U) rfl
        (1 : k) u))
    (tensorπ_representationTensorComparison_hom (𝟙_ (FDRep k G)) U)
  rewrite (config := { transparency := .default }) [ha, hw, hc,
    regularCoefficient_regularBasis, hp, ht, representationObjectMap_hom]
  change U.ρ g.toMul u =
    (TensorProduct.lid k U) (1 ⊗ₜ[k] U.ρ g.toMul u)
  rw [TensorProduct.lid_tmul, one_smul]

/-- The tensor comparison and regular-basis unit comparison satisfy right-unit coherence on the
native quotient. -/
lemma representationTensor_right_unitality (U : FDRep k G) :
    (ρ_ (representationBimodule U)).hom =
      representationBimodule U ◁ (representationUnitIso (k := k) (G := G)).hom ≫
        representationTensorComparison U (𝟙_ (FDRep k G)) ≫
          representationBimoduleMap (ρ_ U).hom := by
  apply Bimod.hom_ext; apply Bimod.tensor_hom_ext
  rewrite (config := { transparency := .default }) [Bimod.tensorπ_rightUnitor_hom_hom]
  simp only [Bimod.comp_hom']
  rewrite (config := { transparency := .default })
    [Bimod.tensorπ_whiskerLeft_hom_assoc]
  refine tensor_hom_ext fun g h n hgh u x ↦ ?_
  let lhs := (representationBimodule U).actRight
  let rhs := representationObject U ◁
      (representationUnitIso (k := k) (G := G)).hom.hom ≫
    Bimod.tensorπ (representationBimodule U)
      (representationBimodule (𝟙_ (FDRep k G))) ≫
    (representationTensorComparison U (𝟙_ (FDRep k G))).hom ≫
    representationObjectMap (ρ_ U).hom
  let fx : (regularAlgebra k G).X.obj h →ₗ[k] (representationObject U).obj n :=
    (lhs.hom n).hom.comp
      (tmul (representationObject U) (regularAlgebra k G).X hgh u)
  let fx' : (regularAlgebra k G).X.obj h →ₗ[k] (representationObject U).obj n :=
    (rhs.hom n).hom.comp
      (tmul (representationObject U) (regularAlgebra k G).X hgh u)
  change fx x = fx' x
  apply LinearMap.congr_fun (regularLinearMap_ext k G h ?_) x
  subst n
  change ((lhs.hom (g + h)).hom
      (tmul (representationObject U) (regularAlgebra k G).X rfl u
        (regularBasis k G h))) =
    ((rhs.hom (g + h)).hom
      (tmul (representationObject U) (regularAlgebra k G).X rfl u
        (regularBasis k G h)))
  dsimp [fx, fx', lhs, rhs]
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply, comp_hom_hom_apply]
  have ha := representationActRight_hom_tmul_regularBasis U g h (g + h) rfl u
  have hw := whiskerLeft_hom_tmul (representationObject U)
    (representationUnitIso (k := k) (G := G)).hom.hom rfl u
      (regularBasis k G h)
  have hc := representationUnitCarrierIso_hom_apply (k := k) (G := G) h
    (regularBasis k G h)
  have ht := representationTensorMap_hom_tmul U (𝟙_ (FDRep k G))
    g h (g + h) rfl u (1 : k)
  have hp := congrArg
    (fun f ↦ (f.hom (g + h)).hom
      (tmul (representationObject U) (representationObject (𝟙_ (FDRep k G))) rfl
        u (1 : k)))
    (tensorπ_representationTensorComparison_hom U (𝟙_ (FDRep k G)))
  rewrite (config := { transparency := .default }) [ha, hw, hc,
    regularCoefficient_regularBasis, hp, ht, representationObjectMap_hom]
  change u = (TensorProduct.rid k U) (u ⊗ₜ[k] (1 : k))
  exact (one_smul k u).symm.trans
    (TensorProduct.rid_tmul (R := k) (M := U) u (1 : k)).symm

/-- The native relative-tensor comparison is natural in both representation variables. -/
lemma representationTensorComparison_natural {U U' V V' : FDRep k G}
    (f : U ⟶ U') (g : V ⟶ V') :
    (representationBimoduleMap f ⊗ₘ representationBimoduleMap g) ≫
        representationTensorComparison U' V' =
      representationTensorComparison U V ≫ representationBimoduleMap (f ⊗ₘ g) := by
  apply Bimod.tensorBimod_hom_ext
  simp only [MonoidalCategory.tensorHom_def, Bimod.comp_hom', Category.assoc]
  rewrite (config := { transparency := .default })
    [Bimod.tensorπ_whiskerRight_hom_assoc]
  rewrite (config := { transparency := .default })
    [Bimod.tensorπ_whiskerLeft_hom_assoc]
  rewrite (config := { transparency := .default })
    [tensorπ_representationTensorComparison_hom]
  rewrite (config := { transparency := .default })
    [tensorπ_representationTensorComparison_hom_assoc]
  simp only [representationBimoduleMap_hom, representationBimodule, ← MonoidalCategory.tensorHom_def
      ]
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_def]
  exact representationTensorMap_natural f g

/-- The native quotient tensor comparison satisfies associativity coherence on homogeneous
quotient representatives. -/
lemma representationTensor_associativity (U V W : FDRep k G) :
    representationTensorComparison U V ▷ representationBimodule W ≫
        representationTensorComparison (U ⊗ V) W ≫
          representationBimoduleMap (α_ U V W).hom =
      (α_ (representationBimodule U) (representationBimodule V)
        (representationBimodule W)).hom ≫
        representationBimodule U ◁ representationTensorComparison V W ≫
          representationTensorComparison U (V ⊗ W) := by
  apply tensorTensorBimod_hom_ext
  simp only [Bimod.comp_hom', Bimod.whiskerRight_def, Bimod.whiskerLeft_def]
  rw [Bimod.tensorπ_whiskerRight_hom_assoc]
  rw [← comp_whiskerRight_assoc, tensorπ_representationTensorComparison_hom_assoc]
  have hUV := congrArg (fun f ↦ f ▷ (representationBimodule W).X)
    (tensorπ_representationTensorComparison_hom U V)
  rewrite (config := { transparency := .default }) [hUV]
  rw [Bimod.tensorπ_associator_hom_hom_assoc, Bimod.tensorπ_whiskerLeft_hom_assoc]
  rw [← whiskerLeft_comp_assoc]
  have hVW := congrArg (fun f ↦ (representationBimodule U).X ◁ f)
    (tensorπ_representationTensorComparison_hom V W)
  rewrite (config := { transparency := .default }) [hVW]
  have hU_VW := tensorπ_representationTensorComparison_hom U (V ⊗ W)
  rewrite (config := { transparency := .default }) [hU_VW]
  refine tensorTensor_hom_ext fun i j l p n hij hpl u v w ↦ ?_
  subst p
  subst n
  rewrite (config := { transparency := .default }) [comp_hom_hom_apply]
  have hwl := whiskerRight_hom_tmul (representationTensorMap U V)
    (representationObject W) rfl
      (tmul (representationObject U) (representationObject V) rfl u v) w
  have huv := representationTensorMap_hom_tmul U V i j (i + j) rfl u v
  have huvW := representationTensorMap_hom_tmul (U ⊗ V) W (i + j) l
    ((i + j) + l) rfl (u ⊗ₜ[k] V.ρ i.toMul v) w
  have ha := associator_hom_hom_tmul (representationObject U)
    (representationObject V) (representationObject W) rfl rfl rfl
      (add_assoc i j l).symm u v w
  simp only [representationObject_obj, ModuleCat.of_coe, ObjectProperty.tensorObj_obj,
      ObjectProperty.associator_def, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
      FGModuleCat.obj_carrier, GradedObject.TwistingCocycle.one_ω, Units.val_one, one_smul] at ha
  have hwr := whiskerLeft_hom_tmul (representationObject U)
    (representationTensorMap V W) (add_assoc i j l).symm u
      (tmul (representationObject V) (representationObject W) rfl v w)
  have hvw := representationTensorMap_hom_tmul V W j l (j + l) rfl v w
  have huVW := representationTensorMap_hom_tmul U (V ⊗ W) i (j + l)
    ((i + j) + l) (add_assoc i j l).symm u (v ⊗ₜ[k] W.ρ j.toMul w)
  rewrite (config := { transparency := .default }) [hwl, huv]
  rewrite (config := { transparency := .default }) [comp_hom_hom_apply]
  rewrite (config := { transparency := .default })
    [huvW, representationBimoduleMap_hom, representationObjectMap_hom]
  rewrite (config := { transparency := .default })
    [comp_hom_hom_apply, comp_hom_hom_apply]
  rewrite (config := { transparency := .default }) [ha]
  rewrite (config := { transparency := .default }) [comp_hom_hom_apply]
  rewrite (config := { transparency := .default }) [hwr, hvw]
  rewrite (config := { transparency := .default }) [huVW]
  change
    u ⊗ₜ[k] (V.ρ i.toMul v ⊗ₜ[k] W.ρ (i + j).toMul w) =
      u ⊗ₜ[k] (V.ρ i.toMul v ⊗ₜ[k] W.ρ i.toMul (W.ρ j.toMul w))
  apply congrArg (fun z ↦ u ⊗ₜ[k] (V.ρ i.toMul v ⊗ₜ[k] z))
  exact congrArg (fun f ↦ f w) (map_mul W.ρ i.toMul j.toMul)

/-- The reconstruction functor is strong monoidal for the native relative tensor product. -/
noncomputable def representationToBimoduleCoreMonoidal :
    (representationToBimodule (k := k) (G := G)).CoreMonoidal where
  εIso := representationUnitIso (k := k) (G := G)
  μIso := representationTensorIso
  μIso_hom_natural_left f V := by
    have h := representationTensorComparison_natural f (𝟙 V)
    have hid : representationBimoduleMap (𝟙 V) = 𝟙 (representationBimodule V) :=
      (representationToBimodule (k := k) (G := G)).map_id V
    rw [hid] at h
    simpa [representationToBimodule, representationTensorIso_hom,
      MonoidalCategory.tensorHom_def] using h
  μIso_hom_natural_right U f := by
    have h := representationTensorComparison_natural (𝟙 U) f
    have hid : representationBimoduleMap (𝟙 U) = 𝟙 (representationBimodule U) :=
      (representationToBimodule (k := k) (G := G)).map_id U
    rw [hid] at h
    simpa [representationToBimodule, representationTensorIso_hom,
      MonoidalCategory.tensorHom_def] using h
  associativity := representationTensor_associativity
  left_unitality := representationTensor_left_unitality
  right_unitality := representationTensor_right_unitality

/-- Strong-monoidal structure on reconstruction, with tensorator given by the explicit balanced
quotient formula. -/
noncomputable instance representationToBimoduleMonoidal :
    (representationToBimodule (k := k) (G := G)).Monoidal :=
  representationToBimoduleCoreMonoidal.toMonoidal

end MonoidalComparison

end TauCeti.VecTwisted.RegularBimoduleRepresentations
