/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Functor

/-!
# The balanced tensor product bifunctor over a commutative ring

Over a commutative ring `R`, an `R`-module is a right `R`-module through the restriction of scalars
`ModuleCat R ⥤ ModuleCat Rᵐᵒᵖ` along `(RingEquiv.toOpposite R).symm`. This file identifies the
balanced tensor product bifunctor `TauCeti.BalancedTensorProduct.functor R R`, precomposed with
that restriction, with the tensor product bifunctor `CategoryTheory.MonoidalCategory.tensoringLeft`
of the monoidal category `ModuleCat R`
(`TauCeti.BalancedTensorProduct.functorIsoTensoringLeft`). Its components
`TauCeti.BalancedTensorProduct.tensorObjIsoTensorObj` send `x ⊗ n` to `x ⊗ₜ n`. Deriving this
comparison identifies `Tor` over `R` computed from balanced tensor products with Mathlib's
`CategoryTheory.Tor (ModuleCat R)`.

Symmetrically, an `R`-module `Y` is a right `Rᵐᵒᵖ`-module through restriction of scalars along
`(RingEquiv.opOp R).symm`, and an `R`-module `X` is a left `Rᵐᵒᵖ`-module. The balanced tensor
product `Y ⊗_{Rᵐᵒᵖ} X` is then `X ⊗ Y`, naturally in both modules
(`TauCeti.BalancedTensorProduct.functorMulOppositeIsoTensoringRight`, with components
`TauCeti.BalancedTensorProduct.tensorObjMulOppositeIsoTensorObj` sending `y ⊗ x` to `x ⊗ₜ y`), so
the bifunctor `functor R Rᵐᵒᵖ`, with these restrictions, is `tensoringRight (ModuleCat R)`.
Its left derived functors in `X` compute Mathlib's `CategoryTheory.Tor' (ModuleCat R)`.

## Implementation notes

For a fixed `R`-module this is the comparison
`TauCeti.BalancedTensorProduct.tensorProductEquiv` of the balanced tensor product over a
commutative ring with Mathlib's tensor product. In `TauCeti.BalancedTensorProduct.functor R R`,
however, the ground ring acts on the left module `N` through
`TauCeti.BalancedTensorProduct.moduleLeft`, a second `Module R N` structure besides the given one
which balances the tensor product, so the two cannot be told apart by instance search. The
comparison is therefore built directly from the universal properties of the two tensor products,
passing the ground-ring action on `N` explicitly.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., §IX.6, p. 226, for the
  description of the tensor product over a ring by the balancing relations.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MulOpposite

universe u

namespace TauCeti.BalancedTensorProduct

variable {R : Type u} [CommRing R]

/-- An `R`-module viewed as a right `R`-module. -/
private abbrev opObj (X : ModuleCat.{u} R) : ModuleCat.{u} Rᵐᵒᵖ :=
  (ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X

/-- On an `R`-module viewed as a right `R`-module, the ground-ring action `moduleRight` used by
`functor R R` is the given action. -/
private theorem moduleRight_smul_eq (X : ModuleCat.{u} R) (r : R) (x : (opObj X)) :
    @HSMul.hSMul R _ _ (@instHSMul _ _ (moduleRight R (opObj X)).toSMul) r x =
      @HSMul.hSMul R X X _ r x :=
  -- Restriction of scalars acts through `(RingEquiv.toOpposite R).symm (op r) = r`.
  (moduleRight_smul R _ r x).trans rfl

/-- On an `R`-module, the ground-ring action `moduleLeft` used by `functor R R` is the given
action. -/
private theorem moduleLeft_smul_eq (N : ModuleCat.{u} R) (r : R) (n : N) :
    @HSMul.hSMul R _ _ (@instHSMul _ _ (moduleLeft R N).toSMul) r n = r • n :=
  -- `algebraMap R R` is the identity.
  (moduleLeft_smul R _ r n).trans rfl

/-- The pure tensor `x ⊗ₜ n` of `X ⊗ N`. -/
private def tmulRight (X N : ModuleCat.{u} R) (x : X) (n : N) : (X ⊗ N : ModuleCat.{u} R) :=
  x ⊗ₜ[R] n

private theorem tmulRight_add_left (X N : ModuleCat.{u} R) (x x' : X) (n : N) :
    tmulRight X N (x + x') n = tmulRight X N x n + tmulRight X N x' n :=
  TensorProduct.add_tmul x x' n

private theorem tmulRight_add_right (X N : ModuleCat.{u} R) (x : X) (n n' : N) :
    tmulRight X N x (n + n') = tmulRight X N x n + tmulRight X N x n' :=
  TensorProduct.tmul_add x n n'

private theorem tmulRight_smul_left (X N : ModuleCat.{u} R) (r : R) (x : X) (n : N) :
    tmulRight X N (r • x) n = r • tmulRight X N x n :=
  (TensorProduct.smul_tmul' r x n).symm

private theorem tmulRight_smul_right (X N : ModuleCat.{u} R) (r : R) (x : X) (n : N) :
    tmulRight X N x (r • n) = r • tmulRight X N x n :=
  TensorProduct.tmul_smul r x n

/-- The bilinear map `(x, n) ↦ x ⊗ₜ n`, for the ground-ring actions used by `functor R R`. -/
private def tmulRightBilin (X N : ModuleCat.{u} R) :
    letI := moduleRight R (opObj X)
    letI := moduleLeft R N
    (opObj X) →ₗ[R] N →ₗ[R] (X ⊗ N : ModuleCat.{u} R) :=
  letI := moduleRight R (opObj X)
  letI := moduleLeft R N
  LinearMap.mk₂ R (tmulRight X N) (tmulRight_add_left X N)
    (fun r x n ↦ by
      rw [moduleRight_smul_eq]
      exact tmulRight_smul_left X N r x n)
    (tmulRight_add_right X N)
    (fun r x n ↦ by
      rw [moduleLeft_smul_eq]
      exact tmulRight_smul_right X N r x n)

private theorem tmulRightBilin_balance (X N : ModuleCat.{u} R) (a : R) (x : (opObj X)) (n : N) :
    tmulRightBilin X N (op a • x) n = tmulRightBilin X N x (a • n) :=
  -- Restriction of scalars acts through `(RingEquiv.toOpposite R).symm (op a) = a`.
  TensorProduct.smul_tmul (M := X) a x n

/-- The pure tensor `x ⊗ n` of the balanced tensor product of `X`, viewed as a right `R`-module,
with `N`. -/
private def tmulLeft (X N : ModuleCat.{u} R) (x : X) (n : N) : tensorObj R (opObj X) N :=
  letI := moduleRight R (opObj X)
  letI := moduleLeft R N
  -- The balancing action on `N` is its given `R`-module structure, not `moduleLeft`.
  @tmul R R (opObj X) N _ _ _ _ _ _ _ N.isModule x n

private theorem tmulLeft_add_left (X N : ModuleCat.{u} R) (x x' : X) (n : N) :
    tmulLeft X N (x + x') n = tmulLeft X N x n + tmulLeft X N x' n :=
  let := moduleRight R (opObj X)
  let := moduleLeft R N
  @add_tmul R R (opObj X) N _ _ _ _ _ _ _ N.isModule x x' n

private theorem tmulLeft_add_right (X N : ModuleCat.{u} R) (x : X) (n n' : N) :
    tmulLeft X N x (n + n') = tmulLeft X N x n + tmulLeft X N x n' :=
  let := moduleRight R (opObj X)
  let := moduleLeft R N
  @tmul_add R R (opObj X) N _ _ _ _ _ _ _ N.isModule x n n'

private theorem tmulLeft_smul_left (X N : ModuleCat.{u} R) (r : R) (x : X) (n : N) :
    tmulLeft X N (r • x) n = r • tmulLeft X N x n :=
  let := moduleRight R (opObj X)
  let := moduleLeft R N
  (congrArg (fun y ↦ @tmul R R (opObj X) N _ _ _ _ _ _ _ N.isModule y n)
    (moduleRight_smul_eq X r x)).symm.trans
    (@smul_tmul R R (opObj X) N _ _ _ _ _ _ _ N.isModule r x n)

private theorem tmulLeft_smul_right (X N : ModuleCat.{u} R) (r : R) (x : X) (n : N) :
    tmulLeft X N x (r • n) = r • tmulLeft X N x n :=
  let := moduleRight R (opObj X)
  let := moduleLeft R N
  (congrArg (fun y ↦ @tmul R R (opObj X) N _ _ _ _ _ _ _ N.isModule x y)
    (moduleLeft_smul_eq N r n)).symm.trans
    (@tmul_smul R R (opObj X) N _ _ _ _ _ _ _ N.isModule r x n)

/-- The map `x ⊗ n ↦ x ⊗ₜ n` from the balanced tensor product. -/
private def toTensorObj (X N : ModuleCat.{u} R) : tensorObj R (opObj X) N ⟶ X ⊗ N :=
  letI := moduleRight R (opObj X)
  letI := moduleLeft R N
  ModuleCat.ofHom <| @lift R R (opObj X) N _ _ _ _ _ _ _ N.isModule _ _ _ (tmulRightBilin X N)
    (tmulRightBilin_balance X N)

private theorem toTensorObj_tmulLeft (X N : ModuleCat.{u} R) (x : X) (n : N) :
    toTensorObj X N (tmulLeft X N x n) = tmulRight X N x n :=
  let := moduleRight R (opObj X)
  let := moduleLeft R N
  @lift_tmul R R (opObj X) N _ _ _ _ _ _ _ N.isModule _ _ _ (tmulRightBilin X N)
    (tmulRightBilin_balance X N) x n

/-- The map `x ⊗ₜ n ↦ x ⊗ n` to the balanced tensor product. -/
private def ofTensorObj (X N : ModuleCat.{u} R) : X ⊗ N ⟶ tensorObj R (opObj X) N :=
  ModuleCat.ofHom <| TensorProduct.lift <| LinearMap.mk₂ R (tmulLeft X N) (tmulLeft_add_left X N)
    (tmulLeft_smul_left X N) (tmulLeft_add_right X N) (tmulLeft_smul_right X N)

private theorem ofTensorObj_tmul (X N : ModuleCat.{u} R) (x : X) (n : N) :
    ofTensorObj X N (x ⊗ₜ[R] n) = tmulLeft X N x n :=
  (rfl)

/-- For `R`-modules `X` and `N`, the balanced tensor product of `X`, viewed as a right `R`-module,
with `N` is the monoidal tensor product `X ⊗ N` in `ModuleCat R`. -/
def tensorObjIsoTensorObj (X N : ModuleCat.{u} R) :
    tensorObj R ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X) N ≅
      X ⊗ N where
  hom := toTensorObj X N
  inv := ofTensorObj X N
  hom_inv_id := tensorObj_hom_ext R fun x n ↦ by
    rw [ModuleCat.comp_apply, ModuleCat.id_apply]
    exact (congrArg (ofTensorObj X N) (toTensorObj_tmulLeft X N x n)).trans
      (ofTensorObj_tmul X N x n)
  inv_hom_id := ModuleCat.MonoidalCategory.tensor_ext fun x n ↦
    (congrArg (toTensorObj X N) (ofTensorObj_tmul X N x n)).trans (toTensorObj_tmulLeft X N x n)

/-- `tensorObjIsoTensorObj` sends `x ⊗ n` to `x ⊗ₜ n`. In the balanced tensor product the ground
ring `R` acts on `N` through `moduleLeft`, while the balancing action is the given one. -/
theorem tensorObjIsoTensorObj_hom_tmul (X N : ModuleCat.{u} R) (x : X) (n : N) :
    (letI := moduleRight R
       ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X)
     (tensorObjIsoTensorObj X N).hom
       (@tmul R R ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X) N
         _ _ _ _ _ _ (moduleLeft R N) _ x n)) =
      x ⊗ₜ[R] n :=
  toTensorObj_tmulLeft X N x n

/-- The inverse of `tensorObjIsoTensorObj` sends `x ⊗ₜ n` to `x ⊗ n`. -/
theorem tensorObjIsoTensorObj_inv_tmul (X N : ModuleCat.{u} R) (x : X) (n : N) :
    (tensorObjIsoTensorObj X N).inv (x ⊗ₜ[R] n) =
      letI := moduleRight R
        ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X)
      @tmul R R ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X) N
        _ _ _ _ _ _ (moduleLeft R N) _ x n :=
  ofTensorObj_tmul X N x n

/-- `tensorObjIsoTensorObj` is natural in both factors. -/
@[reassoc]
theorem tensorHom_comp_tensorObjIsoTensorObj_hom {X X' : ModuleCat.{u} R} (f : X ⟶ X')
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    tensorHom R ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).map f) g ≫
        (tensorObjIsoTensorObj X' N').hom =
      (tensorObjIsoTensorObj X N).hom ≫ (f ⊗ₘ g) :=
  tensorObj_hom_ext R fun x n ↦ by
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, tensorHom_tmul]
    exact (toTensorObj_tmulLeft X' N' (f x) (g n)).trans
      ((ModuleCat.MonoidalCategory.tensorHom_tmul f g x n).symm.trans
        (congrArg (f ⊗ₘ g) (toTensorObj_tmulLeft X N x n).symm))

variable (R) in
/-- Over a commutative ring `R`, the balanced tensor product bifunctor, with its first argument an
`R`-module viewed as a right `R`-module, is the tensor product bifunctor of the monoidal category
`ModuleCat R`. -/
def functorIsoTensoringLeft :
    ModuleCat.restrictScalars.{u} (RingEquiv.toOpposite R).symm.toRingHom ⋙ functor R R ≅
      tensoringLeft (ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (tensorObjIsoTensorObj X) fun g ↦ by
      have h := tensorHom_comp_tensorObjIsoTensorObj_hom (𝟙 X) g
      rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
      simp only [Functor.comp_obj, functor_obj_map, curriedTensor_obj_map]
      -- The goal and `h` now differ only in the implicit objects of `≫`, which agree by the `rfl`
      -- lemmas `functor_obj_obj` and `curriedTensor_obj_obj`.
      exact h)
    fun f ↦ by
      ext N : 2
      have h := tensorHom_comp_tensorObjIsoTensorObj_hom f (𝟙 N)
      rw [MonoidalCategory.tensorHom_id] at h
      simp only [NatTrans.comp_app, Functor.comp_map, functor_map_app, curriedTensor_map_app]
      -- The components `(NatIso.ofComponents _ _).hom.app N` of the goal are
      -- `(tensorObjIsoTensorObj _ N).hom` by the `rfl` lemma `NatIso.ofComponents_hom_app`, and
      -- the implicit objects of `≫` agree as above.
      exact h

@[simp]
theorem functorIsoTensoringLeft_hom_app_app (X N : ModuleCat.{u} R) :
    ((functorIsoTensoringLeft R).hom.app X).app N = (tensorObjIsoTensorObj X N).hom :=
  (rfl)

@[simp]
theorem functorIsoTensoringLeft_inv_app_app (X N : ModuleCat.{u} R) :
    ((functorIsoTensoringLeft R).inv.app X).app N = (tensorObjIsoTensorObj X N).inv :=
  (rfl)

/-! ### Tensoring on the right -/

/-- An `R`-module viewed as a right `Rᵐᵒᵖ`-module. -/
private abbrev opOpObj (Y : ModuleCat.{u} R) : ModuleCat.{u} Rᵐᵒᵖᵐᵒᵖ :=
  (ModuleCat.restrictScalars (RingEquiv.opOp R).symm.toRingHom).obj Y

/-- On an `R`-module viewed as a right `Rᵐᵒᵖ`-module, the ground-ring action `moduleRight` used by
`functor R Rᵐᵒᵖ` is the given action. -/
private theorem moduleRight_opOpObj_smul_eq (Y : ModuleCat.{u} R) (r : R) (y : opOpObj Y) :
    @HSMul.hSMul R _ _ (@instHSMul _ _ (moduleRight R (opOpObj Y)).toSMul) r y =
      @HSMul.hSMul R Y Y _ r y :=
  -- Restriction of scalars acts through `(RingEquiv.opOp R).symm (op (op r)) = r`.
  (moduleRight_smul R _ r y).trans rfl

/-- On an `R`-module viewed as a left `Rᵐᵒᵖ`-module, the ground-ring action `moduleLeft` used by
`functor R Rᵐᵒᵖ` is the given action. -/
private theorem moduleLeft_opObj_smul_eq (X : ModuleCat.{u} R) (r : R) (x : opObj X) :
    @HSMul.hSMul R _ _ (@instHSMul _ _ (moduleLeft R (opObj X)).toSMul) r x =
      @HSMul.hSMul R X X _ r x :=
  -- Restriction of scalars acts through `(RingEquiv.toOpposite R).symm (op r) = r`.
  (moduleLeft_smul R _ r x).trans rfl

/-- The bilinear map `(y, x) ↦ x ⊗ₜ y`, for the ground-ring actions used by `functor R Rᵐᵒᵖ`. -/
private def tmulRightSwapBilin (X Y : ModuleCat.{u} R) :
    letI := moduleRight R (opOpObj Y)
    letI := moduleLeft R (opObj X)
    (opOpObj Y) →ₗ[R] (opObj X) →ₗ[R] (X ⊗ Y : ModuleCat.{u} R) :=
  letI := moduleRight R (opOpObj Y)
  letI := moduleLeft R (opObj X)
  LinearMap.mk₂ R (fun y x ↦ tmulRight X Y x y)
    (fun y y' x ↦ tmulRight_add_right X Y x y y')
    (fun r y x ↦ by
      rw [moduleRight_opOpObj_smul_eq]
      exact tmulRight_smul_right X Y r x y)
    (fun y x x' ↦ tmulRight_add_left X Y x x' y)
    (fun r y x ↦ by
      rw [moduleLeft_opObj_smul_eq]
      exact tmulRight_smul_left X Y r x y)

private theorem tmulRightSwapBilin_balance (X Y : ModuleCat.{u} R) (a : Rᵐᵒᵖ) (y : opOpObj Y)
    (x : opObj X) :
    tmulRightSwapBilin X Y (op a • y) x = tmulRightSwapBilin X Y y (a • x) :=
  -- Both restrictions of scalars act through `unop a`.
  (TensorProduct.smul_tmul (M := X) (N := Y) a.unop x y).symm

/-- The pure tensor `y ⊗ x` of the balanced tensor product of `Y`, viewed as a right
`Rᵐᵒᵖ`-module, with `X`, viewed as a left `Rᵐᵒᵖ`-module. -/
private def tmulLeftSwap (X Y : ModuleCat.{u} R) (x : X) (y : Y) :
    tensorObj R (opOpObj Y) (opObj X) :=
  letI := moduleRight R (opOpObj Y)
  letI := moduleLeft R (opObj X)
  tmul R Rᵐᵒᵖ (M := opOpObj Y) (N := opObj X) y x

/-- The map `y ⊗ x ↦ x ⊗ₜ y` from the balanced tensor product. -/
private def toTensorObjSwap (X Y : ModuleCat.{u} R) :
    tensorObj R (opOpObj Y) (opObj X) ⟶ X ⊗ Y :=
  letI := moduleRight R (opOpObj Y)
  letI := moduleLeft R (opObj X)
  ModuleCat.ofHom <| lift (tmulRightSwapBilin X Y) (tmulRightSwapBilin_balance X Y)

private theorem toTensorObjSwap_tmulLeftSwap (X Y : ModuleCat.{u} R) (x : X) (y : Y) :
    toTensorObjSwap X Y (tmulLeftSwap X Y x y) = tmulRight X Y x y :=
  letI := moduleRight R (opOpObj Y)
  letI := moduleLeft R (opObj X)
  lift_tmul (tmulRightSwapBilin X Y) (tmulRightSwapBilin_balance X Y) y x

/-- The map `x ⊗ₜ y ↦ y ⊗ x` to the balanced tensor product. -/
private def ofTensorObjSwap (X Y : ModuleCat.{u} R) :
    X ⊗ Y ⟶ tensorObj R (opOpObj Y) (opObj X) :=
  letI := moduleRight R (opOpObj Y)
  letI := moduleLeft R (opObj X)
  ModuleCat.ofHom <| TensorProduct.lift <| LinearMap.mk₂ R (tmulLeftSwap X Y)
    (fun x x' y ↦ tmul_add R Rᵐᵒᵖ (M := opOpObj Y) (N := opObj X) y x x')
    (fun r x y ↦
      (congrArg (fun z ↦ tmul R Rᵐᵒᵖ (M := opOpObj Y) (N := opObj X) y z)
        (moduleLeft_opObj_smul_eq X r x)).symm.trans
        (tmul_smul R Rᵐᵒᵖ (M := opOpObj Y) (N := opObj X) r y x))
    (fun x y y' ↦ add_tmul R Rᵐᵒᵖ (M := opOpObj Y) (N := opObj X) y y' x)
    (fun r x y ↦
      (congrArg (fun z ↦ tmul R Rᵐᵒᵖ (M := opOpObj Y) (N := opObj X) z x)
        (moduleRight_opOpObj_smul_eq Y r y)).symm.trans
        (smul_tmul R Rᵐᵒᵖ (M := opOpObj Y) (N := opObj X) r y x))

private theorem ofTensorObjSwap_tmul (X Y : ModuleCat.{u} R) (x : X) (y : Y) :
    ofTensorObjSwap X Y (x ⊗ₜ[R] y) = tmulLeftSwap X Y x y :=
  (rfl)

/-- For `R`-modules `X` and `Y`, the balanced tensor product over `Rᵐᵒᵖ` of `Y`, viewed as a right
`Rᵐᵒᵖ`-module, with `X`, viewed as a left `Rᵐᵒᵖ`-module, is the monoidal tensor product `X ⊗ Y` in
`ModuleCat R`. -/
def tensorObjMulOppositeIsoTensorObj (X Y : ModuleCat.{u} R) :
    tensorObj R ((ModuleCat.restrictScalars (RingEquiv.opOp R).symm.toRingHom).obj Y)
        ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X) ≅
      X ⊗ Y where
  hom := toTensorObjSwap X Y
  inv := ofTensorObjSwap X Y
  hom_inv_id := tensorObj_hom_ext R fun y x ↦ by
    rw [ModuleCat.comp_apply, ModuleCat.id_apply]
    exact (congrArg (ofTensorObjSwap X Y) (toTensorObjSwap_tmulLeftSwap X Y x y)).trans
      (ofTensorObjSwap_tmul X Y x y)
  inv_hom_id := ModuleCat.MonoidalCategory.tensor_ext fun x y ↦
    (congrArg (toTensorObjSwap X Y) (ofTensorObjSwap_tmul X Y x y)).trans
      (toTensorObjSwap_tmulLeftSwap X Y x y)

/-- `tensorObjMulOppositeIsoTensorObj` sends `y ⊗ x` to `x ⊗ₜ y`. -/
theorem tensorObjMulOppositeIsoTensorObj_hom_tmul (X Y : ModuleCat.{u} R) (x : X) (y : Y) :
    (letI := moduleRight R
       ((ModuleCat.restrictScalars (RingEquiv.opOp R).symm.toRingHom).obj Y)
     letI := moduleLeft R
       ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X)
     (tensorObjMulOppositeIsoTensorObj X Y).hom
       (tmul R Rᵐᵒᵖ (M := (ModuleCat.restrictScalars (RingEquiv.opOp R).symm.toRingHom).obj Y)
         (N := (ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X) y x)) =
      x ⊗ₜ[R] y :=
  toTensorObjSwap_tmulLeftSwap X Y x y

/-- The inverse of `tensorObjMulOppositeIsoTensorObj` sends `x ⊗ₜ y` to `y ⊗ x`. -/
theorem tensorObjMulOppositeIsoTensorObj_inv_tmul (X Y : ModuleCat.{u} R) (x : X) (y : Y) :
    (tensorObjMulOppositeIsoTensorObj X Y).inv (x ⊗ₜ[R] y) =
      letI := moduleRight R
        ((ModuleCat.restrictScalars (RingEquiv.opOp R).symm.toRingHom).obj Y)
      letI := moduleLeft R
        ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X)
      tmul R Rᵐᵒᵖ (M := (ModuleCat.restrictScalars (RingEquiv.opOp R).symm.toRingHom).obj Y)
        (N := (ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).obj X) y x :=
  ofTensorObjSwap_tmul X Y x y

/-- `tensorObjMulOppositeIsoTensorObj` is natural in both factors. -/
@[reassoc]
theorem tensorHom_comp_tensorObjMulOppositeIsoTensorObj_hom {X X' : ModuleCat.{u} R}
    (f : X ⟶ X') {Y Y' : ModuleCat.{u} R} (g : Y ⟶ Y') :
    tensorHom R ((ModuleCat.restrictScalars (RingEquiv.opOp R).symm.toRingHom).map g)
          ((ModuleCat.restrictScalars (RingEquiv.toOpposite R).symm.toRingHom).map f) ≫
        (tensorObjMulOppositeIsoTensorObj X' Y').hom =
      (tensorObjMulOppositeIsoTensorObj X Y).hom ≫ (f ⊗ₘ g) :=
  tensorObj_hom_ext R fun y x ↦ by
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, tensorHom_tmul]
    exact (toTensorObjSwap_tmulLeftSwap X' Y' (f x) (g y)).trans
      ((ModuleCat.MonoidalCategory.tensorHom_tmul f g x y).symm.trans
        (congrArg (f ⊗ₘ g) (toTensorObjSwap_tmulLeftSwap X Y x y).symm))

variable (R) in
/-- Over a commutative ring `R`, the balanced tensor product bifunctor over `Rᵐᵒᵖ`, with both
arguments `R`-modules viewed as modules over `Rᵐᵒᵖ` and with its arguments swapped, is the tensor
product bifunctor `tensoringRight` of the monoidal category `ModuleCat R`: its value at `Y` and `X`
is `Y ⊗_{Rᵐᵒᵖ} X ≅ X ⊗ Y`. -/
def functorMulOppositeIsoTensoringRight :
    ModuleCat.restrictScalars.{u} (RingEquiv.opOp R).symm.toRingHom ⋙ functor R Rᵐᵒᵖ ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (ModuleCat.restrictScalars.{u} (RingEquiv.toOpposite R).symm.toRingHom) ≅
      tensoringRight (ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun Y ↦ NatIso.ofComponents (fun X ↦ tensorObjMulOppositeIsoTensorObj X Y) fun f ↦ by
      have h := tensorHom_comp_tensorObjMulOppositeIsoTensorObj_hom f (𝟙 Y)
      rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id] at h
      simp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, Functor.comp_map,
        functor_obj_map, Functor.flip_obj_map, curriedTensor_map_app]
      -- The goal and `h` now differ only in the implicit objects of `≫`, which agree by the `rfl`
      -- lemmas `functor_obj_obj` and `curriedTensor_obj_obj`.
      exact h)
    fun g ↦ by
      ext X : 2
      have h := tensorHom_comp_tensorObjMulOppositeIsoTensorObj_hom (𝟙 X) g
      rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
      simp only [NatTrans.comp_app, Functor.comp_map, Functor.whiskeringLeft_obj_map,
        Functor.whiskerLeft_app, functor_map_app, Functor.flip_map_app, curriedTensor_obj_map]
      -- The components `(NatIso.ofComponents _ _).hom.app X` of the goal are
      -- `(tensorObjMulOppositeIsoTensorObj X _).hom` by the `rfl` lemma
      -- `NatIso.ofComponents_hom_app`, and the implicit objects of `≫` agree as above.
      exact h

@[simp]
theorem functorMulOppositeIsoTensoringRight_hom_app_app (Y X : ModuleCat.{u} R) :
    ((functorMulOppositeIsoTensoringRight R).hom.app Y).app X =
      (tensorObjMulOppositeIsoTensorObj X Y).hom :=
  (rfl)

@[simp]
theorem functorMulOppositeIsoTensoringRight_inv_app_app (Y X : ModuleCat.{u} R) :
    ((functorMulOppositeIsoTensoringRight R).inv.app Y).app X =
      (tensorObjMulOppositeIsoTensorObj X Y).inv :=
  (rfl)

end TauCeti.BalancedTensorProduct
