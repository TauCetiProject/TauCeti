/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Hom
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.SingleObj
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj

/-!
# The tensor–Hom adjunction for bimodules over rings

For rings `A` and `B` and an `(A, B)`-bimodule `M` (a left `A`-module with a commuting right
`B`-action, written as a left `Bᵐᵒᵖ`-action), this file defines

* `TauCeti.BalancedTensorProduct.bimodLeftFunctor A B M : ModuleCat B ⥤ ModuleCat A`, the functor
  `M ⊗_B -`, with the left `A`-action of `TauCeti.BalancedTensorProduct.leftModule`;
* `TauCeti.BalancedTensorProduct.bimodHomRight A B M : ModuleCat A ⥤ ModuleCat B`, the functor
  `Hom_A(M, -)`, where `b` acts by `(b • f)(m) = f(m b)`;
* `TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction`, the adjunction
  `bimodLeftFunctor A B M ⊣ bimodHomRight A B M`.

The adjunction is not proved directly. The bimodule `M` gives a bimodule
`TauCeti.ModCat.Bimod.singleObjOf A B M` between the one-object categories `SingleObj Aᵐᵒᵖ` and
`SingleObj Bᵐᵒᵖ`. Under the equivalences `TauCeti.moduleCatEquivModCat` between modules over a
ring and modules over its one-object category, `M ⊗_B -` corresponds to tensoring with this
bimodule (`TauCeti.BalancedTensorProduct.tensorLeftIso`) and `Hom_A(M, -)` corresponds to
`TauCeti.ModCat.Bimod.homCovLeft` (`TauCeti.BalancedTensorProduct.homCovLeftIso`). The adjunction
is transported from the tensor–Hom adjunction `TauCeti.ModCat.Bimod.tensorLeftHomAdjunction` for
modules over preadditive categories. Under it, a map `φ : M ⊗_B N ⟶ X` corresponds to
`n ↦ (m ↦ φ (m ⊗ n))` (`bimodLeftHomAdjunction_homEquiv_apply_hom_apply_apply`).

## References

* R. Wisbauer, *Foundations of module and ring theory*, Gordon and Breach, 1991, §12.12
  (Hom-tensor relation), pp. 98–99: for an `(S, R)`-bimodule `U`, a left `R`-module `M`, and a
  left `S`-module `N`, `δ ↦ [m ↦ (- ⊗ m) δ]` is an isomorphism
  `Hom_S(U ⊗_R M, N) ≅ Hom_R(M, Hom_S(U, N))`, natural in `M` and `N`. Here `S = A`, `R = B`,
  `U = M`.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u t v

namespace TauCeti.BalancedTensorProduct

variable (A : Type u) [Ring A] (B : Type t) [Ring B] (M : Type v) [AddCommGroup M] [Module A M]
  [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

attribute [local instance 100] leftModule

/-- The left `A`-module `M ⊗_B N`. -/
-- Exposed so that its values are balanced tensor products, whose elements are sums of pure tensors.
@[expose]
def bimodLeftFunctor : ModuleCat.{v} B ⥤ ModuleCat.{v} A where
  obj N := ModuleCat.of A (BalancedTensorProduct ℤ B M N)
  map {N N'} g := ModuleCat.ofHom
    { toFun := lTensor ℤ M g.hom
      map_add' := map_add _
      map_smul' a z := by
        induction z using induction_on with
        | ht m n => simp
        | ha x y hx hy => simp [hx, hy] }
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ LinearMap.congr_fun lTensor_id z
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun z ↦
    LinearMap.congr_fun (lTensor_comp f.hom g.hom) z

/-- `A` acts on `M ⊗_B N` through `M`. -/
theorem bimodLeftFunctor_obj_smul_tmul (N : ModuleCat.{v} B) (a : A) (m : M) (n : N) :
    a • (tmul ℤ B m n : (bimodLeftFunctor A B M).obj N) = tmul ℤ B (a • m) n :=
  smul_tmul_left A a m n

/-- `M ⊗_B -` applies a map to the second factor. -/
@[simp]
theorem bimodLeftFunctor_map_hom_tmul {N N' : ModuleCat.{v} B} (g : N ⟶ N') (m : M) (n : N) :
    ((bimodLeftFunctor A B M).map g).hom (tmul ℤ B m n) = tmul ℤ B m (g.hom n) :=
  lTensor_tmul g.hom m n

/-- `b ↦ (f ↦ f ∘ (op b • -))`, the ring map through which `B` acts on `Hom_A(M, X)`. -/
private def toDomMulAct : B →+* (Bᵐᵒᵖ)ᵈᵐᵃ where
  toFun b := DomMulAct.mk (MulOpposite.op b)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The left `B`-module structure on `Hom_A(M, X)` for an `(A, B)`-bimodule `M`: `b` acts by
precomposition with the right action `m ↦ m b` of `b` on `M`. It is not an instance, since `B`
might act on `Hom_A(M, X)` in other ways, for instance through `X`. -/
@[instance_reducible]
def bimodHomModule (X : Type*) [AddCommGroup X] [Module A X] : Module B (M →ₗ[A] X) :=
  Module.compHom (M →ₗ[A] X) (toDomMulAct B)

/-- On `Hom_A(M, X)`, `b` acts by precomposition with `m ↦ op b • m`. -/
@[simp]
theorem bimodHomModule_smul_apply (X : Type*) [AddCommGroup X] [Module A X] (b : B)
    (f : M →ₗ[A] X) (m : M) :
    letI := bimodHomModule A B M X
    (b • f) m = f (MulOpposite.op b • m) :=
  DomMulAct.smul_linearMap_apply _ f m

/-- The functor `Hom_A(M, -) : ModuleCat A ⥤ ModuleCat B` for an `(A, B)`-bimodule `M`, with the
left `B`-action `bimodHomModule`. It is right adjoint to `M ⊗_B -`
(`TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction`). -/
-- Exposed so that its values are modules of linear maps, whose elements apply to `M`.
@[expose]
def bimodHomRight : ModuleCat.{v} A ⥤ ModuleCat.{v} B where
  obj X :=
    letI := bimodHomModule A B M X
    ModuleCat.of B (M →ₗ[A] X)
  map {X Y} g :=
    letI := bimodHomModule A B M X
    letI := bimodHomModule A B M Y
    ModuleCat.ofHom
      { toFun f := g.hom ∘ₗ f
        map_add' f f' := LinearMap.comp_add f f' g.hom
        map_smul' b f := LinearMap.ext fun m ↦ by
          simp only [RingHom.id_apply, LinearMap.comp_apply, bimodHomModule_smul_apply] }
  map_id _ := (rfl)
  map_comp _ _ := (rfl)

instance (X : ModuleCat.{v} A) : CoeFun ((bimodHomRight A B M).obj X) fun _ ↦ M → X where
  coe f := DFunLike.coe (F := M →ₗ[A] X) f

/-- `Hom_A(M, -)` acts on maps by postcomposition. -/
@[simp]
theorem bimodHomRight_map_hom_apply_apply {X Y : ModuleCat.{v} A} (g : X ⟶ Y)
    (f : (bimodHomRight A B M).obj X) (m : M) :
    ((bimodHomRight A B M).map g).hom f m = g.hom (f m) :=
  (rfl)

section Comparison

variable [Small.{v} B]

open ModCat ModCat.Bimod

/-- At each object, the coend tensor of the right slice of `singleObjOf A B M` with the left
module given by `N` is the balanced tensor product `M ⊗_B N`. -/
private def tensorValueIso (d : SingleObj Aᵐᵒᵖ) (N : ModuleCat.{v} B) :
    ModCat.tensorObj ((singleObjOf A B M).sliceRight d) ((moduleCatEquivModCat B).functor.obj N) ≅
      AddCommGrpCat.of (BalancedTensorProduct ℤ B M N) :=
  (ModCat.tensor.flip.obj _).mapIso (singleObjOfSliceRightIso A B M d) ≪≫
    ModuleCat.tensorObjSingleObjIso (ModuleCat.of Bᵐᵒᵖ M) N

private theorem tensorValueIso_hom_tmul (d : SingleObj Aᵐᵒᵖ) (N : ModuleCat.{v} B)
    (c : SingleObj Bᵐᵒᵖ)
    (m : ((singleObjOf A B M).sliceRight d).obj.obj (op (op c)))
    (n : ((moduleCatEquivModCat B).functor.obj N).obj.obj (op c)) :
    (tensorValueIso A B M d N).hom (ModCat.tmul c m n) = tmul ℤ B (M := M) (N := N) m n :=
  -- The first factor of the composite acts on pure tensors by the identity of `M`.
  (congrArg (ModuleCat.tensorObjSingleObjIso (ModuleCat.of Bᵐᵒᵖ M) N).hom
    (ModCat.tensor_map_app_tmul (singleObjOfSliceRightIso A B M d).hom _ c m n)).trans
    ((ModuleCat.tensorObjSingleObjIso_hom_tmul (ModuleCat.of Bᵐᵒᵖ M) c _ n).trans
      (congrArg (fun x : M ↦ tmul ℤ B (N := N) x n)
        (singleObjOfSliceRightIso_hom_hom_app_apply A B M d _ m)))

/-- Tensoring with `singleObjOf A B M` sends the left module given by `N` to the left module
given by `M ⊗_B N`. -/
private def tensorLeftObjIso (N : ModuleCat.{v} B) :
    (tensorLeft (singleObjOf A B M)).obj ((moduleCatEquivModCat B).functor.obj N) ≅
      (moduleCatEquivModCat A).functor.obj ((bimodLeftFunctor A B M).obj N) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun d ↦ tensorValueIso A B M d.unop N)
    fun {d d'} f ↦ by
      apply ModCat.tensorObj_hom_ext
      intro c m n
      -- Both sides send `m ⊗ n` to `a • (m ⊗ n) = (a • m) ⊗ n`, where `a` is the element of `A`
      -- underlying `f`.
      have h₁ : (((tensorLeft (singleObjOf A B M)).obj
            ((moduleCatEquivModCat B).functor.obj N)).obj.map f ≫
              (tensorValueIso A B M d'.unop N).hom) (ModCat.tmul c m n) =
          (MulOpposite.unop f.unop : A) • tmul ℤ B (M := M) (N := N) m n :=
        (congrArg (tensorValueIso A B M d'.unop N).hom
          (tensorLeft_obj_obj_map_tmul _ _ f c m n)).trans
          ((tensorValueIso_hom_tmul A B M d'.unop N c _ n).trans
            ((congrArg (fun x : M ↦ tmul ℤ B (N := N) x n)
              (singleObjOf_sliceLeft_obj_map_apply A B M c f m)).trans
              (bimodLeftFunctor_obj_smul_tmul A B M N _ m n).symm))
      have h₂ : ((tensorValueIso A B M d.unop N).hom ≫
            ((moduleCatEquivModCat A).functor.obj ((bimodLeftFunctor A B M).obj N)).obj.map f)
              (ModCat.tmul c m n) =
          (MulOpposite.unop f.unop : A) • tmul ℤ B (M := M) (N := N) m n :=
        (congrArg
          (((moduleCatEquivModCat A).functor.obj ((bimodLeftFunctor A B M).obj N)).obj.map f)
          (tensorValueIso_hom_tmul A B M d.unop N c m n)).trans
          (ConcreteCategory.congr_hom (moduleCatEquivModCat_functor_obj_obj_map A _ f) _)
      exact h₁.trans h₂.symm)

/-- Tensoring with `singleObjOf A B M` over `SingleObj Bᵐᵒᵖ` is `M ⊗_B -`. -/
def tensorLeftIso : (moduleCatEquivModCat B).functor ⋙ tensorLeft (singleObjOf A B M) ≅
    bimodLeftFunctor A B M ⋙ (moduleCatEquivModCat A).functor :=
  NatIso.ofComponents (tensorLeftObjIso A B M) fun {N N'} g ↦ by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    apply ModCat.tensorObj_hom_ext
    intro c m n
    -- Both sides send `m ⊗ n` to `m ⊗ g n`.
    have h₁ : (tensorValueIso A B M d.unop N').hom
          (((tensorLeft (singleObjOf A B M)).map ((moduleCatEquivModCat B).functor.map g)).hom.app d
            (ModCat.tmul c m n)) = tmul ℤ B (M := M) m (g.hom n) :=
      (congrArg (tensorValueIso A B M d.unop N').hom
        (tensorLeft_map_hom_app_tmul _ _ d c m n)).trans
        (tensorValueIso_hom_tmul A B M d.unop N' c m _)
    have h₂ : ((moduleCatEquivModCat A).functor.map ((bimodLeftFunctor A B M).map g)).hom.app d
          ((tensorValueIso A B M d.unop N).hom (ModCat.tmul c m n)) =
        tmul ℤ B (M := M) m (g.hom n) :=
      (congrArg ((bimodLeftFunctor A B M).map g).hom
        (tensorValueIso_hom_tmul A B M d.unop N c m n)).trans
        (bimodLeftFunctor_map_hom_tmul A B M g m n)
    exact h₁.trans h₂.symm

/-- `tensorLeftIso` sends `m ⊗ n` in the coend to `m ⊗ n` in the balanced tensor product. -/
@[simp]
theorem tensorLeftIso_hom_app_hom_app_tmul (N : ModuleCat.{v} B) (d : (SingleObj Aᵐᵒᵖ)ᵒᵖ)
    (c : SingleObj Bᵐᵒᵖ) (m : ((singleObjOf A B M).sliceRight d.unop).obj.obj (op (op c)))
    (n : ((moduleCatEquivModCat B).functor.obj N).obj.obj (op c)) :
    dsimp% only [Functor.comp_obj, moduleCatEquivModCat_functor_obj_obj_obj]
      (((tensorLeftIso A B M).hom.app N).hom.app d (ModCat.tmul c m n) =
        tmul ℤ B (M := M) (N := N) m n) :=
  tensorValueIso_hom_tmul A B M d.unop N c m n

end Comparison

section HomComparison

open ModCat ModCat.Bimod

/-- Maps from a left slice of `singleObjOf A B M` to the left module given by `X` are the
`A`-linear maps `M → X`, by evaluation at the unique object. -/
private def sliceLeftHomAddEquiv (c : SingleObj Bᵐᵒᵖ) (X : ModuleCat.{v} A) :
    ((singleObjOf A B M).sliceLeft c ⟶ (moduleCatEquivModCat A).functor.obj X) ≃+
      (M →ₗ[A] X) where
  toFun φ :=
    { toFun m := φ.hom.app (op (SingleObj.star _)) m
      map_add' := map_add _
      map_smul' a m := by
        let f : op (SingleObj.star Aᵐᵒᵖ) ⟶ op (SingleObj.star Aᵐᵒᵖ) :=
          Quiver.Hom.op (MulOpposite.op a)
        -- `a` acts on both sides through the morphism `f`, and `φ` is natural in `f`.
        exact (congrArg (φ.hom.app _) (singleObjOf_sliceLeft_obj_map_apply A B M c f m).symm).trans
          ((ConcreteCategory.congr_hom (φ.hom.naturality f) m).trans
            (ConcreteCategory.congr_hom (moduleCatEquivModCat_functor_obj_obj_map A X f) _)) }
  invFun f := (singleObjOfSliceLeftIso A B M c).hom ≫
    (moduleCatEquivModCat A).functor.map (ModuleCat.ofHom f)
  left_inv φ := by
    ext d m
    -- The unique object `d` is `op (SingleObj.star _)` by definition.
    exact congrArg (φ.hom.app d) (singleObjOfSliceLeftIso_hom_hom_app_apply A B M c d m)
  right_inv f := LinearMap.ext fun m ↦
    congrArg f (singleObjOfSliceLeftIso_hom_hom_app_apply A B M c _ m)
  map_add' _ _ := rfl

private theorem sliceLeftHomAddEquiv_symm_apply_hom_app_apply (c : SingleObj Bᵐᵒᵖ)
    (X : ModuleCat.{v} A)
    (f : M →ₗ[A] X) (d : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (m : ((singleObjOf A B M).sliceLeft c).obj.obj d) :
    ((sliceLeftHomAddEquiv A B M c X).symm f).hom.app d m = f m :=
  congrArg f (singleObjOfSliceLeftIso_hom_hom_app_apply A B M c d m)

variable [Small.{v} A]

/-- The values of `Hom(singleObjOf A B M, -)` at the left module given by `X` are `Hom_A(M, X)`. -/
private def homValueAddEquiv (c : (SingleObj Bᵐᵒᵖ)ᵒᵖ) (X : ModuleCat.{v} A) :
    ((homCovLeft (singleObjOf A B M)).obj ((moduleCatEquivModCat A).functor.obj X)).obj.obj c ≃+
      (M →ₗ[A] X) :=
  (homCovLeftObjObjEquiv _ _ c).trans (sliceLeftHomAddEquiv A B M c.unop X)

/-- `Hom(singleObjOf A B M, -)` sends the left module given by `X` to the left module given by
`Hom_A(M, X)`. -/
private def homCovLeftObjIso (X : ModuleCat.{v} A) :
    (moduleCatEquivModCat B).functor.obj ((bimodHomRight A B M).obj X) ≅
      (homCovLeft (singleObjOf A B M)).obj ((moduleCatEquivModCat A).functor.obj X) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun c ↦ (homValueAddEquiv A B M c X).symm.toAddCommGrpIso) fun {c c'} g ↦ by
      -- Both sides send `f` to `f` precomposed with the action of the element of `B` given by `g`.
      refine AddCommGrpCat.ext fun (f : M →ₗ[A] X) ↦
        (homValueAddEquiv A B M c' X).injective (LinearMap.ext fun m ↦ ?_)
      refine (congrArg (fun φ : M →ₗ[A] X ↦ φ m)
        ((homValueAddEquiv A B M c' X).apply_symm_apply _)).trans ?_
      refine (congrArg (fun h ↦ (h.hom f : M →ₗ[A] X) m)
        (moduleCatEquivModCat_functor_obj_obj_map B ((bimodHomRight A B M).obj X) g)).trans ?_
      refine (bimodHomModule_smul_apply A B M X _ f m).trans ?_
      refine Eq.symm ((congrArg (fun φ ↦ (sliceLeftHomAddEquiv A B M c'.unop X φ) m)
        (homCovLeftObjObjEquiv_obj_map _ _ g _)).trans ?_)
      refine (congrArg (fun φ ↦ (sliceLeftHomAddEquiv A B M c'.unop X
        ((leftSlices (singleObjOf A B M)).map g.op ≫ φ)) m)
        ((homCovLeftObjObjEquiv _ _ c).apply_symm_apply
          ((sliceLeftHomAddEquiv A B M c.unop X).symm f))).trans ?_
      exact (sliceLeftHomAddEquiv_symm_apply_hom_app_apply A B M c.unop X f _ _).trans
        (congrArg f (singleObjOf_sliceRight_obj_map_apply A B M _ g.op m)))

/-- `Hom(singleObjOf A B M, -)` corresponds to `Hom_A(M, -)` under the equivalences between
modules over a ring and modules over the corresponding one-object category. -/
def homCovLeftIso : bimodHomRight A B M ⋙ (moduleCatEquivModCat B).functor ≅
    (moduleCatEquivModCat A).functor ⋙ homCovLeft (singleObjOf A B M) :=
  NatIso.ofComponents (homCovLeftObjIso A B M) fun {X Y} h ↦ by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext c
    -- Both sides send `f` to `h ∘ f`.
    refine AddCommGrpCat.ext fun (f : M →ₗ[A] X) ↦
      (homValueAddEquiv A B M c Y).injective (LinearMap.ext fun m ↦ ?_)
    refine (congrArg (fun φ : M →ₗ[A] Y ↦ φ m)
      ((homValueAddEquiv A B M c Y).apply_symm_apply _)).trans ?_
    refine Eq.symm ((congrArg (fun φ ↦ (sliceLeftHomAddEquiv A B M c.unop Y φ) m)
      (homCovLeftObjObjEquiv_map_app _ _ c _)).trans ?_)
    refine (congrArg (fun φ ↦ (sliceLeftHomAddEquiv A B M c.unop Y
      (φ ≫ (moduleCatEquivModCat A).functor.map h)) m)
      ((homCovLeftObjObjEquiv _ _ c).apply_symm_apply
        ((sliceLeftHomAddEquiv A B M c.unop X).symm f))).trans ?_
    exact congrArg h.hom (sliceLeftHomAddEquiv_symm_apply_hom_app_apply A B M c.unop X f _ m)

/-- `homCovLeftIso` sends `f ∈ Hom_A(M, X)` to the map of slices given by `f` at each object. -/
@[simp]
theorem homCovLeftIso_hom_app_hom_app_apply (X : ModuleCat.{v} A) (c : (SingleObj Bᵐᵒᵖ)ᵒᵖ)
    (f : (bimodHomRight A B M).obj X) (d : (SingleObj Aᵐᵒᵖ)ᵒᵖ)
    (m : ((singleObjOf A B M).sliceLeft c.unop).obj.obj d) :
    dsimp% only [Functor.comp_obj, moduleCatEquivModCat_functor_obj_obj_obj]
      ((homCovLeftObjObjEquiv _ _ c (((homCovLeftIso A B M).hom.app X).hom.app c f)).hom.app d m =
        f m) :=
  (congrArg (fun ψ ↦ ψ.hom.app d m) ((homCovLeftObjObjEquiv _ _ c).apply_symm_apply
    ((sliceLeftHomAddEquiv A B M c.unop X).symm f))).trans
    (sliceLeftHomAddEquiv_symm_apply_hom_app_apply A B M c.unop X f d m)

end HomComparison

section Adjunction

variable [Small.{v} A] [Small.{v} B]

/-- The tensor–Hom adjunction `M ⊗_B - ⊣ Hom_A(M, -)` for an `(A, B)`-bimodule `M`, transported
from `TauCeti.ModCat.Bimod.tensorLeftHomAdjunction` for the bimodule `singleObjOf A B M` over
one-object categories. -/
def bimodLeftHomAdjunction :
    bimodLeftFunctor A B M ⊣ bimodHomRight A B M :=
  (((moduleCatEquivModCat B).toAdjunction.comp
    (ModCat.Bimod.tensorLeftHomAdjunction (ModCat.Bimod.singleObjOf A B M))).comp
    (moduleCatEquivModCat A).symm.toAdjunction).ofNatIsoLeft
    (Iso.compInverseIso (tensorLeftIso A B M)) |>.ofNatIsoRight
    (Iso.compInverseIso (homCovLeftIso A B M).symm)

/-- The unit of `M ⊗_B - ⊣ Hom_A(M, -)` sends `n` to `m ↦ m ⊗ n`. -/
@[simp]
theorem bimodLeftHomAdjunction_unit_app_hom_apply_apply (N : ModuleCat.{v} B) (n : N) (m : M) :
    ModuleCat.Hom.hom (A := N) (B := (bimodHomRight A B M).obj ((bimodLeftFunctor A B M).obj N))
      ((bimodLeftHomAdjunction A B M).unit.app N) n m = tmul ℤ B (M := M) (N := N) m n := by
  -- Reduce to the unit of `tensorLeftHomAdjunction`, followed by the two comparison isomorphisms.
  simp only [Functor.id_obj, Functor.comp_obj, bimodLeftHomAdjunction, Adjunction.ofNatIsoRight,
    Equivalence.symm_inverse, Adjunction.ofNatIsoLeft, Equivalence.symm_functor, Category.assoc,
    NatTrans.comp_app, Adjunction.comp_unit_app, Equivalence.toAdjunction_unit,
    Equivalence.symm_unit, Functor.comp_map, Functor.whiskerRight_app, Iso.compInverseIso_hom_app,
    Functor.map_comp, Equivalence.fun_inv_map, Equivalence.counitInv_functor_comp,
    Category.comp_id, Functor.whiskerLeft_app, Iso.symm_hom, cancelIso, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, moduleCatEquivModCat_inverse_map_hom_apply,
    moduleCatEquivModCat_functor_obj_obj_obj]
  let star : (SingleObj Bᵐᵒᵖ)ᵒᵖ := op (SingleObj.star _)
  let P := ModCat.Bimod.singleObjOf A B M
  let τ := (tensorLeftIso A B M).hom.app N
  let η := (ModCat.Bimod.tensorLeftHomAdjunction P).unit.app
    ((moduleCatEquivModCat B).functor.obj N)
  change homValueAddEquiv A B M star ((bimodLeftFunctor A B M).obj N)
    (((ModCat.Bimod.homCovLeft P).map τ).hom.app star (η.hom.app star n)) m = _
  refine (congrArg (fun ψ ↦ sliceLeftHomAddEquiv A B M star.unop _ ψ m)
    (ModCat.Bimod.homCovLeftObjObjEquiv_map_app P τ star _)).trans ?_
  refine (congrArg (tensorValueIso A B M (SingleObj.star _) N).hom
    (ModCat.Bimod.tensorLeftHomAdjunction_unit_app_apply _ star n
      (op (SingleObj.star _)) m)).trans ?_
  exact tensorValueIso_hom_tmul A B M _ N _ m n

/-- Under `M ⊗_B - ⊣ Hom_A(M, -)`, a map `φ : M ⊗_B N ⟶ X` corresponds to the map sending `n` to
`m ↦ φ (m ⊗ n)`. -/
@[simp]
theorem bimodLeftHomAdjunction_homEquiv_apply_hom_apply_apply {N : ModuleCat.{v} B}
    {X : ModuleCat.{v} A} (φ : (bimodLeftFunctor A B M).obj N ⟶ X) (n : N) (m : M) :
    ((bimodLeftHomAdjunction A B M).homEquiv N X φ).hom n m =
      φ.hom (tmul ℤ B (M := M) (N := N) m n) := by
  rw [Adjunction.homEquiv_unit]
  exact congrArg φ.hom (bimodLeftHomAdjunction_unit_app_hom_apply_apply A B M N n m)

/-- `M ⊗_B -` is left adjoint to `Hom_A(M, -)`. -/
theorem nonempty_bimodLeftHomAdjunction :
    Nonempty (bimodLeftFunctor A B M ⊣ bimodHomRight A B M) :=
  ⟨bimodLeftHomAdjunction A B M⟩

end Adjunction

end TauCeti.BalancedTensorProduct
