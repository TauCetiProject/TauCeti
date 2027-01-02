/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Hom
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.SingleObj.Tensor
public import TauCeti.LinearAlgebra.Dual.Opposite.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit

/-!
# The tensor–Hom adjunction for bimodules over rings

For rings `A` and `B` and an `(A, B)`-bimodule `M` (a left `A`-module with a commuting right
`B`-action, written as a left `Bᵐᵒᵖ`-action), this file defines

* `TauCeti.BalancedTensorProduct.bimodLeftFunctor A B M : ModuleCat B ⥤ ModuleCat A`, the functor
  `M ⊗_B -`, with the left `A`-action of `TauCeti.BalancedTensorProduct.leftModule`;
* `TauCeti.BalancedTensorProduct.bimodLeftFunctorMap`, the natural transformation
  `M ⊗_B - ⟶ M' ⊗_B -` of a map of bimodules, which is functorial and additive in the map;
* `TauCeti.BalancedTensorProduct.bimodLeftFunctorSelfIso`, the isomorphism `B ⊗_B - ≅ 𝟭`;
* `TauCeti.BalancedTensorProduct.bimodHomRight A B M : ModuleCat A ⥤ ModuleCat B`, the functor
  `Hom_A(M, -)`, where `b` acts by `(b • f)(m) = f(m b)` (`TauCeti.OppositeDual.homModule`);
* `TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction`, the adjunction
  `bimodLeftFunctor A B M ⊣ bimodHomRight A B M`.

The adjunction is not proved directly. The bimodule `M` gives a bimodule
`TauCeti.ModCat.Bimod.singleObjOf A B M` between the one-object categories `SingleObj Aᵐᵒᵖ` and
`SingleObj Bᵐᵒᵖ`. Under the equivalences `TauCeti.moduleCatEquivModCat` between modules over a
ring and modules over its one-object category, `M ⊗_B -` corresponds to tensoring with this
bimodule (`TauCeti.BalancedTensorProduct.tensorLeftIsoBimodLeftFunctor`) and `Hom_A(M, -)`
corresponds to `TauCeti.ModCat.Bimod.homCovLeft`
(`TauCeti.BalancedTensorProduct.bimodHomRightIsoHomCovLeft`). The adjunction is transported from
the tensor–Hom adjunction `TauCeti.ModCat.Bimod.tensorLeftHomAdjunction` for
modules over preadditive categories. That adjunction needs `A` and `B` to be small relative to the
module universe, so it is first applied to `ULift M` in the universe `max v u t`, and the
adjunction for `M` itself is restricted from it along the fully faithful universe lifts
`ModuleCat.uliftFunctor`, which commute with both functors (for `M ⊗_B -`, by
`TauCeti.BalancedTensorProduct.ulift`). Under the adjunction, a map `φ : M ⊗_B N ⟶ X` corresponds
to `n ↦ (m ↦ φ (m ⊗ n))` (`bimodLeftHomAdjunction_homEquiv_apply_hom_apply_apply`), and a map
`ψ : N ⟶ Hom_A(M, X)` to `m ⊗ n ↦ ψ n m`
(`bimodLeftHomAdjunction_homEquiv_symm_apply_hom_tmul`). These are the formulas of the
module-level bijection `TauCeti.BalancedTensorProduct.uncurryEquiv`.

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

universe u t v w

namespace TauCeti.BalancedTensorProduct

variable (A : Type u) [Ring A] (B : Type t) [Ring B] (M : Type v) [AddCommGroup M] [Module A M]
  [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

attribute [local instance 100] leftModule

/-- The functor `M ⊗_B - : ModuleCat B ⥤ ModuleCat A` for an `(A, B)`-bimodule `M`. It sends `N`
to the balanced tensor product `M ⊗_B N`, on which `A` acts through `M`, and a map `g` to
`m ⊗ n ↦ m ⊗ g n`. It is left adjoint to `Hom_A(M, -)`
(`TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction`). -/
-- Exposed so that its values are balanced tensor products, whose elements are sums of pure tensors.
@[expose]
def bimodLeftFunctor : ModuleCat.{v} B ⥤ ModuleCat.{v} A where
  obj N := ModuleCat.of A (BalancedTensorProduct ℤ B M N)
  map g := ModuleCat.ofHom (lTensorLeft ℤ M A g.hom)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun z ↦
    (lTensorLeft_apply ℤ M A _ z).trans (LinearMap.congr_fun lTensor_id z)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    simp [lTensor_comp]

/-- `A` acts on `M ⊗_B N` through `M`. -/
theorem bimodLeftFunctor_obj_smul_tmul (N : ModuleCat.{v} B) (a : A) (m : M) (n : N) :
    a • (tmul ℤ B m n : (bimodLeftFunctor A B M).obj N) = tmul ℤ B (a • m) n :=
  smul_tmul_left A a m n

/-- `M ⊗_B -` applies a map to the second factor. -/
@[simp]
theorem bimodLeftFunctor_map_hom_tmul {N N' : ModuleCat.{v} B} (g : N ⟶ N') (m : M) (n : N) :
    ((bimodLeftFunctor A B M).map g).hom (tmul ℤ B m n) = tmul ℤ B m (g.hom n) :=
  (lTensorLeft_apply ℤ M A g.hom _).trans (lTensor_tmul g.hom m n)

/-- Two maps out of `M ⊗_B N` are equal if they agree on pure tensors. -/
theorem bimodLeftFunctor_hom_ext {N : ModuleCat.{v} B} {X : ModuleCat.{v} A}
    {f g : (bimodLeftFunctor A B M).obj N ⟶ X}
    (h : ∀ (m : M) (n : N), f.hom (tmul ℤ B m n) = g.hom (tmul ℤ B m n)) : f = g :=
  ModuleCat.hom_ext <| LinearMap.toAddMonoidHom_injective <| addHom_ext (k := ℤ) h

instance : (bimodLeftFunctor A B M).Additive where
  map_add {_ _ f g} := bimodLeftFunctor_hom_ext A B M fun m n ↦
    (bimodLeftFunctor_map_hom_tmul A B M (f + g) m n).trans <| (tmul_add ℤ B m _ _).trans
      (congrArg₂ (· + ·) (bimodLeftFunctor_map_hom_tmul A B M f m n)
        (bimodLeftFunctor_map_hom_tmul A B M g m n)).symm

section Map

variable {A B M} {M' M'' : Type v} [AddCommGroup M'] [Module A M'] [Module Bᵐᵒᵖ M']
  [SMulCommClass A Bᵐᵒᵖ M'] [AddCommGroup M''] [Module A M''] [Module Bᵐᵒᵖ M'']
  [SMulCommClass A Bᵐᵒᵖ M'']

/-- The natural transformation `M ⊗_B - ⟶ M' ⊗_B -`, `m ⊗ n ↦ f m ⊗ n`, induced by a map of
bimodules `f : M → M'`, that is, an `A`-linear map commuting with the right action of `B`. -/
def bimodLeftFunctorMap (f : M →ₗ[A] M')
    (hf : ∀ (b : B) m, f (MulOpposite.op b • m) = MulOpposite.op b • f m) :
    bimodLeftFunctor A B M ⟶ bimodLeftFunctor A B M' where
  app N := ModuleCat.ofHom
    { __ := map (f.restrictScalars ℤ) (LinearMap.id : N →ₗ[ℤ] N) hf fun _ _ ↦ rfl
      map_smul' := map_smul_left A _ _ hf (fun _ _ ↦ rfl) f.map_smul }
  naturality _ _ g := bimodLeftFunctor_hom_ext A B M fun m n ↦
    ((congrArg (map (f.restrictScalars ℤ) LinearMap.id hf fun _ _ ↦ rfl)
      (bimodLeftFunctor_map_hom_tmul A B M g m n)).trans (map_tmul _ _ hf _ m _)).trans <|
    ((congrArg ((bimodLeftFunctor A B M').map g).hom (map_tmul _ _ hf _ m n)).trans
      (bimodLeftFunctor_map_hom_tmul A B M' g (f m) n)).symm

/-- The transformation of `f` sends `m ⊗ n` to `f m ⊗ n`. -/
@[simp]
theorem bimodLeftFunctorMap_app_hom_tmul (f : M →ₗ[A] M')
    (hf : ∀ (b : B) m, f (MulOpposite.op b • m) = MulOpposite.op b • f m) (N : ModuleCat.{v} B)
    (m : M) (n : N) :
    ((bimodLeftFunctorMap f hf).app N).hom (tmul ℤ B m n) = tmul ℤ B (f m) n :=
  map_tmul _ _ hf _ m n

variable (A B M) in
/-- The identity of a bimodule induces the identity transformation. -/
@[simp]
theorem bimodLeftFunctorMap_id :
    bimodLeftFunctorMap (B := B) (LinearMap.id : M →ₗ[A] M) (fun _ _ ↦ rfl) = 𝟙 _ :=
  NatTrans.ext <| funext fun N ↦ bimodLeftFunctor_hom_ext A B M fun m n ↦
    bimodLeftFunctorMap_app_hom_tmul _ _ N m n

/-- A composite of maps of bimodules induces the composite transformation. -/
theorem bimodLeftFunctorMap_comp (g : M' →ₗ[A] M'')
    (hg : ∀ (b : B) m, g (MulOpposite.op b • m) = MulOpposite.op b • g m)
    (f : M →ₗ[A] M') (hf : ∀ (b : B) m, f (MulOpposite.op b • m) = MulOpposite.op b • f m) :
    bimodLeftFunctorMap (B := B) (g ∘ₗ f)
        (fun b m ↦ by rw [LinearMap.comp_apply, hf, hg, LinearMap.comp_apply]) =
      bimodLeftFunctorMap f hf ≫ bimodLeftFunctorMap g hg :=
  NatTrans.ext <| funext fun N ↦ bimodLeftFunctor_hom_ext A B M fun m n ↦
    (bimodLeftFunctorMap_app_hom_tmul _ _ N m n).trans
      ((congrArg ((bimodLeftFunctorMap g hg).app N).hom
        (bimodLeftFunctorMap_app_hom_tmul f hf N m n)).trans
          (bimodLeftFunctorMap_app_hom_tmul g hg N (f m) n)).symm

variable (A B M M') in
/-- The zero map of bimodules induces the zero transformation. -/
@[simp]
theorem bimodLeftFunctorMap_zero :
    bimodLeftFunctorMap (B := B) (0 : M →ₗ[A] M') (fun _ _ ↦ (smul_zero _).symm) = 0 :=
  NatTrans.ext <| funext fun N ↦ bimodLeftFunctor_hom_ext A B M fun m n ↦
    (bimodLeftFunctorMap_app_hom_tmul _ _ N m n).trans (zero_tmul ℤ B n)

/-- A sum of maps of bimodules induces the sum of the transformations. -/
theorem bimodLeftFunctorMap_add (f g : M →ₗ[A] M')
    (hf : ∀ (b : B) m, f (MulOpposite.op b • m) = MulOpposite.op b • f m)
    (hg : ∀ (b : B) m, g (MulOpposite.op b • m) = MulOpposite.op b • g m) :
    bimodLeftFunctorMap (B := B) (f + g)
        (fun b m ↦ by rw [LinearMap.add_apply, hf, hg, LinearMap.add_apply, smul_add]) =
      bimodLeftFunctorMap f hf + bimodLeftFunctorMap g hg :=
  NatTrans.ext <| funext fun N ↦ bimodLeftFunctor_hom_ext A B M fun m n ↦
    (bimodLeftFunctorMap_app_hom_tmul _ _ N m n).trans <| (add_tmul ℤ B _ _ n).trans
      (congrArg₂ (· + ·) (bimodLeftFunctorMap_app_hom_tmul f hf N m n)
        (bimodLeftFunctorMap_app_hom_tmul g hg N m n)).symm

end Map

/-- Tensoring with the regular bimodule is isomorphic to the identity functor, through
`B ⊗_B N ≃ N`, `b ⊗ n ↦ b • n`. -/
def bimodLeftFunctorSelfIso (B : Type v) [Ring B] :
    bimodLeftFunctor B B B ≅ 𝟭 (ModuleCat.{v} B) :=
  NatIso.ofComponents
    (fun N ↦ LinearEquiv.toModuleIso
      { __ := lid ℤ B N
        map_smul' := lid_smul_left ℤ B N })
    fun {N N'} g ↦ bimodLeftFunctor_hom_ext B B B fun b n ↦
      ((congrArg (lid ℤ B N') (bimodLeftFunctor_map_hom_tmul B B B g b n)).trans
        (lid_tmul ℤ B N' b _)).trans <|
      ((congrArg g.hom (lid_tmul ℤ B N b n)).trans (map_smul g.hom b n)).symm

/-- The isomorphism `B ⊗_B N ≅ N` sends `b ⊗ n` to `b • n`. -/
theorem bimodLeftFunctorSelfIso_hom_app_hom_tmul (B : Type v) [Ring B] (N : ModuleCat.{v} B) (b : B)
    (n : N) : ((bimodLeftFunctorSelfIso B).hom.app N).hom (tmul ℤ B b n) = b • n :=
  lid_tmul ℤ B N b n

/-- The inverse of the isomorphism `B ⊗_B N ≅ N` sends `n` to `1 ⊗ n`. -/
theorem bimodLeftFunctorSelfIso_inv_app_hom_apply (B : Type v) [Ring B] (N : ModuleCat.{v} B)
    (n : N) : ((bimodLeftFunctorSelfIso B).inv.app N).hom n = tmul ℤ B (1 : B) n :=
  lid_symm_apply ℤ B N n

/-- The functor `Hom_A(M, -) : ModuleCat A ⥤ ModuleCat B` for an `(A, B)`-bimodule `M`, with the
left `B`-action `TauCeti.OppositeDual.homModule` by precomposition. It is right adjoint to `M ⊗_B -`
(`TauCeti.BalancedTensorProduct.bimodLeftHomAdjunction`). -/
-- Exposed so that its values are modules of linear maps, whose elements apply to `M`.
@[expose]
def bimodHomRight : ModuleCat.{v} A ⥤ ModuleCat.{v} B where
  obj X :=
    letI := OppositeDual.homModule B A M X
    ModuleCat.of B (M →ₗ[A] X)
  map {X Y} g :=
    letI := OppositeDual.homModule B A M X
    letI := OppositeDual.homModule B A M Y
    ModuleCat.ofHom
      { toFun f := g.hom ∘ₗ f
        map_add' f f' := LinearMap.comp_add f f' g.hom
        map_smul' b f := LinearMap.ext fun m ↦ by
          simp only [RingHom.id_apply, LinearMap.comp_apply, OppositeDual.homModule_smul_apply] }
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

/-- Tensoring with `singleObjOf A B M` sends the left module given by `N` to the left module
given by `M ⊗_B N`. -/
private def tensorLeftObjIso (N : ModuleCat.{v} B) :
    (tensorLeft (singleObjOf A B M)).obj ((moduleCatEquivModCat B).functor.obj N) ≅
      (moduleCatEquivModCat A).functor.obj ((bimodLeftFunctor A B M).obj N) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun d ↦ tensorObjSliceRightSingleObjOfIso A B M d.unop N)
    fun {d d'} f ↦ by
      apply ModCat.tensorObj_hom_ext
      intro c m n
      -- Both sides send `m ⊗ n` to `a • (m ⊗ n) = (a • m) ⊗ n`, where `a` is the element of `A`
      -- underlying `f`.
      have h₁ : (((tensorLeft (singleObjOf A B M)).obj
            ((moduleCatEquivModCat B).functor.obj N)).obj.map f ≫
              (tensorObjSliceRightSingleObjOfIso A B M d'.unop N).hom) (ModCat.tmul c m n) =
          (MulOpposite.unop f.unop : A) • tmul ℤ B (M := M) (N := N) m n :=
        (congrArg (tensorObjSliceRightSingleObjOfIso A B M d'.unop N).hom
          (tensorLeft_obj_obj_map_tmul _ _ f c m n)).trans
          ((tensorObjSliceRightSingleObjOfIso_hom_tmul A B M d'.unop N c _ n).trans
            ((congrArg (fun x : M ↦ tmul ℤ B (N := N) x n)
              (singleObjOf_sliceLeft_obj_map_apply A B M c f m)).trans
              (bimodLeftFunctor_obj_smul_tmul A B M N _ m n).symm))
      have h₂ : ((tensorObjSliceRightSingleObjOfIso A B M d.unop N).hom ≫
            ((moduleCatEquivModCat A).functor.obj ((bimodLeftFunctor A B M).obj N)).obj.map f)
              (ModCat.tmul c m n) =
          (MulOpposite.unop f.unop : A) • tmul ℤ B (M := M) (N := N) m n :=
        (congrArg
          (((moduleCatEquivModCat A).functor.obj ((bimodLeftFunctor A B M).obj N)).obj.map f)
          (tensorObjSliceRightSingleObjOfIso_hom_tmul A B M d.unop N c m n)).trans
          (ConcreteCategory.congr_hom (moduleCatEquivModCat_functor_obj_obj_map A _ f) _)
      exact h₁.trans h₂.symm)

/-- Tensoring with `singleObjOf A B M` over `SingleObj Bᵐᵒᵖ` is `M ⊗_B -`. -/
def tensorLeftIsoBimodLeftFunctor :
    (moduleCatEquivModCat B).functor ⋙ tensorLeft (singleObjOf A B M) ≅
      bimodLeftFunctor A B M ⋙ (moduleCatEquivModCat A).functor :=
  NatIso.ofComponents (tensorLeftObjIso A B M) fun {N N'} g ↦ by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    apply ModCat.tensorObj_hom_ext
    intro c m n
    -- Both sides send `m ⊗ n` to `m ⊗ g n`.
    have h₁ : (tensorObjSliceRightSingleObjOfIso A B M d.unop N').hom
          (((tensorLeft (singleObjOf A B M)).map ((moduleCatEquivModCat B).functor.map g)).hom.app d
            (ModCat.tmul c m n)) = tmul ℤ B (M := M) m (g.hom n) :=
      (congrArg (tensorObjSliceRightSingleObjOfIso A B M d.unop N').hom
        (tensorLeft_map_hom_app_tmul _ _ d c m n)).trans
        (tensorObjSliceRightSingleObjOfIso_hom_tmul A B M d.unop N' c m _)
    have h₂ : ((moduleCatEquivModCat A).functor.map ((bimodLeftFunctor A B M).map g)).hom.app d
          ((tensorObjSliceRightSingleObjOfIso A B M d.unop N).hom (ModCat.tmul c m n)) =
        tmul ℤ B (M := M) m (g.hom n) :=
      (congrArg ((bimodLeftFunctor A B M).map g).hom
        (tensorObjSliceRightSingleObjOfIso_hom_tmul A B M d.unop N c m n)).trans
        (bimodLeftFunctor_map_hom_tmul A B M g m n)
    exact h₁.trans h₂.symm

/-- `tensorLeftIsoBimodLeftFunctor` sends `m ⊗ n` in the coend to `m ⊗ n` in the balanced tensor
product. -/
@[simp]
theorem tensorLeftIsoBimodLeftFunctor_hom_app_hom_app_tmul (N : ModuleCat.{v} B)
    (d : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (c : SingleObj Bᵐᵒᵖ)
    (m : ((singleObjOf A B M).sliceRight d.unop).obj.obj (op (op c)))
    (n : ((moduleCatEquivModCat B).functor.obj N).obj.obj (op c)) :
    dsimp% only [Functor.comp_obj, moduleCatEquivModCat_functor_obj_obj_obj]
      (((tensorLeftIsoBimodLeftFunctor A B M).hom.app N).hom.app d (ModCat.tmul c m n) =
        tmul ℤ B (M := M) (N := N) m n) :=
  tensorObjSliceRightSingleObjOfIso_hom_tmul A B M d.unop N c m n

end Comparison

section HomComparison

open ModCat ModCat.Bimod

/-- Maps from a left slice of `singleObjOf A B M` to the left module given by `X` are the
`A`-linear maps `M → X`, by evaluation at the unique object. -/
private def sliceLeftHomAddEquiv (c : SingleObj Bᵐᵒᵖ) (X : ModuleCat.{v} A) :
    ((singleObjOf A B M).sliceLeft c ⟶ (moduleCatEquivModCat A).functor.obj X) ≃+
      (M →ₗ[A] X) :=
  AddEquiv.mk' (((singleObjOfSliceLeftIso A B M c).homCongr (Iso.refl _)).trans
    ((moduleCatEquivModCat A).fullyFaithfulFunctor.homEquiv.symm.trans ModuleCat.homEquiv))
    -- Morphisms are added pointwise on both sides, and the bijection evaluates at an object.
    fun _ _ ↦ rfl

private theorem sliceLeftHomAddEquiv_symm_apply_hom_app_apply (c : SingleObj Bᵐᵒᵖ)
    (X : ModuleCat.{v} A)
    (f : M →ₗ[A] X) (d : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (m : ((singleObjOf A B M).sliceLeft c).obj.obj d) :
    ((sliceLeftHomAddEquiv A B M c X).symm f).hom.app d m = f m :=
  congrArg f (singleObjOfSliceLeftIso_hom_hom_app_apply A B M c d m)

/-- `sliceLeftHomAddEquiv` evaluates a map of modules at any object, as there is only one. -/
private theorem sliceLeftHomAddEquiv_apply_apply (c : SingleObj Bᵐᵒᵖ) (X : ModuleCat.{v} A)
    (φ : (singleObjOf A B M).sliceLeft c ⟶ (moduleCatEquivModCat A).functor.obj X)
    (d : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (m : M) :
    sliceLeftHomAddEquiv A B M c X φ m = φ.hom.app d m :=
  (sliceLeftHomAddEquiv_symm_apply_hom_app_apply A B M c X _ d m).symm.trans
    (congrArg (fun ψ ↦ ψ.hom.app d m) ((sliceLeftHomAddEquiv A B M c X).symm_apply_apply φ))

variable [Small.{v} A]

/-- The values of `Hom(singleObjOf A B M, -)` at the left module given by `X` are `Hom_A(M, X)`. -/
private def homValueAddEquiv (c : (SingleObj Bᵐᵒᵖ)ᵒᵖ) (X : ModuleCat.{v} A) :
    ((homCovLeft (singleObjOf A B M)).obj ((moduleCatEquivModCat A).functor.obj X)).obj.obj c ≃+
      (M →ₗ[A] X) :=
  (homCovLeftObjObjEquiv _ _ c).trans (sliceLeftHomAddEquiv A B M c.unop X)

/-- Read back through `homCovLeftObjObjEquiv`, the inverse of `homValueAddEquiv` sends `f` to the
map of slices given by `f` at each object. -/
private theorem homCovLeftObjObjEquiv_homValueAddEquiv_symm_hom_app_apply
    (c : (SingleObj Bᵐᵒᵖ)ᵒᵖ) (X : ModuleCat.{v} A) (f : M →ₗ[A] X) (d : (SingleObj Aᵐᵒᵖ)ᵒᵖ)
    (m : ((singleObjOf A B M).sliceLeft c.unop).obj.obj d) :
    (homCovLeftObjObjEquiv _ _ c ((homValueAddEquiv A B M c X).symm f)).hom.app d m = f m :=
  (congrArg (fun ψ ↦ ψ.hom.app d m) ((homCovLeftObjObjEquiv _ _ c).apply_symm_apply
    ((sliceLeftHomAddEquiv A B M c.unop X).symm f))).trans
    (sliceLeftHomAddEquiv_symm_apply_hom_app_apply A B M c.unop X f d m)

-- The naturality proofs below are chains of explicit equalities: `simp` and `rw` do not rewrite
-- inside these goals, whose terms are applied through the `ConcreteCategory` coercions of
-- `AddCommGrpCat` at values of `homCovLeft` and of `moduleCatEquivModCat`.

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
      refine (OppositeDual.homModule_smul_apply B A M X _ f m).trans ?_
      refine Eq.symm ((congrArg (fun φ ↦ (sliceLeftHomAddEquiv A B M c'.unop X φ) m)
        (homCovLeftObjObjEquiv_obj_map _ _ g _)).trans ?_)
      refine (sliceLeftHomAddEquiv_apply_apply A B M _ X _ (op (SingleObj.star _)) m).trans ?_
      exact (homCovLeftObjObjEquiv_homValueAddEquiv_symm_hom_app_apply A B M c X f _ _).trans
        (congrArg f (singleObjOf_sliceRight_obj_map_apply A B M _ g.op m)))

/-- `Hom(singleObjOf A B M, -)` corresponds to `Hom_A(M, -)` under the equivalences between
modules over a ring and modules over the corresponding one-object category. -/
def bimodHomRightIsoHomCovLeft : bimodHomRight A B M ⋙ (moduleCatEquivModCat B).functor ≅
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
    refine (sliceLeftHomAddEquiv_apply_apply A B M _ Y _ (op (SingleObj.star _)) m).trans ?_
    exact congrArg h.hom (homCovLeftObjObjEquiv_homValueAddEquiv_symm_hom_app_apply A B M c X f _ m)

/-- `bimodHomRightIsoHomCovLeft` sends `f ∈ Hom_A(M, X)` to the map of slices given by `f` at each
object. -/
@[simp]
theorem bimodHomRightIsoHomCovLeft_hom_app_hom_app_apply (X : ModuleCat.{v} A)
    (c : (SingleObj Bᵐᵒᵖ)ᵒᵖ) (f : (bimodHomRight A B M).obj X) (d : (SingleObj Aᵐᵒᵖ)ᵒᵖ)
    (m : ((singleObjOf A B M).sliceLeft c.unop).obj.obj d) :
    dsimp% only [Functor.comp_obj, moduleCatEquivModCat_functor_obj_obj_obj]
      ((homCovLeftObjObjEquiv _ _ c
        (((bimodHomRightIsoHomCovLeft A B M).hom.app X).hom.app c f)).hom.app d m = f m) :=
  homCovLeftObjObjEquiv_homValueAddEquiv_symm_hom_app_apply A B M c X f d m

end HomComparison

section SmallAdjunction

variable [Small.{v} A] [Small.{v} B]

/-- The tensor–Hom adjunction `M ⊗_B - ⊣ Hom_A(M, -)` when `A` and `B` are `v`-small, transported
from `TauCeti.ModCat.Bimod.tensorLeftHomAdjunction` for the bimodule `singleObjOf A B M` over
one-object categories. -/
private def smallAdjunction :
    bimodLeftFunctor A B M ⊣ bimodHomRight A B M :=
  (ModCat.Bimod.tensorLeftHomAdjunction (ModCat.Bimod.singleObjOf A B M)).restrictFullyFaithful
    (moduleCatEquivModCat B).fullyFaithfulFunctor (moduleCatEquivModCat A).fullyFaithfulFunctor
    (tensorLeftIsoBimodLeftFunctor A B M) (bimodHomRightIsoHomCovLeft A B M).symm

/-- The unit of `smallAdjunction` sends `n` to `m ↦ m ⊗ n`. -/
private theorem smallAdjunction_unit_app_hom_apply_apply (N : ModuleCat.{v} B) (n : N) (m : M) :
    ModuleCat.Hom.hom (A := N) (B := (bimodHomRight A B M).obj ((bimodLeftFunctor A B M).obj N))
      ((smallAdjunction A B M).unit.app N) n m = tmul ℤ B (M := M) (N := N) m n := by
  let star : (SingleObj Bᵐᵒᵖ)ᵒᵖ := op (SingleObj.star _)
  let P := ModCat.Bimod.singleObjOf A B M
  let τ := (tensorLeftIsoBimodLeftFunctor A B M).hom.app N
  -- At the unique object, the image of the unit under `moduleCatEquivModCat B` is the preadditive
  -- unit, followed by `(homCovLeft P).map τ` and by the comparison of `Hom(P, -)` with
  -- `Hom_A(M, -)`, which is `homValueAddEquiv` by definition.
  have h := Adjunction.map_restrictFullyFaithful_unit_app (ModCat.Bimod.tensorLeftHomAdjunction P)
    (moduleCatEquivModCat B).fullyFaithfulFunctor (moduleCatEquivModCat A).fullyFaithfulFunctor
    (tensorLeftIsoBimodLeftFunctor A B M) (bimodHomRightIsoHomCovLeft A B M).symm N
  refine (congrArg (fun f ↦ (f.hom.app star n : M →ₗ[A] _) m) h).trans ?_
  refine (congrArg (fun ψ ↦ sliceLeftHomAddEquiv A B M star.unop _ ψ m)
    (ModCat.Bimod.homCovLeftObjObjEquiv_map_app P τ star _)).trans ?_
  refine (sliceLeftHomAddEquiv_apply_apply A B M _ _ _ (op (SingleObj.star _)) m).trans ?_
  refine (congrArg (ModCat.Bimod.tensorObjSliceRightSingleObjOfIso A B M (SingleObj.star _) N).hom
    (ModCat.Bimod.tensorLeftHomAdjunction_unit_app_apply _ star n
      (op (SingleObj.star _)) m)).trans ?_
  exact ModCat.Bimod.tensorObjSliceRightSingleObjOfIso_hom_tmul A B M _ N _ m n

end SmallAdjunction

section Adjunction

/-- Lifting universes commutes with `M ⊗_B -`: `ULift M ⊗_B ULift N ≅ ULift (M ⊗_B N)`. -/
private def uliftTensorIso :
    ModuleCat.uliftFunctor.{max u t} B ⋙ bimodLeftFunctor A B (ULift.{max u t} M) ≅
      bimodLeftFunctor A B M ⋙ ModuleCat.uliftFunctor.{max u t} A :=
  NatIso.ofComponents (fun N ↦ LinearEquiv.toModuleIso <| AddEquiv.toLinearEquiv
    (ulift (k := ℤ) (A := B) (M := M) (N := N)).toAddEquiv (ulift_smul_left A))
    fun {N N'} g ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
      induction z using induction_on with
      | ht m n =>
        -- `simp` and `rw` cannot evaluate the composites here, since the values of the
        -- composite functors carry the module structures of `ModuleCat.of` rather than those of
        -- `ULift` and of the balanced tensor product. By definition, the two composites are the
        -- following maps of underlying elements, which send `m ⊗ n` to `up (down m ⊗ g (down n))`.
        change ulift (((bimodLeftFunctor A B (ULift.{max u t} M)).map
          ((ModuleCat.uliftFunctor.{max u t} B).map g)).hom (tmul ℤ B m n)) =
            ULift.up (((bimodLeftFunctor A B M).map g).hom (ulift (tmul ℤ B m n)).down)
        refine (congrArg ulift
          (bimodLeftFunctor_map_hom_tmul A B (ULift.{max u t} M) _ m n)).trans ?_
        refine (ulift_tmul m _).trans ?_
        refine Eq.trans ?_ (congrArg (fun z ↦ ULift.up (((bimodLeftFunctor A B M).map g).hom
          (ULift.down z))) (ulift_tmul m n)).symm
        exact congrArg ULift.up (bimodLeftFunctor_map_hom_tmul A B M g m.down n.down).symm
      | ha x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
          (map_add _ x y).symm)

/-- Lifting universes commutes with `Hom_A(M, -)`: `Hom_A(ULift M, ULift X) ≅ ULift Hom_A(M, X)`,
by conjugating with `ULift.up`. -/
private def uliftHomIso :
    ModuleCat.uliftFunctor.{max u t} A ⋙ bimodHomRight A B (ULift.{max u t} M) ≅
      bimodHomRight A B M ⋙ ModuleCat.uliftFunctor.{max u t} B :=
  NatIso.ofComponents (fun X ↦
    letI := OppositeDual.homModule B A (ULift.{max u t} M)
      ((ModuleCat.uliftFunctor.{max u t} A).obj X)
    letI := OppositeDual.homModule B A M X
    LinearEquiv.toModuleIso <| AddEquiv.toLinearEquiv
    (((LinearEquiv.arrowCongrAddEquiv ULift.moduleEquiv ULift.moduleEquiv).trans
      AddEquiv.ulift.symm :
        ((ModuleCat.uliftFunctor.{max u t} A ⋙ bimodHomRight A B (ULift.{max u t} M)).obj X) ≃+
          ((bimodHomRight A B M ⋙ ModuleCat.uliftFunctor.{max u t} B).obj X)))
    -- On both sides `b` acts by precomposition with `m ↦ op b • m`, and `Bᵐᵒᵖ` acts on `ULift M`
    -- through `down`.
      fun b (f : ULift.{max u t} M →ₗ[A] (ModuleCat.uliftFunctor.{max u t} A).obj X) ↦
        ULift.ext <| LinearMap.ext fun m ↦
          (congrArg ULift.down
            (OppositeDual.homModule_smul_apply B A (ULift.{max u t} M) _ b f (ULift.up m))).trans
            (OppositeDual.homModule_smul_apply B A M X b
              (LinearEquiv.arrowCongrAddEquiv ULift.moduleEquiv ULift.moduleEquiv f) m).symm)
    -- Naturality holds by definition, as both functors act by postcomposition, which commutes
    -- with conjugation by `ULift.up`.
    fun _ ↦ rfl

/-- The tensor–Hom adjunction `M ⊗_B - ⊣ Hom_A(M, -)` for an `(A, B)`-bimodule `M`, over any rings
`A` and `B`. Its unit sends `n` to `m ↦ m ⊗ n`
(`bimodLeftHomAdjunction_unit_app_hom_apply_apply`), its counit sends `m ⊗ f` to `f m`
(`bimodLeftHomAdjunction_counit_app_hom_tmul`), and it identifies `φ : M ⊗_B N ⟶ X` with
`n ↦ (m ↦ φ (m ⊗ n))` (`bimodLeftHomAdjunction_homEquiv_apply_hom_apply_apply`). -/
def bimodLeftHomAdjunction : bimodLeftFunctor A B M ⊣ bimodHomRight A B M :=
  (smallAdjunction A B (ULift.{max u t} M)).restrictFullyFaithful
    (ModuleCat.fullyFaithfulUliftFunctor B) (ModuleCat.fullyFaithfulUliftFunctor A)
    (uliftTensorIso A B M) (uliftHomIso A B M)

/-- The unit of `M ⊗_B - ⊣ Hom_A(M, -)` sends `n` to `m ↦ m ⊗ n`. -/
@[simp]
theorem bimodLeftHomAdjunction_unit_app_hom_apply_apply (N : ModuleCat.{v} B) (n : N) (m : M) :
    ModuleCat.Hom.hom (A := N) (B := (bimodHomRight A B M).obj ((bimodLeftFunctor A B M).obj N))
      ((bimodLeftHomAdjunction A B M).unit.app N) n m = tmul ℤ B (M := M) (N := N) m n := by
  have h := ConcreteCategory.congr_hom
    (Adjunction.map_restrictFullyFaithful_unit_app (smallAdjunction A B (ULift.{max u t} M))
      (ModuleCat.fullyFaithfulUliftFunctor B) (ModuleCat.fullyFaithfulUliftFunctor A)
      (uliftTensorIso A B M) (uliftHomIso A B M) N) (ULift.up n)
  refine (congrArg (fun f ↦ (ULift.down f : M →ₗ[A] _) m) h).trans ?_
  refine (congrArg (fun z ↦ (ULift.down ((uliftTensorIso A B M).hom.app N |>.hom z)))
    (smallAdjunction_unit_app_hom_apply_apply A B (ULift.{max u t} M)
      ((ModuleCat.uliftFunctor.{max u t} B).obj N) (ULift.up n) (ULift.up m))).trans ?_
  exact congrArg ULift.down (ulift_tmul (ULift.up m) (ULift.up n))

/-- Under `M ⊗_B - ⊣ Hom_A(M, -)`, a map `φ : M ⊗_B N ⟶ X` corresponds to the map sending `n` to
`m ↦ φ (m ⊗ n)`. -/
@[simp]
theorem bimodLeftHomAdjunction_homEquiv_apply_hom_apply_apply {N : ModuleCat.{v} B}
    {X : ModuleCat.{v} A} (φ : (bimodLeftFunctor A B M).obj N ⟶ X) (n : N) (m : M) :
    ((bimodLeftHomAdjunction A B M).homEquiv N X φ).hom n m =
      φ.hom (tmul ℤ B (M := M) (N := N) m n) := by
  rw [Adjunction.homEquiv_unit]
  exact congrArg φ.hom (bimodLeftHomAdjunction_unit_app_hom_apply_apply A B M N n m)

/-- Under `M ⊗_B - ⊣ Hom_A(M, -)`, a map `ψ : N ⟶ Hom_A(M, X)` corresponds to the map sending
`m ⊗ n` to `ψ n m`. -/
@[simp]
theorem bimodLeftHomAdjunction_homEquiv_symm_apply_hom_tmul {N : ModuleCat.{v} B}
    {X : ModuleCat.{v} A} (ψ : N ⟶ (bimodHomRight A B M).obj X) (m : M) (n : N) :
    (((bimodLeftHomAdjunction A B M).homEquiv N X).symm ψ).hom (tmul ℤ B (M := M) (N := N) m n) =
      ψ.hom n m := by
  rw [← bimodLeftHomAdjunction_homEquiv_apply_hom_apply_apply, Equiv.apply_symm_apply]

/-- The counit of `M ⊗_B - ⊣ Hom_A(M, -)` evaluates: it sends `m ⊗ f` to `f m`. -/
@[simp]
theorem bimodLeftHomAdjunction_counit_app_hom_tmul (X : ModuleCat.{v} A) (m : M)
    (f : (bimodHomRight A B M).obj X) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      (((bimodLeftHomAdjunction A B M).counit.app X).hom
        (tmul ℤ B (M := M) (N := (bimodHomRight A B M).obj X) m f) = f m) := by
  rw [← Adjunction.homEquiv_symm_id]
  exact bimodLeftHomAdjunction_homEquiv_symm_apply_hom_tmul A B M (𝟙 _) m f

/-- `M ⊗_B -` is left adjoint to `Hom_A(M, -)`. -/
theorem nonempty_bimodLeftHomAdjunction :
    Nonempty (bimodLeftFunctor A B M ⊣ bimodHomRight A B M) :=
  ⟨bimodLeftHomAdjunction A B M⟩

end Adjunction

end TauCeti.BalancedTensorProduct
