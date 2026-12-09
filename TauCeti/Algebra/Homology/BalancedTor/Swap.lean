/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Swap
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic

/-!
# Swapping the arguments of Tor over a ring

For an algebra `A` over a commutative ring `R`, a right `A`-module `M` and a left `A`-module `N`,
this file constructs an `R`-linear isomorphism `Tor_n^A(M, N) ≅ Tor_n^{Aᵐᵒᵖ}(N, M)`, natural in
both modules (`TauCeti.balancedTorSwapIso`). Here `N` is a right `Aᵐᵒᵖ`-module through the ring
isomorphism `RingEquiv.opOp A : A ≃+* Aᵐᵒᵖᵐᵒᵖ`, and `M` is a left `Aᵐᵒᵖ`-module. Since
`BalancedTor` is derived in its left module, the swap shows that `Tor_n^A(M, N)` is also computed by
a projective resolution of the right module `M`. In particular, positive-degree `Tor` vanishes when
the right module is projective (`TauCeti.isZero_balancedTor_succ_of_projective_right`).

The swap is deduced from the swap for modules over a preadditive category,
`TauCeti.ModCat.torSwapIso`, applied to the one-object category `SingleObj Aᵐᵒᵖ`. On the side of
`A`, forgetting the `R`-module structure on `Tor` recovers `Tor` over `SingleObj Aᵐᵒᵖ`
(`TauCeti.balancedTorForgetIso`). On the side of `Aᵐᵒᵖ`, it recovers `Tor` over the opposite
category `(SingleObj Aᵐᵒᵖ)ᵒᵖ` (`TauCeti.balancedTorOpForgetIso`), because reversing the factors of
`N ⊗_{Aᵐᵒᵖ} M` gives `M ⊗_A N`, the coend tensor product over `SingleObj Aᵐᵒᵖ`, and swapping the
factors of a coend tensor product passes to the opposite category
(`TauCeti.ModCat.tensorObjSwapIso`). On underlying abelian groups the swap is the composite of these
comparisons with `TauCeti.ModCat.torSwapIso`
(`TauCeti.forget₂_map_balancedTorSwapIso_hom_app_app`).

The resulting isomorphism of abelian groups is `R`-linear: multiplication by `r` on `Tor_n^A(M, N)`
is induced by multiplication by `r` on `N`, and multiplication by `r` on `Tor_n^{Aᵐᵒᵖ}(N, M)` is
induced by multiplication by `r` on the same module `N` (the `R`-linearity of `BalancedTor` in each
variable), so naturality in `N` matches the two actions.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Theorem 2.7.2, p. 58, for the balance of Tor.
* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §6, for the tensor product over
  a ring as the tensor product of functors on the one-object category.
-/

public section

noncomputable section

open CategoryTheory Limits MulOpposite

universe v u t

namespace TauCeti

section Comparison

variable (A : Type u) [Ring A]

variable [Small.{v} A]

/-- The coend tensor product over `(SingleObj Aᵐᵒᵖ)ᵒᵖ` of the modules given by a right
`Aᵐᵒᵖ`-module `P` and a left `Aᵐᵒᵖ`-module `M` is the balanced tensor product `P ⊗_{Aᵐᵒᵖ} M` over
`ℤ`: swap the factors back to `SingleObj Aᵐᵒᵖ`, compare with `M ⊗_A P` there, and reverse the
factors of the balanced tensor product. -/
private def tensorOpIntIso (P : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (ModCat.tensor.obj ((ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor.obj
        ((moduleCatEquivModCat.{v} A).functor.obj
          ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom).obj P)))).obj
        ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) ≅
      AddCommGrpCat.of (BalancedTensorProduct ℤ Aᵐᵒᵖ P M) :=
  (ModCat.tensorObjSwapIso _ _).symm ≪≫ ModuleCat.tensorObjSingleObjIso M _ ≪≫
    (BalancedTensorProduct.reverseEquiv ℤ A
      (W := (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom).obj P)
      fun _ _ ↦ rfl).toAddEquiv.toAddCommGrpIso

/-- `tensorOpIntIso` sends the class of a pure tensor to the balanced pure tensor. -/
private theorem tensorOpIntIso_hom_tmul (P : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (X : (SingleObj Aᵐᵒᵖ)ᵒᵖ) (p : P) (m : M) :
    (tensorOpIntIso A P M).hom (ModCat.tmul X p m) = BalancedTensorProduct.tmul ℤ Aᵐᵒᵖ p m := by
  simp only [tensorOpIntIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.comp_apply]
  -- The pure-tensor rules are stated for the module values of the one-object functors, which match
  -- the elements here only after unfolding the functors, hence `erw`.
  erw [ModCat.tensorObjSwapIso_inv_tmul, ModuleCat.tensorObjSingleObjIso_hom_tmul]
  exact BalancedTensorProduct.reverseEquiv_tmul ℤ A
    (W := (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom).obj P) (fun _ _ ↦ rfl) m p

private theorem tensorOpIntIso_naturality {P P' : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ}
    {M M' : ModuleCat.{v} Aᵐᵒᵖ} (f : P ⟶ P') (g : M ⟶ M') :
    (ModCat.tensor.map ((ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor.map
        ((moduleCatEquivModCat.{v} A).functor.map
          ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom).map f)))).app
        ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) ≫
      (ModCat.tensor.obj ((ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor.obj
        ((moduleCatEquivModCat.{v} A).functor.obj
          ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom).obj P')))).map
        ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.map g) ≫
      (tensorOpIntIso A P' M').hom =
    (tensorOpIntIso A P M).hom ≫ AddCommGrpCat.ofHom
      (BalancedTensorProduct.map (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
        (fun a p ↦ f.hom.map_smul (op a) p) (fun a m ↦ g.hom.map_smul a m)).toAddMonoidHom := by
  apply ModCat.tensorObj_hom_ext
  intro X p m
  simp only [CategoryTheory.comp_apply]
  rw [ModCat.tensor_map_app_tmul, ModCat.tensor_obj_map_tmul]
  -- The mapped elements are `f p` and `g m` after unfolding the one-object functors.
  refine (tensorOpIntIso_hom_tmul A P' M' X (f p) (g m)).trans
    ((BalancedTensorProduct.map_tmul (f.hom.restrictScalars ℤ) (g.hom.restrictScalars ℤ)
      (fun a p ↦ f.hom.map_smul (op a) p) (fun a m ↦ g.hom.map_smul a m) p m).symm.trans ?_)
  exact congrArg _ (tensorOpIntIso_hom_tmul A P M X p m).symm

variable (R : Type t) [CommRing R] [Algebra R A]

/-- The underlying abelian-group-valued balanced tensor product bifunctor over `Aᵐᵒᵖ` is the coend
tensor product bifunctor over `(SingleObj Aᵐᵒᵖ)ᵒᵖ`, naturally in both modules. -/
private def functorOpForgetIso :
    BalancedTensorProduct.functor.{v} R Aᵐᵒᵖ ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom ⋙
          (moduleCatEquivModCat.{v} A).functor ⋙
            (ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor) ⋙ ModCat.tensor ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatMulOppositeEquivModCatOp.{v} A).functor :=
  BalancedTensorProduct.functorForgetIsoOfIntIso R _ (tensorOpIntIso A)
    fun f g ↦ tensorOpIntIso_naturality A f g

end Comparison

section Forget

variable (R : Type t) [CommRing R] (A : Type u) [Ring A] [Algebra R A] [Small.{v} A]

/-- Forgetting the `R`-module structure on `BalancedTor R Aᵐᵒᵖ n` recovers the preadditive `Tor`
over `(SingleObj Aᵐᵒᵖ)ᵒᵖ`: a right `Aᵐᵒᵖ`-module is a left `A`-module through `RingEquiv.opOp A`,
hence a left module over `SingleObj Aᵐᵒᵖ`, that is, a right module over `(SingleObj Aᵐᵒᵖ)ᵒᵖ`. -/
def balancedTorOpForgetIso (n : ℕ) :
    BalancedTor R Aᵐᵒᵖ n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom ⋙
          (moduleCatEquivModCat.{v} A).functor ⋙
            (ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor) ⋙
        ModCat.tor (C := (SingleObj Aᵐᵒᵖ)ᵒᵖ) n ⋙
          (Functor.whiskeringLeft _ _ _).obj (moduleCatMulOppositeEquivModCatOp.{v} A).functor :=
  balancedTorForgetIsoOfFunctorForgetIso R Aᵐᵒᵖ (functorOpForgetIso A R) n

/-- The swap of `Tor` on underlying abelian groups. -/
private def balancedTorSwapForgetIso (n : ℕ) :
    BalancedTor R A n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom ⋙
          BalancedTor R Aᵐᵒᵖ n).flip ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
  balancedTorForgetIso R A n ≪≫
    Functor.isoWhiskerLeft (moduleCatMulOppositeEquivModCatOp.{v} A).functor
      (Functor.isoWhiskerRight (ModCat.torSwapIso n)
        ((Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{v} A).functor)) ≪≫
    -- Regard the swapped bifunctor as a functor of the left `A`-module.
    (Iso.refl _ : _ ≅ ((moduleCatEquivModCat.{v} A).functor ⋙
      (ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor ⋙
        ModCat.tor (C := (SingleObj Aᵐᵒᵖ)ᵒᵖ) n ⋙
          (Functor.whiskeringLeft _ _ _).obj
            (moduleCatMulOppositeEquivModCatOp.{v} A).functor).flip) ≪≫
    (flipFunctor _ _ _).mapIso ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.opOp A) :
          ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ ≌ ModuleCat.{v} A).counitIso.symm
        ((moduleCatEquivModCat.{v} A).functor ⋙
          (ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor ⋙ ModCat.tor (C := (SingleObj Aᵐᵒᵖ)ᵒᵖ) n ⋙
            (Functor.whiskeringLeft _ _ _).obj (moduleCatMulOppositeEquivModCatOp.{v} A).functor) ≪≫
      Functor.associator _ _ _) ≪≫
    (flipFunctor _ _ _).mapIso (Functor.isoWhiskerLeft
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom)
      (balancedTorOpForgetIso R A n).symm)

section Linear

open scoped ModuleCat.Algebra

omit [Small.{v} A] in
/-- Restricting scalars along `(RingEquiv.opOp A).symm` preserves the action of `r : R`. -/
private theorem restrictScalars_map_smul_id (N : ModuleCat.{v} A) (r : R) :
    (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom).map (r • 𝟙 N) = r • 𝟙 _ := by
  ext
  rfl

/-- The component of the additive swap at `M` and `N`, as an equivalence of the underlying
groups. -/
private def balancedTorSwapAddEquiv (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((BalancedTor R A n).obj M).obj N ≃+
      ((BalancedTor R Aᵐᵒᵖ n).obj
        ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom).obj N)).obj M :=
  (((balancedTorSwapForgetIso R A n).app M).app N).addCommGroupIsoToAddEquiv

/-- The additive swap is `R`-linear. Multiplication by `r` on both sides is induced by
multiplication by `r` on the left `A`-module, so this is naturality in that module. -/
private theorem balancedTorSwapAddEquiv_smul (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (N : ModuleCat.{v} A) (r : R) (x : ((BalancedTor R A n).obj M).obj N) :
    balancedTorSwapAddEquiv R A n M N (r • x) = r • balancedTorSwapAddEquiv R A n M N x := by
  have h₁ : ((BalancedTor R A n).obj M).map (r • 𝟙 N) = r • 𝟙 _ := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  have h₂ : ((BalancedTor R Aᵐᵒᵖ n).map
      ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom).map (r • 𝟙 N))).app M =
        r • 𝟙 _ := by
    rw [restrictScalars_map_smul_id, Functor.map_smul, CategoryTheory.Functor.map_id,
      NatTrans.app_smul, NatTrans.id_app]
  have h := ((balancedTorSwapForgetIso R A n).hom.app M).naturality (r • 𝟙 N)
  dsimp only [Functor.comp_obj, Functor.flip_obj_obj, Functor.whiskeringRight_obj_obj,
    Functor.comp_map, Functor.flip_obj_map, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app] at h
  rw [h₁, h₂] at h
  exact ConcreteCategory.congr_hom h x

/-- **Balance of `Tor` over a ring.** For a right `A`-module `M` and a left `A`-module `N`,
`Tor_n^A(M, N) ≅ Tor_n^{Aᵐᵒᵖ}(N, M)` as `R`-modules, naturally in both modules. Here `N` is a right
`Aᵐᵒᵖ`-module through `RingEquiv.opOp A`, and `M` is a left `Aᵐᵒᵖ`-module. -/
def balancedTorSwapIso (n : ℕ) :
    BalancedTor.{v} R A n ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom ⋙
        BalancedTor.{v} R Aᵐᵒᵖ n).flip :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents
      (fun N ↦ ((balancedTorSwapAddEquiv R A n M N).toLinearEquiv
        (balancedTorSwapAddEquiv_smul R A n M N)).toModuleIso)
      fun g ↦ by
        ext x
        exact ConcreteCategory.congr_hom
          (((balancedTorSwapForgetIso R A n).hom.app M).naturality g) x)
    fun f ↦ by
      ext N x
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app ((balancedTorSwapForgetIso R A n).hom.naturality f) N) x

/-- **Balance of `Tor` over a ring**, as an existence statement:
`Tor_n^A(M, N) ≅ Tor_n^{Aᵐᵒᵖ}(N, M)` as `R`-modules, naturally in the right `A`-module `M` and the
left `A`-module `N`. See `balancedTorSwapIso` for the isomorphism. -/
theorem nonempty_balancedTorSwapIso (n : ℕ) :
    Nonempty (BalancedTor.{v} R A n ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom ⋙
        BalancedTor.{v} R Aᵐᵒᵖ n).flip) :=
  ⟨balancedTorSwapIso R A n⟩

/-- On underlying abelian groups, `balancedTorSwapIso` is the comparison with `Tor` over
`SingleObj Aᵐᵒᵖ`, followed by the preadditive swap `ModCat.torSwapIso`, the identification of `N`
with the restriction of scalars of its right `Aᵐᵒᵖ`-module, and the comparison with `Tor` over
`Aᵐᵒᵖ`. -/
theorem forget₂_map_balancedTorSwapIso_hom_app_app (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (N : ModuleCat.{v} A) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map
        (((balancedTorSwapIso R A n).hom.app M).app N) =
      ((balancedTorForgetIso R A n).hom.app M).app N ≫
        ((ModCat.torSwapIso n).hom.app
            ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M)).app
          ((moduleCatEquivModCat.{v} A).functor.obj N) ≫
        ((ModCat.tor n).map ((ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor.map
          ((moduleCatEquivModCat.{v} A).functor.map
            ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.opOp A) :
              ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ ≌ ModuleCat.{v} A).counitIso.inv.app N)))).app
          ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) ≫
        ((balancedTorOpForgetIso R A n).inv.app
          ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom).obj N)).app M := by
  rfl

/-- Positive-degree `Tor` vanishes when the right module is projective. -/
theorem isZero_balancedTor_succ_of_projective_right (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    [Projective M] (n : ℕ) : IsZero (((BalancedTor R A (n + 1)).obj M).obj N) :=
  (isZero_balancedTor_succ_of_projective R Aᵐᵒᵖ _ M n).of_iso
    (((balancedTorSwapIso R A (n + 1)).app M).app N)

end Linear

end Forget

end TauCeti
