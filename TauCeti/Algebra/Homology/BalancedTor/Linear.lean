/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Linear

/-!
# `R`-linear comparison of `Tor` over a ring with `Tor` over a linear category

Let `A` be an algebra over a commutative ring `R` and `C` an essentially small `R`-linear
preadditive category. Suppose that a functor `F` from right `A`-modules to right `C`-modules and a
functor `V` from left `A`-modules to left `C`-modules, the latter preserving homology and projective
objects (for instance an equivalence), carry the balanced tensor product over `A` to the `R`-linear
coend tensor product over `C`, as `R`-modules and naturally in both modules. Deriving this
comparison in the left module identifies `Tor_n^A(M, N)` with the `R`-linear
`ModCat.linearTor R n (F M) (V N)`, as `R`-modules and naturally in both modules
(`TauCeti.balancedTorLinearIsoOfFunctorLinearIso`).

This is the `R`-linear counterpart of `TauCeti.balancedTorForgetIsoOfFunctorForgetIso`, which
compares the underlying abelian groups with `ModCat.tor`.

For `C = SingleObj Aᵐᵒᵖ`, with `F` and `V` the equivalences `moduleCatMulOppositeEquivModCatOp A`
and `moduleCatEquivModCat A`, this identifies `Tor_n^A` with `ModCat.linearTor R n`
(`TauCeti.balancedTorLinearIso`), refining `TauCeti.balancedTorForgetIso`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Theorem 2.7.2, p. 58, where
  `Tor_n^R(A, B)` for a right `R`-module `A` and a left `R`-module `B` is `L_n(A ⊗_R -)(B)`.
* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §11, pp. 50–52, for modules and
  tensor products over a linear category over a commutative ring.
-/

public section

noncomputable section

open CategoryTheory

universe v u t

namespace TauCeti

variable {R : Type t} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [Small.{v} A]
  {C : Type*} [Category* C] [Preadditive C] [Linear R C] [EssentiallySmall.{v} C]
  {F : ModuleCat.{v} Aᵐᵒᵖ ⥤ ModCat.{v} Cᵒᵖ} {V : ModuleCat.{v} A ⥤ ModCat.{v} C} [V.Additive]
  [V.PreservesHomology] [V.PreservesProjectiveObjects]

/-- The left derived functor of the comparison of tensor products at a right module `M`, followed
by `leftDerivedPrecompIso` for `V`. -/
private def balancedTorLinearIsoApp
    (e : BalancedTensorProduct.functor.{v} R A ≅
      F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ)
    (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (BalancedTor R A n).obj M ≅ V ⋙ ((ModCat.linearTensor R).obj (F.obj M)).leftDerived n :=
  NatIso.leftDerived (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M)) (e.app M) n ≪≫
    (Functor.leftDerivedPrecompIso _ (Iso.refl _) n).symm

private theorem balancedTorLinearIsoApp_naturality
    (e : BalancedTensorProduct.functor.{v} R A ≅
      F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ)
    {M M' : ModuleCat.{v} Aᵐᵒᵖ} (f : M ⟶ M') :
    (BalancedTor R A n).map f ≫ (balancedTorLinearIsoApp e n M').hom =
      (balancedTorLinearIsoApp e n M).hom ≫
        Functor.whiskerLeft V (NatTrans.leftDerived ((ModCat.linearTensor R).map (F.map f)) n) := by
  -- The slices of the composite are those of `linearTensor R` precomposed with `V`, but instance
  -- search does not unfold `Functor.comp`.
  have (X : ModuleCat.{v} Aᵐᵒᵖ) :
      ((F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V).obj X).Additive :=
    inferInstanceAs (V ⋙ (ModCat.linearTensor R).obj (F.obj X)).Additive
  let τ := (ModCat.linearTensor R).map (F.map f)
  -- The naturality square of `e` at `f`, derived in degree `n`.
  have hder : NatTrans.leftDerived ((BalancedTensorProduct.functor R A).map f) n ≫
      (NatIso.leftDerived (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M')) (e.app M') n).hom =
        (NatIso.leftDerived (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M)) (e.app M) n).hom ≫
          NatTrans.leftDerived (Functor.whiskerLeft V τ) n := by
    rw [NatIso.leftDerived_hom, NatIso.leftDerived_hom, ← NatTrans.leftDerived_comp,
      ← NatTrans.leftDerived_comp]
    exact congrArg (NatTrans.leftDerived · n) (e.hom.naturality f)
  have hpre := Functor.leftDerivedPrecompIso_naturality (V := V) (Iso.refl _) (Iso.refl _) τ
    (Functor.whiskerLeft V τ) (by simp) n
  let P (X : ModuleCat.{v} Aᵐᵒᵖ) := Functor.leftDerivedPrecompIso V
    (Iso.refl (V ⋙ (ModCat.linearTensor R).obj (F.obj X))) n
  have key : NatTrans.leftDerived (Functor.whiskerLeft V τ) n ≫ (P M').inv =
      (P M).inv ≫ Functor.whiskerLeft V (NatTrans.leftDerived τ n) := by
    rw [Iso.comp_inv_eq, Category.assoc, hpre, Iso.inv_hom_id_assoc]
  -- `(BalancedTor R A n).map f` is `NatTrans.leftDerived ((functor R A).map f) n` only up to
  -- unfolding `BalancedTor.obj`, so the composite is assembled from `hder` and `key` by
  -- associativity rather than by rewriting with `balancedTor_map`.
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (P M').inv) hder).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (Category.assoc _ _ _).symm)))

variable (R A) in
/-- **`R`-linear `Tor` along a comparison of tensor products.** Let `C` be an essentially small
`R`-linear preadditive category, `F` a functor from right `A`-modules to right `C`-modules, and `V`
a functor from left `A`-modules to left `C`-modules preserving homology and projective objects (for
instance an equivalence). An identification `e` of the `R`-modules `M ⊗_A N` with the `R`-linear
coend tensor products `F M ⊗_C V N`, natural in both modules, induces one of the `R`-modules
`Tor_n^A(M, N)` with `ModCat.linearTor R n (F M) (V N)`, naturally in both modules. -/
def balancedTorLinearIsoOfFunctorLinearIso
    (e : BalancedTensorProduct.functor.{v} R A ≅
      F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ) :
    BalancedTor R A n ≅ F ⋙ ModCat.linearTor R n ⋙ (Functor.whiskeringLeft _ _ _).obj V :=
  NatIso.ofComponents (fun M ↦ balancedTorLinearIsoApp e n M ≪≫
      Functor.isoWhiskerLeft V (eqToIso (ModCat.linearTor_obj R n (F.obj M)).symm))
    fun {M M'} f ↦ by
      simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, eqToIso.hom, Functor.comp_map,
        Functor.whiskeringLeft_obj_map, ModCat.linearTor_map, ← Category.assoc,
        balancedTorLinearIsoApp_naturality]
      simp only [Category.assoc, ← Functor.whiskerLeft_comp]
      congr 2
      simp

/-- The component of `balancedTorLinearIsoOfFunctorLinearIso` at a right module `M` is the left
derived functor of the comparison of tensor products at `M`, followed by `leftDerivedPrecompIso`
for `V`. -/
theorem balancedTorLinearIsoOfFunctorLinearIso_hom_app
    (e : BalancedTensorProduct.functor.{v} R A ≅
      F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ)
    (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (balancedTorLinearIsoOfFunctorLinearIso R A e n).hom.app M =
      NatTrans.leftDerived (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M)) (e.hom.app M) n ≫
        (Functor.leftDerivedPrecompIso V
          (Iso.refl (V ⋙ (ModCat.linearTensor R).obj (F.obj M))) n).inv ≫
        Functor.whiskerLeft V (eqToHom (ModCat.linearTor_obj R n (F.obj M)).symm) :=
  (Category.assoc _ _ _).trans (congrArg (· ≫ _)
    (NatIso.leftDerived_hom (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M)) (e.app M) n))

open scoped ModCat ModuleCat.Algebra in
variable (R A) in
/-- **`Tor` over a ring as `R`-linear `Tor` over its one-object category.** The `R`-modules
`Tor_n^A(M, N)` are the `R`-modules `ModCat.linearTor R n` over the `R`-linear category
`SingleObj Aᵐᵒᵖ` of the corresponding modules, naturally in both modules. This refines
`balancedTorForgetIso`, which compares the underlying abelian groups with `ModCat.tor`. -/
def balancedTorLinearIso (n : ℕ) :
    BalancedTor R A n ≅ (moduleCatMulOppositeEquivModCatOp.{v} A).functor ⋙
      ModCat.linearTor (C := SingleObj Aᵐᵒᵖ) R n ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{v} A).functor :=
  balancedTorLinearIsoOfFunctorLinearIso R A (BalancedTensorProduct.functorLinearIso R A) n

open scoped ModCat ModuleCat.Algebra in
/-- The component of `balancedTorLinearIso` at a right module `M` is the left derived functor of
the component of `BalancedTensorProduct.functorLinearIso` at `M`, followed by
`leftDerivedPrecompIso` for the equivalence `moduleCatEquivModCat`. -/
@[simp]
theorem balancedTorLinearIso_hom_app (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (balancedTorLinearIso R A n).hom.app M =
      NatTrans.leftDerived
          (G := (moduleCatEquivModCat.{v} A).functor ⋙ (ModCat.linearTensor R).obj
            ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M))
          ((BalancedTensorProduct.functorLinearIso R A).hom.app M) n ≫
        (Functor.leftDerivedPrecompIso (moduleCatEquivModCat.{v} A).functor
          (Iso.refl ((moduleCatEquivModCat.{v} A).functor ⋙ (ModCat.linearTensor R).obj
            ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M))) n).inv ≫
        Functor.whiskerLeft (moduleCatEquivModCat.{v} A).functor
          (eqToHom (ModCat.linearTor_obj (C := SingleObj Aᵐᵒᵖ) R n
            ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M)).symm) :=
  balancedTorLinearIsoOfFunctorLinearIso_hom_app _ n M

end TauCeti
