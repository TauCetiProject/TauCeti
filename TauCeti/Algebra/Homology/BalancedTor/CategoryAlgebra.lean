/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Linear
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.CategoryAlgebra

/-!
# Tor over the category algebra of a category with finitely many objects

Let `C` be an essentially small preadditive category with finitely many objects, linear over a
commutative ring `R`, and let `Λ = CategoryAlgebra C` be its category algebra, an `R`-algebra.
By Mitchell's theorem, left `Λ`-modules `N` are left `C`-modules `x ↦ e_x N`
(`TauCeti.CategoryAlgebra.moduleCatEquivModCat`) and right `Λ`-modules `M` are right `C`-modules
`x ↦ M e_x` (`TauCeti.CategoryAlgebra.moduleCatMulOppositeEquivModCatOp`), where
`e_x = single x x (𝟙 x)`. These equivalences carry the coend tensor product over `C` to the
balanced tensor product over `Λ` (`TauCeti.CategoryAlgebra.functorForgetIso`). Deriving both in the
left module shows that they also carry `Tor` over `C` to `Tor` over `Λ`: forgetting the `R`-module
structure,

  `Tor_n^Λ(M, N) ≅ Tor_n^C(x ↦ M e_x, x ↦ e_x N)`,

naturally in both modules (`TauCeti.CategoryAlgebra.balancedTorForgetIso`). As a consequence,
there exist equivalences `ModCat C ≌ ModuleCat Λ` and `ModCat Cᵒᵖ ≌ ModuleCat Λᵐᵒᵖ`, fixed for all
degrees, under which `ModCat.tor n` matches `BalancedTor R Λ n` valued in abelian groups
(`TauCeti.exists_torCategoryAlgebraIso`); the proof takes the inverses of Mitchell's equivalences,
`F ↦ ⊕_x F(x)`. Since the comparison of tensor products is `R`-linear, so is the comparison of
`Tor`: as `R`-modules, `Tor_n^Λ(M, N)` is the `R`-linear `ModCat.linearTor R n` over `C`
(`TauCeti.CategoryAlgebra.balancedTorLinearIso` and `TauCeti.exists_linearTorCategoryAlgebraIso`).
Homological statements about modules over `C` therefore transfer to modules over
the ring `Λ`, and conversely.

## Main definitions and results

* `TauCeti.CategoryAlgebra.balancedTorForgetIso R C n`: the comparison of `BalancedTor R Λ n`,
  valued in abelian groups, with `ModCat.tor n` over `C`.
* `TauCeti.exists_torCategoryAlgebraIso`: there exist equivalences `ModCat C ≌ ModuleCat Λ` and
  `ModCat Cᵒᵖ ≌ ModuleCat Λᵐᵒᵖ`, fixed for all degrees, under which `Tor` over `C` matches `Tor`
  over `Λ` in every degree. The explicit statement about Mitchell's equivalences is
  `TauCeti.CategoryAlgebra.balancedTorForgetIso`.
* `TauCeti.CategoryAlgebra.balancedTorLinearIso R C n`: the comparison of the `R`-modules
  `BalancedTor R Λ n` with `ModCat.linearTor R n` over `C`.
* `TauCeti.exists_linearTorCategoryAlgebraIso`: the same existence statement for the `R`-linear
  `Tor` over `C` and `Tor` over `Λ` as `R`-modules.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §7: Theorem 7.1,
  pp. 33–36 (modules over the ring `[C]` of a small preadditive category are modules over `C`,
  equivalently so when `C` has finitely many objects), and p. 37, formula (1)
  (`Tor^{[C]}_n(S(F), S*(G)) ≅ Tor^C_n(F, G)`, obtained from the comparison of tensor products and
  the exactness of `S*`, which therefore preserves projective resolutions; stated there for
  covariant functors); §11, pp. 50–52 (the same constructions for a category linear over a
  commutative ring).
-/

public section

noncomputable section

open CategoryTheory

universe w v u

namespace TauCeti

variable (R : Type*) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Finite C]
  [Linear R C] [EssentiallySmall.{w} C]

namespace CategoryAlgebra

/-- **`Tor` over the category algebra is `Tor` over the category.** Forgetting the `R`-module
structure on `Tor_n^Λ(M, N)` over the category algebra `Λ` of `C` recovers `ModCat.tor n` over
`C` at the right `C`-module `x ↦ M e_x` and the left `C`-module `x ↦ e_x N`, naturally in both
modules. -/
def balancedTorForgetIso (n : ℕ) :
    BalancedTor.{w} R (CategoryAlgebra C) n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) ≅
      (moduleCatMulOppositeEquivModCatOp.{w} C).functor ⋙ ModCat.tor (C := C) n ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{w} C).functor :=
  balancedTorForgetIsoOfFunctorForgetIso R _ (functorForgetIso R C) n

/-- The component of `balancedTorForgetIso` at a right module `M` compares the left derived
functors through `leftDerivedCompIso` for the forgetful functor and `leftDerivedPrecompIso` for the
equivalence `moduleCatEquivModCat`. -/
@[simp]
theorem balancedTorForgetIso_hom_app (n : ℕ) (M : ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ) :
    (balancedTorForgetIso R C n).hom.app M =
      (((BalancedTensorProduct.functor R (CategoryAlgebra C)).obj M).leftDerivedCompIso _
          ((moduleCatEquivModCat.{w} C).functor ⋙
            ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp.{w} C).functor.obj M))
          ((functorForgetIso R C).app M) n).hom ≫
        (Functor.leftDerivedPrecompIso _ (Iso.refl _) n).inv :=
  balancedTorForgetIsoOfFunctorForgetIso_hom_app (functorForgetIso R C) n M

/-- **`Tor` over the category algebra is `R`-linear `Tor` over the category.** The `R`-module
`Tor_n^Λ(M, N)` over the category algebra `Λ` of `C` is `ModCat.linearTor R n` over `C` at the
right `C`-module `x ↦ M e_x` and the left `C`-module `x ↦ e_x N`, as `R`-modules and naturally in
both modules. -/
def balancedTorLinearIso (n : ℕ) :
    BalancedTor.{w} R (CategoryAlgebra C) n ≅
      (moduleCatMulOppositeEquivModCatOp.{w} C).functor ⋙ ModCat.linearTor R n ⋙
        (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{w} C).functor :=
  balancedTorLinearIsoOfFunctorLinearIso R _ (functorLinearIso R C) n

end CategoryAlgebra

/-- **`Tor` over `C` is `Tor` over the category algebra.** For a preadditive category `C` with
finitely many objects, there exist equivalences `E₁ : ModCat C ≌ ModuleCat Λ` and
`E₂ : ModCat Cᵒᵖ ≌ ModuleCat Λᵐᵒᵖ`, where `Λ = CategoryAlgebra C`, fixed for all degrees, under
which `ModCat.tor n` over `C` matches `BalancedTor R Λ n`, formed over `R` and valued in abelian
groups, in every degree `n`. The witnesses are the inverses of Mitchell's equivalences,
`F ↦ ⊕_x F(x)`; see `CategoryAlgebra.balancedTorForgetIso` for the explicit natural isomorphism. -/
theorem exists_torCategoryAlgebraIso :
    ∃ (E₁ : ModCat.{w} C ≌ ModuleCat.{w} (CategoryAlgebra C))
      (E₂ : ModCat.{w} Cᵒᵖ ≌ ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ), ∀ n : ℕ,
        Nonempty ((ModCat.tor (C := C) n : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ AddCommGrpCat.{w}) ≅
          E₂.functor ⋙
            (BalancedTor.{w} R (CategoryAlgebra C) n ⋙
              (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})) ⋙
            (Functor.whiskeringLeft _ _ _).obj E₁.functor) := by
  let e₁ := CategoryAlgebra.moduleCatEquivModCat.{w} C
  let e₂ := CategoryAlgebra.moduleCatMulOppositeEquivModCatOp.{w} C
  refine ⟨e₁.symm, e₂.symm, fun n ↦ ⟨?_⟩⟩
  -- Conjugate `balancedTorForgetIso` by the counit of `e₂` and by the unit of the equivalence
  -- `e₁.symm.congrLeft`, which precomposes functors on `ModCat C` with `e₁.functor`.
  exact (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight e₂.counitIso.symm (ModCat.tor n) ≪≫
    Functor.isoWhiskerLeft e₂.inverse
      (Functor.isoWhiskerLeft e₂.functor
          ((Functor.rightUnitor (ModCat.tor n)).symm ≪≫
            Functor.isoWhiskerLeft (ModCat.tor n) e₁.symm.congrLeft.unitIso) ≪≫
        Functor.isoWhiskerRight (CategoryAlgebra.balancedTorForgetIso R C n).symm
          ((Functor.whiskeringLeft _ _ _).obj e₁.inverse))

/-- **`R`-linear `Tor` over `C` is `Tor` over the category algebra.** For an `R`-linear
preadditive category `C` with finitely many objects, there exist equivalences
`E₁ : ModCat C ≌ ModuleCat Λ` and `E₂ : ModCat Cᵒᵖ ≌ ModuleCat Λᵐᵒᵖ`, where
`Λ = CategoryAlgebra C`, fixed for all degrees, under which `ModCat.linearTor R n` over `C` matches
`BalancedTor R Λ n` as `R`-modules, in every degree `n`. The witnesses are the inverses of
Mitchell's equivalences; see `CategoryAlgebra.balancedTorLinearIso` for the explicit natural
isomorphism. -/
theorem exists_linearTorCategoryAlgebraIso :
    ∃ (E₁ : ModCat.{w} C ≌ ModuleCat.{w} (CategoryAlgebra C))
      (E₂ : ModCat.{w} Cᵒᵖ ≌ ModuleCat.{w} (CategoryAlgebra C)ᵐᵒᵖ), ∀ n : ℕ,
        Nonempty ((ModCat.linearTor (C := C) R n :
            ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R) ≅
          E₂.functor ⋙ BalancedTor.{w} R (CategoryAlgebra C) n ⋙
            (Functor.whiskeringLeft _ _ _).obj E₁.functor) := by
  let e₁ := CategoryAlgebra.moduleCatEquivModCat.{w} C
  let e₂ := CategoryAlgebra.moduleCatMulOppositeEquivModCatOp.{w} C
  refine ⟨e₁.symm, e₂.symm, fun n ↦ ⟨?_⟩⟩
  -- Conjugate `balancedTorLinearIso` by the counit of `e₂` and by the unit of the equivalence
  -- `e₁.symm.congrLeft`, which precomposes functors on `ModCat C` with `e₁.functor`.
  exact (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight e₂.counitIso.symm (ModCat.linearTor R n) ≪≫
    Functor.isoWhiskerLeft e₂.inverse
      (Functor.isoWhiskerLeft e₂.functor
          ((Functor.rightUnitor (ModCat.linearTor R n)).symm ≪≫
            Functor.isoWhiskerLeft (ModCat.linearTor R n) e₁.symm.congrLeft.unitIso) ≪≫
        Functor.isoWhiskerRight (CategoryAlgebra.balancedTorLinearIso R C n).symm
          ((Functor.whiskeringLeft _ _ _).obj e₁.inverse))

end TauCeti
