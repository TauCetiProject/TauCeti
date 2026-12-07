/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.Algebra.Module.AuslanderReiten.SingleObj
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Transpose
public import TauCeti.CategoryTheory.Exact.Stable.Abelian

/-!
# The Auslander–Bridger formula over a ring

Let `A` be an algebra over a commutative ring `R`, and let `P₁ ⟶ P₀ ⟶ X ⟶ 0` be a presentation of a
left `A`-module `X` by finitely generated projective modules, with first map `f`. Write
`Tr f = AuslanderReitenTranspose f` for its Auslander–Bridger transpose, the cokernel of
`Hom_A(P₀, A) ⟶ Hom_A(P₁, A)`, a right `A`-module. This file proves the Auslander–Bridger formula

  `stable Hom_A(X, N) ≃ₗ[R] Tor₁^A(Tr f, N)`

for every left `A`-module `N` (`TauCeti.stableHomLinearEquivBalancedTorTranspose`), naturally in
`N` (`TauCeti.stableHomLinearEquivBalancedTorTranspose_naturality`). Here the stable `Hom` group is
the group of morphisms in the projective stable category of `ModuleCat A`, that is, linear maps
modulo those factoring through a projective module, and `Tor₁^A` is `TauCeti.BalancedTor R A 1`.

This is the one-object case of the formula over a preadditive category
(`TauCeti.ModCat.stableHomAddEquivTorTranspose`), applied to `SingleObj Aᵐᵒᵖ`. The equivalence
`moduleCatEquivModCat` carries `P₀` and `P₁` to finitely generated projective modules over
`SingleObj Aᵐᵒᵖ`, it carries `X` to the cokernel of the image of `f`
(`TauCeti.moduleCatEquivModCatCokernelIso`), and it identifies the stable `Hom` groups
(`TauCeti.ExactStructure.abelianStableHomAddEquiv`). Under `moduleCatMulOppositeEquivModCatOp`, the
ring transpose corresponds to the categorical transpose `ModCat.transpose`
(`TauCeti.moduleCatMulOppositeEquivModCatOpTransposeIso`), and `TauCeti.balancedTorForgetIso`
identifies `ModCat.tor 1` over `SingleObj Aᵐᵒᵖ` with `BalancedTor R A 1`. The resulting additive
equivalence is natural in `N`, so it commutes with the scalar endomorphisms `r • 𝟙 N` and is
therefore `R`-linear.

## References

* M. Auslander, *Functors and morphisms determined by objects*, in: Representation theory of
  algebras (Philadelphia, 1976), Lecture Notes in Pure Appl. Math. 37, Dekker, 1978, 1–244,
  Part I, §3, Proposition 3.2.
* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969),
  Chapter 2, §1, for the transpose.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u t

namespace TauCeti

variable {A : Type u} [Ring A]

variable (R : Type*) [CommRing R] [Algebra R A]
variable {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀]
  [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
  [Module.Projective A P₁] {X : ModuleCat.{u} A} {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] X}

/-- The additive equivalence underlying `stableHomLinearEquivBalancedTorTranspose`. -/
private def stableHomAddEquivBalancedTorTranspose (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) ≃+
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).obj N :=
  let S := (ExactStructure.abelian (ModCat.{u} (SingleObj Aᵐᵒᵖ))).projectiveStableFunctor
  (ExactStructure.abelianStableHomAddEquiv (moduleCatEquivModCat.{u} A) X N).trans <|
    (Linear.homCongr ℤ (S.mapIso (moduleCatEquivModCatCokernelIso hfπ hπ))
      (Iso.refl _)).toAddEquiv.trans <|
    (ModCat.stableHomAddEquivTorTranspose (moduleCatEquivModCatProjHom f) _).trans <|
    ((((ModCat.tor 1).mapIso (moduleCatMulOppositeEquivModCatOpTransposeIso f)).app
      _).symm.addCommGroupIsoToAddEquiv).trans
      (((balancedTorForgetIso R A 1).app _).app N).symm.addCommGroupIsoToAddEquiv

private theorem stableHomAddEquivBalancedTorTranspose_naturality (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) {N N' : ModuleCat.{u} A} (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) :
    stableHomAddEquivBalancedTorTranspose R hfπ hπ N'
        (φ ≫ (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map g) =
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).map g
        (stableHomAddEquivBalancedTorTranspose R hfπ hπ N φ) := by
  simp only [stableHomAddEquivBalancedTorTranspose, AddEquiv.trans_apply,
    ExactStructure.abelianStableHomAddEquiv_naturality]
  simp only [LinearEquiv.coe_toAddEquiv, AddEquiv.coe_toAddEquiv, Linear.homCongr_apply,
    Iso.refl_hom, Category.comp_id, Functor.mapIso_inv]
  rw [← Category.assoc, ModCat.stableHomAddEquivTorTranspose_naturality]
  have h₂ := ConcreteCategory.congr_hom (((ModCat.tor 1).map
    (moduleCatMulOppositeEquivModCatOpTransposeIso f).inv).naturality
      ((moduleCatEquivModCat.{u} A).functor.map g))
  have h₃ := ConcreteCategory.congr_hom (((balancedTorForgetIso R A 1).app
    (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).inv.naturality g)
  exact (congrArg _ (h₂ _)).trans (h₃ _)

open scoped ModuleCat.Algebra in
/-- **The Auslander–Bridger formula.** For a presentation `P₁ ⟶ P₀ ⟶ X ⟶ 0` of a left `A`-module
`X` by finitely generated projective modules with first map `f`, the stable morphisms from `X` to
a left module `N` form an `R`-module isomorphic to `Tor₁^A(Tr f, N)`, where `Tr f` is the
Auslander–Bridger transpose. -/
def stableHomLinearEquivBalancedTorTranspose (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    ((ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) ≃ₗ[R]
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).obj N where
  __ := stableHomAddEquivBalancedTorTranspose R hfπ hπ N
  map_smul' r φ := by
    have h : r • φ = φ ≫ (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map
        (r • 𝟙 N) := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id]
    simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, AddEquiv.coe_toEquiv,
      RingHom.id_apply]
    rw [h, stableHomAddEquivBalancedTorTranspose_naturality, Functor.map_smul,
      CategoryTheory.Functor.map_id]
    -- Under `ModuleCat.Algebra`, the morphism `r • 𝟙` of `R`-modules acts as multiplication by `r`.
    simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe, id_eq]

open scoped ModuleCat.Algebra in
/-- The Auslander–Bridger formula is natural in the left module. -/
theorem stableHomLinearEquivBalancedTorTranspose_naturality (hfπ : Function.Exact f π)
    (hπ : Function.Surjective π) {N N' : ModuleCat.{u} A} (g : N ⟶ N')
    (φ : (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj X ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.obj N) :
    stableHomLinearEquivBalancedTorTranspose R hfπ hπ N'
        (φ ≫ (ExactStructure.abelian (ModuleCat.{u} A)).projectiveStableFunctor.map g) =
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose f))).map g
        (stableHomLinearEquivBalancedTorTranspose R hfπ hπ N φ) :=
  stableHomAddEquivBalancedTorTranspose_naturality R hfπ hπ g φ

open scoped ModuleCat.Algebra in
/-- **The Auslander–Bridger formula**, `stable Hom_A(X, N) ≃ₗ[R] Tor₁^A(Tr f, N)`, for a
presentation `P₁ ⟶ P₀ ⟶ X ⟶ 0` by finitely generated projective modules with first map `f`. -/
theorem nonempty_stableHomEquivBalancedTorTranspose (R : Type t) [CommRing R] [Algebra R A]
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀]
    [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
    [Module.Projective A P₁] {X : ModuleCat.{u} A} {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] X}
    (hfπ : Function.Exact f π) (hπ : Function.Surjective π) (N : ModuleCat.{u} A) :
    Nonempty (((TauCeti.ExactStructure.projectiveStableFunctor
        (TauCeti.ExactStructure.abelian (ModuleCat.{u} A))).obj X ⟶
      (TauCeti.ExactStructure.projectiveStableFunctor
        (TauCeti.ExactStructure.abelian (ModuleCat.{u} A))).obj N) ≃ₗ[R]
      ((BalancedTor R A 1).obj (ModuleCat.of Aᵐᵒᵖ (TauCeti.AuslanderReitenTranspose f))).obj N) :=
  ⟨stableHomLinearEquivBalancedTorTranspose R hfπ hπ N⟩

end TauCeti
