/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Monoidal
public import TauCeti.CategoryTheory.Semisimple.DualBasis
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily

/-!
# The Deligne tensor product of finite semisimple categories

Let `k` be an algebraically closed field and `C`, `D` finite semisimple abelian `k`-linear
categories whose simple objects have finite-dimensional endomorphism spaces. By Schur's lemma the
representatives of the simple classes of `C` and of `D` are split simple families, so the pairs
`S ⊠ T` of representatives form a split simple family in the Deligne tensor product
`TauCeti.DeligneProduct k C D` (`TauCeti.DeligneProduct.isSplitSimpleFamily_simpleClasses`).

Consequently `C ⊠ D` is an abelian category, with the addition of morphisms of the matrix
category, and it is finite semisimple, with finite-dimensional morphism spaces. Its simple objects
are the `S ⊠ T`: the simple classes of `C ⊠ D` are the pairs of simple classes of `C` and `D`
(`TauCeti.DeligneProduct.simpleClassesEquiv`), so `C ⊠ D` has finitely many simple classes when `C`
and `D` do. For monoidal `C` and `D` with simple units, the unit `𝟙 ⊠ 𝟙` of `C ⊠ D` is simple.
Together with the rigidity of `C ⊠ D` (`TauCeti.CategoryTheory.Linear.DeligneProduct.Rigid`), this
makes the Deligne tensor product of two fusion categories a fusion category.

For split simple families over a field that is not algebraically closed, the same conclusions hold
through `TauCeti.IsSplitSimpleFamily.deligneProduct` and `TauCeti.IsSplitSimpleFamily.abelian`.

Algebraic closedness cannot be dropped: over `ℝ`, the category `C = D` of finite-dimensional
complex vector spaces has the simple object `ℂ` with endomorphisms `ℂ`, and in `C ⊠ D` the object
`ℂ ⊠ ℂ` has endomorphism ring `ℂ ⊗_ℝ ℂ ≅ ℂ × ℂ`, whose nontrivial idempotents do not split, so the
Deligne product is not abelian.

## Main declarations

* `TauCeti.DeligneProduct.isSplitSimpleFamily_simpleClasses`: the pairs of simple
  representatives form a split simple family;
* the instances `Abelian (DeligneProduct k C D)` and
  `IsFiniteSemisimpleCategory (DeligneProduct k C D)`, with finite-dimensional morphism spaces;
* `TauCeti.DeligneProduct.simpleClassesEquiv`: the bijection
  `SimpleClasses C × SimpleClasses D ≃ SimpleClasses (DeligneProduct k C D)`, sending `(S, T)` to
  the class of `S ⊠ T` (`TauCeti.DeligneProduct.simpleClassesEquiv_apply`,
  `TauCeti.DeligneProduct.nonempty_iso_simpleClassesEquiv_repr`);
* the instance `Simple (𝟙_ (DeligneProduct k C D))` for monoidal `C` and `D` with simple units.

## References

* [P. Deligne, *Catégories tannakiennes*][deligne1990], §5
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 1.11.1
  and Proposition 1.11.2
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

namespace TauCeti.DeligneProduct

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u₁) [Category.{v₁} C] [Abelian C] [HasFiniteBiproducts C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]
  (D : Type u₂) [Category.{v₂} D] [Abelian D] [HasFiniteBiproducts D] [Linear k D]
  [IsFiniteSemisimpleCategory D] [∀ T : SimpleClasses D, FiniteDimensional k (T.repr ⟶ T.repr)]

/-- The objects `S ⊠ T` for representatives `S` and `T` of the simple classes of `C` and `D` form
a split simple family in `C ⊠ D`. -/
theorem isSplitSimpleFamily_simpleClasses :
    IsSplitSimpleFamily k (fun p : SimpleClasses C × SimpleClasses D ↦
      ((bifunctor k C D).obj p.1.repr).obj p.2.repr) :=
  (TauCeti.isSplitSimpleFamily_simpleClasses k).deligneProduct
    (TauCeti.isSplitSimpleFamily_simpleClasses k)

/-- **The Deligne tensor product of finite semisimple categories is abelian**, with the addition
of morphisms of the matrix category. -/
instance : Abelian (DeligneProduct k C D) :=
  (isSplitSimpleFamily_simpleClasses k C D).abelian

/-- **The Deligne tensor product of finite semisimple categories is finite semisimple.** -/
instance : IsFiniteSemisimpleCategory (DeligneProduct k C D) :=
  (isSplitSimpleFamily_simpleClasses k C D).isFiniteSemisimpleCategory

/-- The morphism spaces of the Deligne tensor product of finite semisimple categories are
finite-dimensional. -/
instance (X Y : DeligneProduct k C D) : FiniteDimensional k (X ⟶ Y) :=
  (isSplitSimpleFamily_simpleClasses k C D).moduleFinite_hom X Y

/-- The simple classes of `C ⊠ D` are the pairs of simple classes of `C` and of `D`: the pair
`(S, T)` goes to the class of `S ⊠ T`. -/
def simpleClassesEquiv :
    SimpleClasses C × SimpleClasses D ≃ SimpleClasses (DeligneProduct k C D) :=
  (isSplitSimpleFamily_simpleClasses k C D).simpleClassesEquiv

variable {k C D} in
/-- The simple class of `C ⊠ D` indexed by `(S, T)` is the class of `S ⊠ T`. -/
@[simp]
theorem simpleClassesEquiv_apply (p : SimpleClasses C × SimpleClasses D) :
    simpleClassesEquiv k C D p =
      (have := (isSplitSimpleFamily_simpleClasses k C D).simple p
       SimpleClasses.classOf (((bifunctor k C D).obj p.1.repr).obj p.2.repr)) :=
  (isSplitSimpleFamily_simpleClasses k C D).simpleClassesEquiv_apply p

variable {k C D} in
/-- The representative of the simple class of `C ⊠ D` indexed by `(S, T)` is isomorphic to
`S ⊠ T`. -/
theorem nonempty_iso_simpleClassesEquiv_repr (p : SimpleClasses C × SimpleClasses D) :
    Nonempty ((simpleClassesEquiv k C D p).repr ≅ ((bifunctor k C D).obj p.1.repr).obj p.2.repr) :=
  ((isSplitSimpleFamily_simpleClasses k C D).nonempty_iso_simpleClassesEquiv p).map Iso.symm

/-- The Deligne tensor product of finite semisimple categories with finitely many simple classes
has finitely many simple classes. -/
instance [Finite (SimpleClasses C)] [Finite (SimpleClasses D)] :
    Finite (SimpleClasses (DeligneProduct k C D)) :=
  .of_equiv _ (simpleClassesEquiv k C D)

section Monoidal

open MonoidalCategory

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The unit `𝟙 ⊠ 𝟙` of the Deligne tensor product of finite semisimple monoidal categories with
simple units is simple. -/
instance [Simple (𝟙_ C)] [Simple (𝟙_ D)] : Simple (𝟙_ (DeligneProduct k C D)) :=
  have := (isSplitSimpleFamily_simpleClasses k C D).simple
    (SimpleClasses.classOf (𝟙_ C), SimpleClasses.classOf (𝟙_ D))
  .of_iso <| Functor.Monoidal.εIso (Functor.uncurry.obj (bifunctor k C D)) ≪≫
    ((bifunctor k C D).mapIso (SimpleClasses.classOfReprIso (𝟙_ C)).symm).app (𝟙_ D) ≪≫
      ((bifunctor k C D).obj _).mapIso (SimpleClasses.classOfReprIso (𝟙_ D)).symm

end Monoidal

end TauCeti.DeligneProduct
