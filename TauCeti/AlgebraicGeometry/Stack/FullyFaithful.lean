/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PointSet
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal.Square
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
public import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.Descent.LocallyFullyFaithful.Descent

/-!
# Fiberwise fully faithful morphisms of stacks in groupoids

A morphism `f : X ⟶ Y` of stacks in groupoids is *fiberwise fully faithful* if its component on
the fibre over every scheme is a fully faithful functor. Monomorphisms of algebraic stacks are
exactly the morphisms with this property (Stacks, Lemma 100.8.4), and this file proves the parts
of that characterization which are statements about stacks in groupoids:

* `f` is fiberwise fully faithful exactly when its relative diagonal `X ⟶ X ×_Y X` is a fiberwise
  equivalence;
* `f` is fiberwise fully faithful exactly when its base change `T ×_Y X ⟶ T` along every morphism
  `h_T ⟶ Y` from the stack of a scheme is;
* a morphism of fppf sheaves is a monomorphism exactly when the induced morphism of stacks in
  setoids is fiberwise fully faithful.

For a morphism whose base changes to schemes are stacks in setoids of fppf sheaves, such as a
morphism representable by algebraic spaces, the last two statements reduce fiberwise full
faithfulness to the base changes being monomorphisms of sheaves. Fiberwise fully faithful
morphisms contain the fiberwise equivalences and are stable under composition and base change, and
precomposition with a fiberwise equivalence does not change whether a morphism is fiberwise fully
faithful. A fiberwise fully faithful morphism is injective on point sets: two field-valued objects
whose images become isomorphic over a common field extension are already isomorphic there. For
`f : X ⟶ X'` fiberwise fully faithful and any `g : X' ⟶ Y`, the square formed by the relative
diagonals `X ⟶ X ×_Y X` and `X' ⟶ X' ×_Y X'` is 2-cartesian (Stacks, Lemma 100.8.6).

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseFullyFaithful`: the component over
  every scheme is full and faithful.
* `StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff_isFiberwiseEquiv_diagonal`: `f` is
  fiberwise fully faithful exactly when its relative diagonal is a fiberwise equivalence.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseFullyFaithful_fst`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseFullyFaithful_snd` and
  `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff_forall_fst`:
  fiberwise full faithfulness is stable under base change, and is checked on base changes along
  morphisms from the stacks of schemes.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseFullyFaithful_of_fst`:
  fiberwise full faithfulness descends along an fppf-locally essentially surjective morphism.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseFullyFaithful_ofSheafMap_iff`: for
  a morphism `α` of fppf sheaves, `ofSheafMap α` is fiberwise fully faithful exactly when `α` is a
  monomorphism.
* `StackInGroupoids.Hom.IsFiberwiseFullyFaithful.isFiberwiseEquiv_diagonalSquareLift`: the square
  of relative diagonals along a fiberwise fully faithful morphism is 2-cartesian.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseFullyFaithful.pointSetMap_injective`:
  a fiberwise fully faithful morphism is injective on point sets.

## References

* [Stacks Project, Lemma 100.8.4, Tag 04ZZ](https://stacks.math.columbia.edu/tag/04ZZ)
* [Stacks Project, Lemma 100.8.5, Tag 0500](https://stacks.math.columbia.edu/tag/0500)
* Stacks Project, Properties of Algebraic Stacks, Lemma 100.8.6
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

namespace Hom

variable {X Y Z : StackInGroupoids.{u}}

/-- A morphism of stacks in groupoids is fiberwise fully faithful if its component on the fibre
over every scheme is a full and faithful functor. -/
def IsFiberwiseFullyFaithful (f : Hom X Y) : Prop :=
  ∀ T : Scheme.{u},
    (f.app (.mk (op T))).toFunctor.Full ∧ (f.app (.mk (op T))).toFunctor.Faithful

lemma isFiberwiseFullyFaithful_iff (f : Hom X Y) :
    f.IsFiberwiseFullyFaithful ↔ ∀ T : Scheme.{u},
      (f.app (.mk (op T))).toFunctor.Full ∧ (f.app (.mk (op T))).toFunctor.Faithful :=
  Iff.rfl

/-- A fiberwise equivalence is fiberwise fully faithful. -/
lemma IsFiberwiseEquiv.isFiberwiseFullyFaithful {f : Hom X Y} (hf : f.IsFiberwiseEquiv) :
    f.IsFiberwiseFullyFaithful := fun T ↦
  have := (isFiberwiseEquiv_iff f).1 hf T
  ⟨inferInstance, inferInstance⟩

@[simp]
lemma isFiberwiseFullyFaithful_id (X : StackInGroupoids.{u}) :
    IsFiberwiseFullyFaithful (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :=
  (isFiberwiseEquiv_id X).isFiberwiseFullyFaithful

lemma IsFiberwiseFullyFaithful.comp {f : Hom X Y} {g : Hom Y Z} (hf : f.IsFiberwiseFullyFaithful)
    (hg : g.IsFiberwiseFullyFaithful) :
    IsFiberwiseFullyFaithful (Pseudofunctor.StrongTrans.vcomp f g) := fun T ↦
  have := (hf T).1
  have := (hf T).2
  have := (hg T).1
  have := (hg T).2
  ⟨inferInstanceAs ((f.app (.mk (op T))).toFunctor ⋙ (g.app (.mk (op T))).toFunctor).Full,
    inferInstanceAs ((f.app (.mk (op T))).toFunctor ⋙ (g.app (.mk (op T))).toFunctor).Faithful⟩

/-- Precomposition with a fiberwise equivalence `f` neither creates nor destroys fiberwise full
faithfulness: `f ≫ g` is fiberwise fully faithful exactly when `g` is. -/
lemma IsFiberwiseEquiv.isFiberwiseFullyFaithful_vcomp_iff {f : Hom X Y} (hf : f.IsFiberwiseEquiv)
    (g : Hom Y Z) :
    IsFiberwiseFullyFaithful (Pseudofunctor.StrongTrans.vcomp f g) ↔
      g.IsFiberwiseFullyFaithful := by
  refine ⟨fun hfg T ↦ ?_, hf.isFiberwiseFullyFaithful.comp⟩
  have := (isFiberwiseEquiv_iff f).1 hf T
  -- The component of `g` is that of `f ≫ g` precomposed with a quasi-inverse of that of `f`.
  let e := (f.app (.mk (op T))).toFunctor.asEquivalence
  -- `(vcomp f g).app` is by definition the `Cat.Hom` composite of the components, whose
  -- underlying functor is `(f.app _).toFunctor ⋙ (g.app _).toFunctor`, and `e.functor` is
  -- `(f.app _).toFunctor` by definition of `Functor.asEquivalence`. The rewrite
  -- `Pseudofunctor.StrongTrans.comp_app` does not apply here because it is stated for the
  -- instance composition `≫` rather than for `vcomp`, so the type ascriptions below unfold it.
  have : (e.functor ⋙ (g.app (.mk (op T))).toFunctor).Full := (hfg T).1
  have : (e.functor ⋙ (g.app (.mk (op T))).toFunctor).Faithful := (hfg T).2
  exact ⟨Functor.Full.of_iso (e.invFunIdAssoc _), Functor.Faithful.of_iso (e.invFunIdAssoc _)⟩

/-- A morphism of stacks in groupoids is fiberwise fully faithful exactly when its relative
diagonal `X ⟶ X ×_Y X` is a fiberwise equivalence (Stacks, Lemma 100.8.4). -/
theorem isFiberwiseFullyFaithful_iff_isFiberwiseEquiv_diagonal (f : Hom X Y) :
    f.IsFiberwiseFullyFaithful ↔
      IsFiberwiseEquiv (Y := twoFiberProduct f f) (Stack.twoFiberProduct.diagonal.{u + 1, u} f) :=
  (forall_congr' fun _ ↦ (Stack.twoFiberProduct.isEquivalence_diagonal_app_iff f _).symm).trans
    (isFiberwiseEquiv_iff (Y := twoFiberProduct f f) _).symm

/-- For a morphism `α` of fppf sheaves, the induced morphism of stacks in setoids is fiberwise
fully faithful exactly when `α` is a monomorphism. -/
theorem isFiberwiseFullyFaithful_ofSheafMap_iff {F G : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (α : F ⟶ G) : (ofSheafMap α).IsFiberwiseFullyFaithful ↔ Mono α := by
  -- The components are faithful functors between discrete categories, which are full exactly
  -- when `α` is injective on sections.
  rw [ofSheafMap_def]
  refine ⟨fun h ↦ ?_, fun _ T ↦ ⟨(Pseudofunctor.full_ofPresheafMap_app_iff _ _).2
    (Sheaf.injective_app_of_mono α (op T)), inferInstance⟩⟩
  have (T : Scheme.{u}ᵒᵖ) : Mono (α.hom.app T) :=
    (mono_iff_injective _).2 ((Pseudofunctor.full_ofPresheafMap_app_iff _ _).1 (h T.unop).1)
  have : Mono α.hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ α

end Hom

namespace twoFiberProduct

variable {X Y Z : StackInGroupoids.{u}} (f : Hom X Z) (g : Hom Y Z)

/-- **2-base change of a fiberwise fully faithful morphism.** The first projection of the 2-fibre
product along a fiberwise fully faithful `g` is fiberwise fully faithful. -/
theorem isFiberwiseFullyFaithful_fst (hg : g.IsFiberwiseFullyFaithful) :
    Hom.IsFiberwiseFullyFaithful (X := twoFiberProduct f g)
      (Stack.twoFiberProduct.fst.{u + 1, u} f g) := fun T ↦
  have := (hg T).1
  have := (hg T).2
  ⟨Stack.twoFiberProduct.full_fst_app.{u + 1, u} f g (.mk (op T)),
    Stack.twoFiberProduct.faithful_fst_app.{u + 1, u} f g (.mk (op T))⟩

/-- **2-base change of a fiberwise fully faithful morphism.** The second projection of the
2-fibre product along a fiberwise fully faithful `f` is fiberwise fully faithful. -/
theorem isFiberwiseFullyFaithful_snd (hf : f.IsFiberwiseFullyFaithful) :
    Hom.IsFiberwiseFullyFaithful (X := twoFiberProduct f g)
      (Stack.twoFiberProduct.snd.{u + 1, u} f g) := fun T ↦
  have := (hf T).1
  have := (hf T).2
  ⟨Stack.twoFiberProduct.full_snd_app.{u + 1, u} f g (.mk (op T)),
    Stack.twoFiberProduct.faithful_snd_app.{u + 1, u} f g (.mk (op T))⟩

section Descent

variable {Y' : StackInGroupoids.{u}} (g : Hom Y' Y) (f : Hom X Y)

/-- An object `z` of `Y'` is isomorphic to a value of the projection `Y' ×_Y X ⟶ Y'` exactly when
`g z` is isomorphic to a value of `f`. -/
lemma essImage_fst_app_iff {T : Scheme.{u}} (z : Y'.toSchPseudofunctor.obj (.mk (op T))) :
    ((Stack.twoFiberProduct.fst.{u + 1, u} g f).app (.mk (op T))).toFunctor.essImage z ↔
      (f.app (.mk (op T))).toFunctor.essImage ((g.app (.mk (op T))).toFunctor.obj z) :=
  ⟨fun ⟨w, ⟨e⟩⟩ ↦ ⟨w.snd, ⟨w.iso.symm ≪≫ (g.app _).toFunctor.mapIso e⟩⟩,
    fun ⟨x, ⟨e⟩⟩ ↦ ⟨⟨z, x, e.symm⟩, ⟨Iso.refl _⟩⟩⟩

variable {f}

/-- **Descent of full faithfulness.** If `g : Y' ⟶ Y` is fppf-locally essentially surjective and the
projection `Y' ×_Y X ⟶ Y'` is fully faithful on fibres, then so is `f : X ⟶ Y`. -/
theorem isFiberwiseFullyFaithful_of_fst [g.IsLocallyEssSurj Scheme.fppfTopology]
    (h : Hom.IsFiberwiseFullyFaithful (X := twoFiberProduct g f)
      (Stack.twoFiberProduct.fst.{u + 1, u} g f)) : f.IsFiberwiseFullyFaithful := by
  have (T : Scheme.{u}) :
      ((Stack.twoFiberProduct.fst.{u + 1, u} g f).app (.mk (op T))).toFunctor.Full := (h T).1
  have (T : Scheme.{u}) :
      ((Stack.twoFiberProduct.fst.{u + 1, u} g f).app (.mk (op T))).toFunctor.Faithful := (h T).2
  have : f.IsLocallyFull Scheme.fppfTopology :=
    Pseudofunctor.StrongTrans.isLocallyFull_of_twoFiberProduct_fst.{_, _, u + 1, u} g f _
  have : f.IsLocallyFaithful Scheme.fppfTopology :=
    Pseudofunctor.StrongTrans.isLocallyFaithful_of_twoFiberProduct_fst.{_, _, u + 1, u} g f _
  exact fun T ↦ ⟨Pseudofunctor.StrongTrans.full_of_isLocallyFull f Scheme.fppfTopology T,
    Pseudofunctor.StrongTrans.faithful_of_isLocallyFaithful f Scheme.fppfTopology T⟩

end Descent

end twoFiberProduct

namespace Hom

variable {X Y : StackInGroupoids.{u}}

/-- A morphism of stacks in groupoids is fiberwise fully faithful exactly when its base change
`T ×_Y X ⟶ T` along every morphism `y : h_T ⟶ Y` from the stack of a scheme is. -/
theorem isFiberwiseFullyFaithful_iff_forall_fst (f : Hom X Y) :
    f.IsFiberwiseFullyFaithful ↔ ∀ ⦃T : Scheme.{u}⦄ (y : Hom (ofScheme T) Y),
      IsFiberwiseFullyFaithful (X := twoFiberProduct y f)
        (Stack.twoFiberProduct.fst.{u + 1, u} y f) := by
  refine ⟨fun hf _ y ↦ twoFiberProduct.isFiberwiseFullyFaithful_fst y f hf, fun h T ↦ ?_⟩
  -- For the converse, an object `x` of `X` over `T` is compared with others through the morphism
  -- `h_T ⟶ Y` attached to `f x` by the 2-Yoneda lemma, whose value at `𝟙 T` is isomorphic to `f x`.
  -- The morphism `h_T ⟶ Y` attached to `f x`, and the essential image of its component over `T`.
  let y (x : X.toSchPseudofunctor.obj (.mk (op T))) : Hom (ofScheme T) Y :=
    (yonedaEquiv T Y).inverse.obj ((f.app _).toFunctor.obj x)
  have hy (x : X.toSchPseudofunctor.obj (.mk (op T))) :
      ((y x).app (.mk (op T))).toFunctor.essImage ((f.app _).toFunctor.obj x) :=
    ⟨_, ⟨(yonedaEquiv T Y).counitIso.app _⟩⟩
  -- The component over `T` of the projection `T ×_Y X ⟶ T` is the first projection of the
  -- categorical pullback of the components of `y x` and `f` (`fst_app_toFunctor`); its source
  -- is that categorical pullback by definition of the 2-fibre product.
  have hπ (x : X.toSchPseudofunctor.obj (.mk (op T))) := h (y x) T
  simp only [Stack.twoFiberProduct.fst_app_toFunctor] at hπ
  refine ⟨⟨fun {x _} φ ↦ ?_⟩, ⟨fun {x _} _ _ hg ↦ ?_⟩⟩
  · have : (CategoricalPullback.π₁ ((y x).app (.mk (op T))).toFunctor
        (f.app (.mk (op T))).toFunctor).Full := (hπ x).1
    exact CategoricalPullback.map_surjective_of_full_π₁ (hy x) φ
  · have : (CategoricalPullback.π₁ ((y x).app (.mk (op T))).toFunctor
        (f.app (.mk (op T))).toFunctor).Faithful := (hπ x).2
    exact CategoricalPullback.map_injective_of_faithful_π₁ (hy x) hg

/-- **The square of diagonals along a fiberwise fully faithful morphism is 2-cartesian.** For
`f : X ⟶ X'` fiberwise fully faithful and any `g : X' ⟶ Y`, the morphism
`X ⟶ X' ×_{X' ×_Y X'} (X ×_Y X)` induced by `f`, the relative diagonal of `f ≫ g` and the
2-commutativity of the square of relative diagonals is a fiberwise equivalence (Stacks, Properties
of Algebraic Stacks, Lemma 100.8.6). -/
theorem IsFiberwiseFullyFaithful.isFiberwiseEquiv_diagonalSquareLift {X' : StackInGroupoids.{u}}
    {f : Hom X X'} (hf : f.IsFiberwiseFullyFaithful) (g : Hom X' Y) :
    IsFiberwiseEquiv
      (Y := twoFiberProduct (X := X') (Y := twoFiberProduct (f ≫ g) (f ≫ g))
        (Z := twoFiberProduct g g) (Stack.twoFiberProduct.diagonal.{u + 1, u} g)
        (Stack.twoFiberProduct.mapBoth.{u + 1, u} f g))
      (Stack.twoFiberProduct.diagonalSquareLift.{u + 1, u} f g) :=
  (isFiberwiseEquiv_iff _).2 fun T ↦
    have := (hf T).1
    have := (hf T).2
    Stack.twoFiberProduct.isEquivalence_diagonalSquareLift_app.{u + 1, u} (X := .mk (op T))

/-- A fiberwise fully faithful morphism of stacks in groupoids is injective on point sets
(Stacks, Lemma 100.8.5). -/
theorem IsFiberwiseFullyFaithful.pointSetMap_injective {f : Hom X Y}
    (hf : f.IsFiberwiseFullyFaithful) :
    Function.Injective (SchPseudofunctor.pointSetMap f) :=
  SchPseudofunctor.pointSetMap_injective f fun _ _ ↦ hf _

end Hom

end TauCeti.AlgebraicGeometry.StackInGroupoids
