/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Triangulated
public import TauCeti.Algebra.Homology.Monoidal.KFlat.TorAmplitude
import TauCeti.CategoryTheory.Triangulated.MapTriangle

/-!
# The `Tor` bifunctor of a derived tensor product

Let `C` be an abelian monoidal category whose unbounded derived category carries the derived tensor
product `X ⊗ᴸ Y` computed from K-flat resolutions. For objects `X` and `Y` of `C`, viewed as
complexes concentrated in degree `0`, put `Tor_n(X, Y) = H⁻ⁿ(X ⊗ᴸ Y)`. This defines a bifunctor
`TauCeti.derivedTor C n : C ⥤ C ⥤ C`. No projective objects are needed, so the definition applies to
sheaves of modules, where Mathlib's `CategoryTheory.Tor`, a left derived functor computed from
projective resolutions, is not available.

The derived tensor product is triangulated in each variable, so a short exact sequence in either
variable gives a long exact sequence of `Tor` objects.

## Main declarations

* `TauCeti.derivedTor`: the bifunctor `(X, Y) ↦ Tor_n(X, Y)`.
* `TauCeti.derivedTorBraiding`: the symmetry `Tor_n(X, Y) ≅ Tor_n(Y, X)`.
* `TauCeti.isZero_derivedTor_succ_of_flat_left`, `TauCeti.isZero_derivedTor_succ_of_flat_right`:
  the positive `Tor` objects vanish as soon as one of the two objects is flat.
* `CategoryTheory.ShortComplex.ShortExact.derivedTorδ₁`,
  `CategoryTheory.ShortComplex.ShortExact.derivedTorδ₂`: the connecting morphisms in each variable,
  with their naturality and the exactness of the long exact sequences. The symmetry exchanges them
  (`CategoryTheory.ShortComplex.ShortExact.derivedTorBraiding_hom_comp_derivedTorδ₁`).

## References

* [Stacks Project, Section 20.26](https://stacks.math.columbia.edu/tag/06Y7), in particular
  [Definition 20.26.15](https://stacks.math.columbia.edu/tag/08BP) for sheaves of modules on a
  ringed space.
-/

public section

noncomputable section

universe w

open CategoryTheory Functor Limits Pretriangulated DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

namespace TauCeti

variable (C) in
/-- The bifunctor `(X, Y) ↦ Tor_n(X, Y) = H⁻ⁿ(X ⊗ᴸ Y)`, where the objects `X` and `Y` are viewed as
complexes concentrated in degree `0`. -/
@[expose] def derivedTor (n : ℕ) : C ⥤ C ⥤ C :=
  (((whiskeringLeft₂ _).obj (singleFunctor C 0)).obj (singleFunctor C 0)).obj (derivedTensor C) ⋙
    (whiskeringRight _ _ _).obj (homologyFunctor C (-n))

lemma derivedTor_obj_obj (n : ℕ) (X Y : C) :
    ((derivedTor C n).obj X).obj Y = (homologyFunctor C (-n)).obj
      (((derivedTensor C).obj ((singleFunctor C 0).obj X)).obj ((singleFunctor C 0).obj Y)) :=
  rfl

lemma derivedTor_obj_map (n : ℕ) (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    ((derivedTor C n).obj X).map g = (homologyFunctor C (-n)).map
      (((derivedTensor C).obj ((singleFunctor C 0).obj X)).map ((singleFunctor C 0).map g)) :=
  rfl

lemma derivedTor_map_app (n : ℕ) {X X' : C} (f : X ⟶ X') (Y : C) :
    ((derivedTor C n).map f).app Y = (homologyFunctor C (-n)).map
      (((derivedTensor C).map ((singleFunctor C 0).map f)).app ((singleFunctor C 0).obj Y)) :=
  rfl

instance additive_derivedTor_obj (n : ℕ) (X : C) : ((derivedTor C n).obj X).Additive :=
  inferInstanceAs (singleFunctor C 0 ⋙ (derivedTensor C).obj ((singleFunctor C 0).obj X) ⋙
    homologyFunctor C (-n)).Additive

instance additive_derivedTor_flip_obj (n : ℕ) (Y : C) : ((derivedTor C n).flip.obj Y).Additive :=
  inferInstanceAs (singleFunctor C 0 ⋙ (derivedTensor C).flip.obj ((singleFunctor C 0).obj Y) ⋙
    homologyFunctor C (-n)).Additive

variable (C) in
/-- The symmetry `Tor_n(X, Y) ≅ Tor_n(Y, X)`, induced by the braiding of the derived tensor
product. -/
def derivedTorBraiding (n : ℕ) : derivedTor C n ≅ (derivedTor C n).flip :=
  isoWhiskerRight (((whiskeringLeft₂ _).obj (singleFunctor C 0)).obj (singleFunctor C 0) |>.mapIso
    (derivedTensorBraiding C)) ((whiskeringRight _ _ _).obj (homologyFunctor C (-n)))

@[simp]
lemma derivedTorBraiding_hom_app_app (n : ℕ) (X Y : C) :
    ((derivedTorBraiding C n).hom.app X).app Y = (homologyFunctor C (-n)).map
      (((derivedTensorBraiding C).hom.app ((singleFunctor C 0).obj X)).app
        ((singleFunctor C 0).obj Y)) :=
  (rfl)

@[simp]
lemma derivedTorBraiding_inv_app_app (n : ℕ) (X Y : C) :
    ((derivedTorBraiding C n).inv.app X).app Y = (homologyFunctor C (-n)).map
      (((derivedTensorBraiding C).inv.app ((singleFunctor C 0).obj X)).app
        ((singleFunctor C 0).obj Y)) :=
  (rfl)

/-- `Tor_{n+1}(X, Y)` vanishes when `X` is flat. -/
lemma isZero_derivedTor_succ_of_flat_left (X Y : C)
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft X)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft X)] (n : ℕ) :
    IsZero (((derivedTor C (n + 1)).obj X).obj Y) :=
  torAmplitude_iff.1 (torAmplitude_singleFunctor_obj_of_flat X 0) Y _ (.inl (by lia))

/-- `Tor_{n+1}(X, Y)` vanishes when `Y` is flat. -/
lemma isZero_derivedTor_succ_of_flat_right (X Y : C)
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft Y)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft Y)] (n : ℕ) :
    IsZero (((derivedTor C (n + 1)).obj X).obj Y) :=
  (isZero_derivedTor_succ_of_flat_left Y X n).of_iso
    (((derivedTorBraiding C (n + 1)).app X).app Y)

end TauCeti

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti


variable {S : ShortComplex C} (hS : S.ShortExact)

private lemma flip_obj_mapTriangle_distinguished (Y : C) :
    ((derivedTensor C).flip.obj ((singleFunctor C 0).obj Y)).mapTriangle.obj hS.singleTriangle ∈
      distTriang _ :=
  Functor.map_distinguished _ _ hS.singleTriangle_distinguished

private lemma obj_mapTriangle_distinguished (X : C) :
    ((derivedTensor C).obj ((singleFunctor C 0).obj X)).mapTriangle.obj hS.singleTriangle ∈
      distTriang _ :=
  Functor.map_distinguished _ _ hS.singleTriangle_distinguished

/-- The connecting morphism `Tor_{n+1}(S.X₃, Y) ⟶ Tor_n(S.X₁, Y)` of a short exact sequence `S` in
the first variable. -/
def derivedTorδ₁ (Y : C) (n : ℕ) :
    ((derivedTor C (n + 1)).obj S.X₃).obj Y ⟶ ((derivedTor C n).obj S.X₁).obj Y :=
  HomologySequence.δ (((derivedTensor C).flip.obj ((singleFunctor C 0).obj Y)).mapTriangle.obj
    hS.singleTriangle) _ _ (by lia)

/-- The connecting morphism `Tor_{n+1}(X, S.X₃) ⟶ Tor_n(X, S.X₁)` of a short exact sequence `S` in
the second variable. -/
def derivedTorδ₂ (X : C) (n : ℕ) :
    ((derivedTor C (n + 1)).obj X).obj S.X₃ ⟶ ((derivedTor C n).obj X).obj S.X₁ :=
  HomologySequence.δ (((derivedTensor C).obj ((singleFunctor C 0).obj X)).mapTriangle.obj
    hS.singleTriangle) _ _ (by lia)

lemma derivedTorδ₁_def (Y : C) (n : ℕ) :
    derivedTorδ₁ hS Y n = HomologySequence.δ (((derivedTensor C).flip.obj
      ((singleFunctor C 0).obj Y)).mapTriangle.obj hS.singleTriangle) _ _ (by lia) :=
  (rfl)

lemma derivedTorδ₂_def (X : C) (n : ℕ) :
    derivedTorδ₂ hS X n = HomologySequence.δ (((derivedTensor C).obj
      ((singleFunctor C 0).obj X)).mapTriangle.obj hS.singleTriangle) _ _ (by lia) :=
  (rfl)

include hS in
/-- Exactness of `Tor_n(S.X₁, Y) ⟶ Tor_n(S.X₂, Y) ⟶ Tor_n(S.X₃, Y)`. -/
lemma exact_map_derivedTor_flip_obj (Y : C) (n : ℕ) :
    (S.map ((derivedTor C n).flip.obj Y)).Exact :=
  HomologySequence.exact₂ _ (flip_obj_mapTriangle_distinguished hS Y) _

@[reassoc (attr := simp)]
lemma derivedTor_map_g_comp_derivedTorδ₁ (Y : C) (n : ℕ) :
    ((derivedTor C (n + 1)).map S.g).app Y ≫ derivedTorδ₁ hS Y n = 0 :=
  HomologySequence.comp_δ _ (flip_obj_mapTriangle_distinguished hS Y) _ _ (by lia)

@[reassoc (attr := simp)]
lemma derivedTorδ₁_comp_map_f (Y : C) (n : ℕ) :
    derivedTorδ₁ hS Y n ≫ ((derivedTor C n).map S.f).app Y = 0 :=
  HomologySequence.δ_comp _ (flip_obj_mapTriangle_distinguished hS Y) _ _ (by lia)

/-- Exactness of `Tor_{n+1}(S.X₂, Y) ⟶ Tor_{n+1}(S.X₃, Y) ⟶ Tor_n(S.X₁, Y)`. -/
lemma exact_derivedTor_map_g_derivedTorδ₁ (Y : C) (n : ℕ) :
    (ShortComplex.mk _ _ (derivedTor_map_g_comp_derivedTorδ₁ hS Y n)).Exact :=
  HomologySequence.exact₃ _ (flip_obj_mapTriangle_distinguished hS Y) _ _ (by lia)

/-- Exactness of `Tor_{n+1}(S.X₃, Y) ⟶ Tor_n(S.X₁, Y) ⟶ Tor_n(S.X₂, Y)`. -/
lemma exact_derivedTorδ₁_map_f (Y : C) (n : ℕ) :
    (ShortComplex.mk _ _ (derivedTorδ₁_comp_map_f hS Y n)).Exact :=
  HomologySequence.exact₁ _ (flip_obj_mapTriangle_distinguished hS Y) _ _ (by lia)

include hS in
/-- Exactness of `Tor_n(X, S.X₁) ⟶ Tor_n(X, S.X₂) ⟶ Tor_n(X, S.X₃)`. -/
lemma exact_map_derivedTor_obj (X : C) (n : ℕ) : (S.map ((derivedTor C n).obj X)).Exact :=
  HomologySequence.exact₂ _ (obj_mapTriangle_distinguished hS X) _

@[reassoc (attr := simp)]
lemma derivedTor_map_g_comp_derivedTorδ₂ (X : C) (n : ℕ) :
    ((derivedTor C (n + 1)).obj X).map S.g ≫ derivedTorδ₂ hS X n = 0 :=
  HomologySequence.comp_δ _ (obj_mapTriangle_distinguished hS X) _ _ (by lia)

@[reassoc (attr := simp)]
lemma derivedTorδ₂_comp_map_f (X : C) (n : ℕ) :
    derivedTorδ₂ hS X n ≫ ((derivedTor C n).obj X).map S.f = 0 :=
  HomologySequence.δ_comp _ (obj_mapTriangle_distinguished hS X) _ _ (by lia)

/-- Exactness of `Tor_{n+1}(X, S.X₂) ⟶ Tor_{n+1}(X, S.X₃) ⟶ Tor_n(X, S.X₁)`. -/
lemma exact_derivedTor_map_g_derivedTorδ₂ (X : C) (n : ℕ) :
    (ShortComplex.mk _ _ (derivedTor_map_g_comp_derivedTorδ₂ hS X n)).Exact :=
  HomologySequence.exact₃ _ (obj_mapTriangle_distinguished hS X) _ _ (by lia)

/-- Exactness of `Tor_{n+1}(X, S.X₃) ⟶ Tor_n(X, S.X₁) ⟶ Tor_n(X, S.X₂)`. -/
lemma exact_derivedTorδ₂_map_f (X : C) (n : ℕ) :
    (ShortComplex.mk _ _ (derivedTorδ₂_comp_map_f hS X n)).Exact :=
  HomologySequence.exact₁ _ (obj_mapTriangle_distinguished hS X) _ _ (by lia)

/-- Dimension shifting in the first variable: `Tor_{n+1}(S.X₃, Y) ⟶ Tor_n(S.X₁, Y)` is a
monomorphism if `S.X₂` is flat. -/
instance mono_derivedTorδ₁ [PreservesFiniteLimits (MonoidalCategory.tensorLeft S.X₂)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft S.X₂)] (Y : C) (n : ℕ) :
    Mono (derivedTorδ₁ hS Y n) :=
  (exact_derivedTor_map_g_derivedTorδ₁ hS Y n).mono_g
    ((isZero_derivedTor_succ_of_flat_left S.X₂ Y n).eq_of_src _ _)

/-- Dimension shifting in the second variable: `Tor_{n+1}(X, S.X₃) ⟶ Tor_n(X, S.X₁)` is a
monomorphism if `S.X₂` is flat. -/
instance mono_derivedTorδ₂ [PreservesFiniteLimits (MonoidalCategory.tensorLeft S.X₂)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft S.X₂)] (X : C) (n : ℕ) :
    Mono (derivedTorδ₂ hS X n) :=
  (exact_derivedTor_map_g_derivedTorδ₂ hS X n).mono_g
    ((isZero_derivedTor_succ_of_flat_right X S.X₂ n).eq_of_src _ _)

include hS in
/-- A property of objects closed under kernels holds for `Tor_{n+1}(S.X₃, Y)` if it holds for
`Tor_n(S.X₁, Y)` and `Tor_n(S.X₂, Y)` and `S.X₂` is flat. -/
lemma prop_derivedTor_succ_left (W : ObjectProperty C) [W.IsClosedUnderKernels]
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft S.X₂)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft S.X₂)] (Y : C) (n : ℕ)
    (h₁ : W (((derivedTor C n).obj S.X₁).obj Y)) (h₂ : W (((derivedTor C n).obj S.X₂).obj Y)) :
    W (((derivedTor C (n + 1)).obj S.X₃).obj Y) :=
  W.prop_of_isLimit_kernelFork (exact_derivedTorδ₁_map_f hS Y n).fIsKernel h₁ h₂

include hS in
/-- A property of objects closed under kernels holds for `Tor_{n+1}(X, S.X₃)` if it holds for
`Tor_n(X, S.X₁)` and `Tor_n(X, S.X₂)` and `S.X₂` is flat. -/
lemma prop_derivedTor_succ_right (W : ObjectProperty C) [W.IsClosedUnderKernels]
    [PreservesFiniteLimits (MonoidalCategory.tensorLeft S.X₂)]
    [PreservesFiniteColimits (MonoidalCategory.tensorLeft S.X₂)] (X : C) (n : ℕ)
    (h₁ : W (((derivedTor C n).obj X).obj S.X₁)) (h₂ : W (((derivedTor C n).obj X).obj S.X₂)) :
    W (((derivedTor C (n + 1)).obj X).obj S.X₃) :=
  W.prop_of_isLimit_kernelFork (exact_derivedTorδ₂_map_f hS X n).fIsKernel h₁ h₂

variable {S' : ShortComplex C} (hS' : S'.ShortExact)

/-- The connecting morphism in the first variable is natural in the short exact sequence. -/
@[reassoc]
lemma derivedTorδ₁_naturality (φ : S ⟶ S') (Y : C) (n : ℕ) :
    ((derivedTor C (n + 1)).map φ.τ₃).app Y ≫ derivedTorδ₁ hS' Y n =
      derivedTorδ₁ hS Y n ≫ ((derivedTor C n).map φ.τ₁).app Y :=
  (DerivedCategory.homologyFunctor C 0).homologySequenceδ_naturality
    (((derivedTensor C).flip.obj ((singleFunctor C 0).obj Y)).mapTriangle.map
      (ShortComplex.ShortExact.singleTriangle.map hS hS' φ)) _ _ (by lia)

/-- The connecting morphism in the second variable is natural in the short exact sequence. -/
@[reassoc]
lemma derivedTorδ₂_naturality (X : C) (φ : S ⟶ S') (n : ℕ) :
    ((derivedTor C (n + 1)).obj X).map φ.τ₃ ≫ derivedTorδ₂ hS' X n =
      derivedTorδ₂ hS X n ≫ ((derivedTor C n).obj X).map φ.τ₁ :=
  (DerivedCategory.homologyFunctor C 0).homologySequenceδ_naturality
    (((derivedTensor C).obj ((singleFunctor C 0).obj X)).mapTriangle.map
      (ShortComplex.ShortExact.singleTriangle.map hS hS' φ)) _ _ (by lia)

/-- The connecting morphism in the second variable is natural in the first variable. -/
@[reassoc]
lemma derivedTorδ₂_naturality_left {X X' : C} (f : X ⟶ X') (n : ℕ) :
    ((derivedTor C (n + 1)).map f).app S.X₃ ≫ derivedTorδ₂ hS X' n =
      derivedTorδ₂ hS X n ≫ ((derivedTor C n).map f).app S.X₁ :=
  (DerivedCategory.homologyFunctor C 0).homologySequenceδ_naturality
    ((NatTrans.mapTriangle ((derivedTensor C).map ((singleFunctor C 0).map f))).app
      hS.singleTriangle) _ _ (by lia)

/-- The connecting morphism in the first variable is natural in the second variable. -/
@[reassoc]
lemma derivedTorδ₁_naturality_right {Y Y' : C} (g : Y ⟶ Y') (n : ℕ) :
    ((derivedTor C (n + 1)).obj S.X₃).map g ≫ derivedTorδ₁ hS Y' n =
      derivedTorδ₁ hS Y n ≫ ((derivedTor C n).obj S.X₁).map g :=
  (DerivedCategory.homologyFunctor C 0).homologySequenceδ_naturality
    ((NatTrans.mapTriangle ((derivedTensor C).flip.map ((singleFunctor C 0).map g))).app
      hS.singleTriangle) _ _ (by lia)

/-- The symmetry of `Tor` exchanges the connecting morphisms in the two variables. -/
@[reassoc]
lemma derivedTorBraiding_hom_comp_derivedTorδ₁ (X : C) (n : ℕ) :
    ((derivedTorBraiding C (n + 1)).hom.app X).app S.X₃ ≫ derivedTorδ₁ hS X n =
      derivedTorδ₂ hS X n ≫ ((derivedTorBraiding C n).hom.app X).app S.X₁ :=
  (DerivedCategory.homologyFunctor C 0).homologySequenceδ_naturality
    ((NatTrans.mapTriangle ((derivedTensorBraiding C).app ((singleFunctor C 0).obj X)).hom).app
      hS.singleTriangle) _ _ (by lia)

end CategoryTheory.ShortComplex.ShortExact
