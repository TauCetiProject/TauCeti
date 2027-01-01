/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import TauCeti.CategoryTheory.Sites.ConstantSheaf

/-!
# The constant sheaf inside the sheaf of smooth functions

Let `M` be a manifold over a nontrivially normed field `𝕜`, for instance `ℝ` or `ℂ`, and `A` an
abelian Lie group over `𝕜`. Sending `a : A` to the constant function `a` on every open subset is a
morphism from the constant presheaf to the sheaf of smooth `A`-valued functions on `M`
(`TauCeti.smoothSheafAddCommGroup.constToSmooth`), so it extends to the constant sheaf
(`TauCeti.smoothSheafAddCommGroup.ofConstantSheaf`). The extension is a monomorphism, because
constants which agree as functions on a neighbourhood of a point are equal, and it is natural in
`A`.

## Main definitions

* `TauCeti.smoothSheafAddCommGroup.constToSmooth`: constants as smooth functions.
* `TauCeti.smoothSheafAddCommGroup.ofConstantSheaf`: the inclusion of the constant sheaf with
  value an abelian Lie group `A` into the sheaf of smooth `A`-valued functions.

## Main results

* `TauCeti.smoothSheafAddCommGroup.mono_ofConstantSheaf`: the inclusion is a monomorphism.
* `TauCeti.smoothSheafAddCommGroup.constantSheaf_map_comp_ofConstantSheaf`: the inclusion is
  natural in the coefficient group.
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

universe u

namespace TauCeti.smoothSheafAddCommGroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*}
  [TopologicalSpace HM] (IM : ModelWithCorners 𝕜 EM HM) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace HM M]
  (A : Type u) [AddCommGroup A] [TopologicalSpace A] [ChartedSpace H A] [LieAddGroup I ∞ A]

/-- The map from the constant presheaf with value `A` to the sheaf of smooth `A`-valued functions
on `M`, sending `a` to the constant function `a` on every open set. -/
def constToSmooth :
    (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of A) ⟶
      (smoothSheafAddCommGroup IM I M A).obj where
  app U := AddCommGrpCat.ofHom
    { toFun a := ContMDiffMap.const a
      map_zero' := rfl
      map_add' _ _ := rfl }
  naturality _ _ _ := by
    ext
    rfl

variable {IM I M A} in
/-- The component of `constToSmooth` over `U` sends `a` to the constant function `a` on `U`. -/
@[simp]
theorem constToSmooth_app_apply (U : (Opens (TopCat.of M))ᵒᵖ) (a : A) (x : U.unop) :
    @DFunLike.coe (no_index C^∞⟮IM, U.unop; I, A⟯) (no_index ↥U.unop) (fun _ ↦ A) _
        (no_index ((constToSmooth IM I M A).app U a)) x = a :=
  (rfl)

/-- The inclusion of the constant sheaf with value `A` into the sheaf of smooth `A`-valued
functions on `M`: the morphism from the sheafification of the constant presheaf induced by
`constToSmooth`, so that it sends the class of `a : A` to the constant function `a`
(`TauCeti.smoothSheafAddCommGroup.toSheafify_comp_ofConstantSheaf_hom`). -/
def ofConstantSheaf :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of A) ⟶ smoothSheafAddCommGroup IM I M A :=
  ⟨sheafifyLift _ (constToSmooth IM I M A) (smoothSheafAddCommGroup IM I M A).property⟩

/-- The inclusion of the constant sheaf sends the class of `a` to the constant function `a`. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_ofConstantSheaf_hom :
    toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((Functor.const _).obj (AddCommGrpCat.of A)) ≫ (ofConstantSheaf IM I M A).hom =
      constToSmooth IM I M A :=
  toSheafify_sheafifyLift _ _ _

/-- Constants with the same constant function on `U` are locally equal: they are equal as soon as
`U` has a point. -/
instance isLocallyInjective_constToSmooth :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (TopCat.of M))
      (constToSmooth IM I M A) where
  equalizerSieve_mem {U} (a b : A) h x hx := by
    have hab : a = b := by
      have h' := congrArg (fun f : C^∞⟮IM, U.unop; I, A⟯ ↦ f ⟨x, hx⟩) h
      simpa only [constToSmooth_app_apply] using h'
    subst hab
    exact ⟨U.unop, 𝟙 _, by simp [Presheaf.equalizerSieve_self_eq_top], hx⟩

/-- The inclusion of the constant sheaf into the sheaf of smooth functions is a monomorphism. -/
instance mono_ofConstantSheaf : Mono (ofConstantSheaf IM I M A) := by
  have : Sheaf.IsLocallyInjective (ofConstantSheaf IM I M A) :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac _ _
      (toSheafify_comp_ofConstantSheaf_hom IM I M A)
  exact Sheaf.mono_of_isLocallyInjective _

/-- On global sections, the inclusion of the constant sheaf sends the image of `a` under the unit
of the constant sheaf adjunction to the constant function `a` on `M`. -/
theorem ofConstantSheaf_hom_app_constantSheafAdj_unit_app (a : A) :
    (ofConstantSheaf IM I M A).hom.app (op ⊤)
        ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}
          isTerminalTop).unit.app (AddCommGrpCat.of A) a) =
      (ContMDiffMap.const a : C^∞⟮IM, (⊤ : Opens (TopCat.of M)); I, A⟯) := by
  rw [constantSheafAdj_unit_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    toSheafify_comp_ofConstantSheaf_hom]
  exact ContMDiffMap.ext fun x ↦ constToSmooth_app_apply _ a x

variable {A} {A' : Type u} [AddCommGroup A'] [TopologicalSpace A'] {H' : Type*}
  [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E H') [ChartedSpace H' A'] [LieAddGroup I' ∞ A']

/-- The inclusion of constant sheaves into smooth function sheaves is natural in the coefficient
group: for a smooth additive map `φ : A →+ A'`, applying `φ` to constants and then including
agrees with including and then composing with `φ`. -/
theorem constantSheaf_map_comp_ofConstantSheaf (φ : A →+ A') (hφ : ContMDiff I I' ∞ φ) :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{u}).map
        (AddCommGrpCat.ofHom φ) ≫ ofConstantSheaf IM I' M A' =
      ofConstantSheaf IM I M A ≫ smoothSheafAddCommGroup.compLeft IM I I' M A A' φ hφ := by
  refine constantSheaf_hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    toSheafify_comp_constantSheaf_map_hom_assoc, toSheafify_comp_ofConstantSheaf_hom,
    toSheafify_comp_ofConstantSheaf_hom_assoc]
  -- Both sides send `a` to the constant function `φ a`.
  ext
  rfl

end TauCeti.smoothSheafAddCommGroup
