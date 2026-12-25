/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Stack.Representable.EssImage
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.AlgebraicGeometry.Descent.QuasiFinite.Representable
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-!
# Fppf descent of representable properties of fully faithful morphisms

Let `g : Y' ⟶ Y` be a morphism of stacks in groupoids over schemes which is fppf-locally essentially
surjective: every object of `Y` lifts to `Y'` after pullback along the arrows of an fppf covering.
Let `f : X ⟶ Y` be a morphism whose base change `Y' ×_Y X ⟶ Y'` is fully faithful on fibres and has
a representable property `Q.presheaf`. Then `f` has `Q.presheaf`, when `Q` is a property of
morphisms of schemes which is stable under base change, local on the target, satisfies fppf descent,
and implies being locally of finite type, locally quasi-finite and separated.

Being fully faithful on fibres descends (`twoFiberProduct.isFiberwiseFullyFaithful_of_fst`). For a
fully faithful `f`, a base change `T ×_Y X` to a scheme `T` is a subsheaf of `h_T`. Its restriction
to the members of a covering of `T` over which `T ⟶ Y` lifts to `Y'` is a base change of
`Y' ×_Y X ⟶ Y'`. The result follows from fppf descent of `Q` and of the representability of sheaves.

## Main results

* `representableProperty_presheaf_of_fst`, in
  `TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct`: the descent statement above.

## References

* [Stacks Project, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct

open _root_.AlgebraicGeometry

universe u

variable {X Y Y' : StackInGroupoids.{u}} (g : Hom Y' Y) {f : Hom X Y}

/-- Let `y : h_T ⟶ Y` and `t : h_U ⟶ Y'` be such that the pullback of `y` along `v : U ⟶ T` is
isomorphic to `g t`. The base change of `f` along `y`, restricted to `U`, is then the base change
along `t` of the projection `Y' ×_Y X ⟶ Y'`, as a subsheaf of `h_U`. -/
private lemma preimage_essImage_fst {T U : Scheme.{u}} (y : Hom (ofScheme T) Y)
    (t : Hom (ofScheme U) Y') (v : U ⟶ T)
    (e : (g.app (.mk (op U))).toFunctor.obj ((yonedaEquiv U Y').functor.obj t) ≅
      (Y.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj ((yonedaEquiv T Y).functor.obj y)) :
    (Pseudofunctor.StrongTrans.essImage.{u + 1, u}
      (Stack.twoFiberProduct.fst.{u + 1, u} y f)).preimage (yoneda.map v) =
      Pseudofunctor.StrongTrans.essImage.{u + 1, u} (Stack.twoFiberProduct.fst.{u + 1, u} t
        (Stack.twoFiberProduct.fst.{u + 1, u} g f)) := by
  ext ⟨V⟩ s
  -- By the unit of the 2-Yoneda equivalence, the value of `y` at `s ≫ v` is the pullback along
  -- `s ≫ v` of its value at `𝟙 T`, and similarly for `t` at `s`.
  let a := (Cat.Hom.toNatIso (Pseudofunctor.yonedaUnitApp.{u + 1} Y.toSchPseudofunctor T y
    (.mk (op V)))).app ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op V)).symm (s ≫ v))
  let b := (Cat.Hom.toNatIso (Pseudofunctor.yonedaUnitApp.{u + 1} Y'.toSchPseudofunctor U t
    (.mk (op V)))).app ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op V)).symm s)
  -- The stacks of `T` and `U` are by definition the discrete pseudofunctors of the presheaves
  -- `h_T` and `h_U`, to which the description of the essential image applies.
  refine (Pseudofunctor.StrongTrans.mem_essImage_twoFiberProduct_fst_iff.{u + 1, u}
    (E := yoneda.obj T) y f (s ≫ v)).trans (Iff.trans ?_
      ((Pseudofunctor.StrongTrans.mem_essImage_twoFiberProduct_fst_iff.{u + 1, u}
        (E := yoneda.obj U) t (Stack.twoFiberProduct.fst.{u + 1, u} g f) s).trans
          Stack.twoFiberProduct.essImage_fst_app_iff.{u + 1, u}).symm)
  refine (f.app (.mk (op V))).toFunctor.essImage.prop_iff_of_iso ?_
  exact a ≪≫ (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp v.op.toLoc s.op.toLoc)).app _ ≪≫
    (Y.toSchPseudofunctor.map s.op.toLoc).toFunctor.mapIso e.symm ≪≫
      (g.naturalityObjIso s.op.toLoc _).symm ≪≫ (g.app _).toFunctor.mapIso b.symm

/-- **Descent of representable properties of fully faithful morphisms.** Let `Q` be a property of
morphisms of schemes which is stable under base change, local on the target, satisfies fppf descent,
and implies being locally of finite type, locally quasi-finite and separated. Let `g : Y' ⟶ Y`
be fppf-locally essentially surjective. If the projection `Y' ×_Y X ⟶ Y'` has the representable
property `Q.presheaf` and is fully faithful on fibres, then `f : X ⟶ Y` has `Q.presheaf`. -/
theorem representableProperty_presheaf_of_fst {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hQ : Q ≤ (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated :
      MorphismProperty Scheme.{u}))
    [g.IsLocallyEssSurj Scheme.fppfTopology]
    (hff : Hom.IsFiberwiseFullyFaithful (X := twoFiberProduct g f)
      (Stack.twoFiberProduct.fst.{u + 1, u} g f))
    (h : RepresentableProperty Q.presheaf (Stack.twoFiberProduct.fst.{u + 1, u} g f)) :
    RepresentableProperty Q.presheaf f := by
  have hf := isFiberwiseFullyFaithful_of_fst g hff
  refine (Hom.representableProperty_presheaf_iff_forall_essImage hf).2 fun T y ↦ ?_
  -- Over the members of an fppf covering `𝒰` of `T`, the morphism `y` lifts to `Y'`.
  obtain ⟨R, hR, hlift⟩ := Pseudofunctor.StrongTrans.IsLocallyEssSurj.exists_covering_lift
    (η := g) (J := Scheme.fppfTopology)
    ((yonedaEquiv T Y).functor.obj y)
  -- Instance search does not find the stability properties of `P`, so they are supplied by name.
  let P : MorphismProperty Scheme.{u} := @Flat ⊓ @LocallyOfFinitePresentation
  have : P.IsStableUnderBaseChange := .inf
  have : P.IsMultiplicative := .inf
  obtain ⟨(𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T), hle⟩ :=
    Scheme.exists_cover_of_mem_grothendieckTopology (P := P) hR
  refine presheaf_ι_of_isSheaf_of_fppfCover hQ _
    (isSheaf_essImage (isFiberwiseFullyFaithful_fst y f hf)) 𝒰 fun i ↦ ?_
  obtain ⟨z, ⟨e⟩⟩ := hlift (𝒰.f i) (hle _ _ ⟨_⟩)
  let t : Hom (ofScheme (𝒰.X i)) Y' := (yonedaEquiv (𝒰.X i) Y').inverse.obj z
  have ht := (Hom.representableProperty_presheaf_iff_forall_essImage hff).1 h t
  exact (preimage_essImage_fst (f := f) g y t (𝒰.f i) ((g.app _).toFunctor.mapIso
    ((yonedaEquiv (𝒰.X i) Y').counitIso.app z) ≪≫ e)).symm ▸ ht

end TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct
