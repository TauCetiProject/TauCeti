/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal.Descent
public import TauCeti.AlgebraicGeometry.Stack.Representable.EssImage
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.AlgebraicGeometry.Descent.QuasiFinite.Representable
import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj.Lift
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-!
# Descent of representable properties of stack morphisms

Let `g : Y' ⟶ Y` be a morphism of stacks in groupoids over schemes which is fppf-locally essentially
surjective: every object of `Y` lifts to `Y'` after pullback along the arrows of an fppf covering.
Let `f : X ⟶ Y` be a morphism whose base change `Y' ×_Y X ⟶ Y'` is fully faithful on fibres and has
a representable property `Q.presheaf`. Then `f` has `Q.presheaf`, when `Q` is a property of
morphisms of schemes which is local on the target, satisfies fppf descent, and implies being locally
of finite type, locally quasi-finite and separated.

Being fully faithful on fibres descends (`twoFiberProduct.isFiberwiseFullyFaithful_of_fst`). For a
fully faithful `f`, a base change `T ×_Y X` to a scheme `T` is a subsheaf of `h_T`. Its restriction
to the members of a covering of `T` over which `T ⟶ Y` lifts to `Y'` is a base change of
`Y' ×_Y X ⟶ Y'`. The result follows from fppf descent of `Q` and of the representability of sheaves.

For any morphism of scheme pseudofunctors that is representable by algebraic spaces, the module
also descends an étale-local property from fpqc covers of fppf-sheaf presentations of its
scheme-valued base changes. Representability is a separate hypothesis in this criterion.

## Main results

* `RepresentableProperty.of_fpqcTestCover`: descend `Spaces.EtaleLocal Q` from every fpqc test
  cover when `f` is representable by algebraic spaces.
* `AlgebraicGeometry.StackInGroupoids.twoFiberProduct.representableProperty_presheaf_of_fst`:
  the descent statement above.

## References

* [Stacks Project, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans
universe u

namespace CategoryTheory.Pseudofunctor.StrongTrans

open _root_.AlgebraicGeometry Bicategory Limits Opposite
open TauCeti.AlgebraicGeometry

variable {X Y : SchPseudofunctor.{u}}

/-- A morphism of pseudofunctors has property P after fpqc test covers if, for every scheme-valued
test object and every presentation of its pullback by an fppf sheaf, some fpqc cover of the test
scheme makes the induced morphism of presheaves satisfy P. Representability is a separate hypothesis
of `RepresentableProperty.of_fpqcTestCover`. -/
def HasRepresentablePropertyOnFpqcTestCover (f : X ⟶ Y)
    (P : MorphismProperty SchemePresheaf.{u}) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄
    (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y)
    ⦃F : Sheaf Scheme.fppfTopology.{u} (Type u)⦄
    (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} y f)
    (α : F ⟶ Scheme.fppfTopology.yoneda.obj T),
    (∀ S, (φ.app S).toFunctor.IsEquivalence) →
      φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} y f = StackInGroupoids.ofSheafMap α →
        ∃ (T' : Scheme.{u}) (q : T' ⟶ T), IsFpqcCover q ∧
          P (pullback.snd α.hom (yoneda.map q))

/-- The public characterization of `HasRepresentablePropertyOnFpqcTestCover`. -/
theorem hasRepresentablePropertyOnFpqcTestCover_iff (f : X ⟶ Y)
    (P : MorphismProperty SchemePresheaf.{u}) :
    f.HasRepresentablePropertyOnFpqcTestCover P ↔
      ∀ ⦃T : Scheme.{u}⦄
        (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y)
        ⦃F : Sheaf Scheme.fppfTopology.{u} (Type u)⦄
        (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶
          TauCeti.Stack.twoFiberProduct.{u + 1, u} y f)
        (α : F ⟶ Scheme.fppfTopology.yoneda.obj T),
        (∀ S, (φ.app S).toFunctor.IsEquivalence) →
          φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} y f = StackInGroupoids.ofSheafMap α →
            ∃ (T' : Scheme.{u}) (q : T' ⟶ T), IsFpqcCover q ∧
              P (pullback.snd α.hom (yoneda.map q)) :=
  Iff.rfl

end CategoryTheory.Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace RepresentableProperty

variable {X Y : SchPseudofunctor.{u}} {f : X ⟶ Y}

/-- Fpqc locality of a representable property. Let Q be étale local on the source and target,
stable under postcomposition with open immersions, and satisfy fpqc descent. If f is representable
by algebraic spaces and every fppf-sheaf presentation of every scheme-valued base change has
Spaces.EtaleLocal Q after some fpqc cover of its test scheme, then f has the representable property
Spaces.EtaleLocal Q.

For Q = Flat, the conclusion is `RepresentableProperty Spaces.FlatSpace f`, the Tau Ceti
stack-library form of the fpqc test-cover criterion in
GromovWitten/AlgebraicGeometry/Stacks/FlatDescent.lean at source revision
f27f369076556f42df6f09bb02cdd802fc0bfa2f. -/
theorem of_fpqcTestCover {Q : MorphismProperty Scheme.{u}}
    [Q.IsLocalAtSource Scheme.etalePrecoverage] [Q.IsLocalAtTarget Scheme.etalePrecoverage]
    [Q.RespectsRight @IsOpenImmersion]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (hrep : IsRepresentableBySpaces f)
    (hcover : f.HasRepresentablePropertyOnFpqcTestCover (Spaces.EtaleLocal Q)) :
    RepresentableProperty (Spaces.EtaleLocal Q) f := by
  rw [representableProperty_iff]
  refine ⟨hrep, fun T y F φ α hφ hα ↦ ?_⟩
  obtain ⟨T', q, hq, hflat⟩ := hcover y φ α hφ hα
  have hF : Spaces.IsAlgebraicSpace F.obj := by
    have hP : IsRepresentableBySpace (StackInGroupoids.ofSheaf F).toSchPseudofunctor :=
      (isRepresentableBySpace_iff_of_isEquivalence φ).2
        ((isRepresentableBySpaces_iff f).1 hrep y)
    rw [← isRepresentableBySpace_ofPresheaf_iff, ← StackInGroupoids.ofSheaf_toSchPseudofunctor]
    exact hP
  exact @Spaces.EtaleLocal.of_isPullback_yoneda_of_fpqc Q _ _ _ _ T T' q hq _ _ _ _ _
    (.of_hasPullback α.hom (yoneda.map q))
    hF.exists_etaleAtlas hflat

end RepresentableProperty

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct

open _root_.AlgebraicGeometry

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
morphisms of schemes which is local on the target, satisfies fppf descent, and implies being locally
of finite type, locally quasi-finite and separated. Let `g : Y' ⟶ Y` be fppf-locally essentially
surjective. If the projection `Y' ×_Y X ⟶ Y'` has the representable property `Q.presheaf` and is
fully faithful on fibres, then `f : X ⟶ Y` has `Q.presheaf`. -/
theorem representableProperty_presheaf_of_fst {Q : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget Q]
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
  obtain ⟨𝒰, hlift⟩ := exists_fppfCover_lift_obj g ((yonedaEquiv T Y).functor.obj y)
  refine presheaf_ι_of_isSheaf_of_fppfCover hQ _
    (isSheaf_essImage (isFiberwiseFullyFaithful_fst y f hf)) 𝒰 fun i ↦ ?_
  obtain ⟨t, ⟨e⟩⟩ := hlift i
  exact (preimage_essImage_fst (f := f) g y t (𝒰.f i) e).symm ▸
    (Hom.representableProperty_presheaf_iff_forall_essImage hff).1 h t

end TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct
