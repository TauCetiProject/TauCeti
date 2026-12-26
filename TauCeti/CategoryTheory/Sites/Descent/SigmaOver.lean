/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import TauCeti.CategoryTheory.Sites.Descent.Over
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
public import TauCeti.CategoryTheory.Sites.IsSheafFor
public import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# The extension of a stack on a slice is a stack

Let `F` be a pseudofunctor on `LocallyDiscrete (Over S)ᵒᵖ` and let `sigmaOver F` be its extension
to `C` (`CategoryTheory.Pseudofunctor.sigmaOver`), whose fibre over `U` consists of a morphism
`a : U ⟶ S` and an object of `F` over `Over.mk a`. For a Grothendieck topology `J` on `C` for which
`yoneda.obj S` is a sheaf, if `F` is a prestack (resp. a stack) for the induced topology
`J.over S`, then `sigmaOver F` is a prestack (resp. a stack) for `J`
(`CategoryTheory.Pseudofunctor.isPrestack_sigmaOver`,
`CategoryTheory.Pseudofunctor.isStack_sigmaOver`).

The proof works with a family `f i : X i ⟶ U` that generates a covering sieve. The morphisms to
`S` of a descent datum for `sigmaOver F` agree on the overlaps, so they glue to a morphism
`a : U ⟶ S`, since `yoneda.obj S` is a sheaf. Over the morphism `a`, descent data for
`sigmaOver F` along `f` are descent data for `F` along the lifts `Over.mk (f i ≫ a) ⟶ Over.mk a`
of the `f i`: the inclusions `sigmaOver.ι` form the strong transformation
`sigmaOver.ιStrongTrans` from `F` to the restriction of `sigmaOver F` to `Over S`, with fully
faithful components, and `Pseudofunctor.DescentData.overEquivalence` compares the descent data
for the restriction with those for `sigmaOver F`. No new descent argument is needed: the
statement follows from the descent for `F`.

The projection `(a, x) ↦ a` is a strong transformation from `sigmaOver F` to the discrete
pseudofunctor of the presheaf represented by `S` (`CategoryTheory.Pseudofunctor.sigmaOver.fst`).
-/

public section

universe t v' u' v u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory sigmaOver

variable {C : Type u} [Category.{v} C] {S : C}
  (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'})

namespace sigmaOver

section Projection

open scoped StrongTrans

variable (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, u'})

/-- The projection from `sigmaOver F` to the discrete pseudofunctor of the presheaf represented by
`S`: over `T`, it sends a pair of a morphism `a : T ⟶ S` and an object of `F` over `Over.mk a` to
`a`. -/
noncomputable def fst : sigmaOver F ⟶ ofPresheaf.{u'} (yoneda.obj S) :=
  ofPresheaf.strongTransMk (fun _ x ↦ Obj.base x) (fun φ ↦ Hom.base_eq φ) fun _ _ ↦ rfl

/-- The projection sends `(a, x)` to `a`. -/
@[simp]
lemma objEquiv_fst_app_toFunctor_obj {T : Cᵒᵖ} (x : (sigmaOver F).obj (.mk T)) :
    ofPresheaf.objEquiv (P := yoneda.obj S) T (((fst F).app (.mk T)).toFunctor.obj x) =
      Obj.base x :=
  (rfl)

end Projection

variable {I : Type t} {U : C} {X : I → C} (f : ∀ i, X i ⟶ U)

/-- The lift of a family `f i : X i ⟶ U` to `Over S` along `a : U ⟶ S`: the morphisms
`Over.mk (f i ≫ a) ⟶ Over.mk a` with underlying morphisms `f i`. -/
abbrev overFamily (a : U ⟶ S) (i : I) : Over.mk (f i ≫ a) ⟶ Over.mk a :=
  lift (f i) a

/-- Over a morphism `a : U ⟶ S`, the descent functor of `sigmaOver F` along `f` is the descent
functor of `F` along the lifted family `sigmaOver.overFamily f a`, followed by the image under
the inclusions `sigmaOver.ι` and the comparison of descent data for the restriction of
`sigmaOver F` to `Over S` with those for `sigmaOver F`. -/
noncomputable def ιCompToDescentDataIso (a : U ⟶ S) :
    ι F a ⋙ (sigmaOver F).toDescentData f ≅
      F.toDescentData (overFamily f a) ⋙ (ιStrongTrans F).mapDescentData (overFamily f a) ⋙
        (DescentData.overEquivalence (sigmaOver F) (overFamily f a)).functor :=
  Functor.isoWhiskerLeft (ι F a)
      (DescentData.toDescentDataCompOverFunctorIso (sigmaOver F) (overFamily f a)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((ιStrongTrans F).toDescentDataCompMapDescentDataIso (overFamily f a)).symm _ ≪≫
    Functor.associator _ _ _

variable {J : GrothendieckTopology C}

/-- The lifted family `sigmaOver.overFamily f a` generates a covering sieve for `J.over S` if `f`
generates a covering sieve for `J`. -/
lemma ofArrows_overFamily_mem (a : U ⟶ S) (hf : Sieve.ofArrows X f ∈ J U) :
    Sieve.ofArrows _ (overFamily f a) ∈ J.over S (Over.mk a) :=
  (J.ofArrows_mem_over_iff _ _).2 hf

variable [F.IsPrestack (J.over S)]

/-- Over a morphism `a : U ⟶ S`, the descent functor of `sigmaOver F` along a covering family is
fully faithful on the objects over `a`. -/
noncomputable def fullyFaithfulιCompToDescentData (a : U ⟶ S) (hf : Sieve.ofArrows X f ∈ J U) :
    (ι F a ⋙ (sigmaOver F).toDescentData f).FullyFaithful :=
  (((F.fullyFaithfulToDescentData _ (ofArrows_overFamily_mem f a hf)).comp
      ((ιStrongTrans F).fullyFaithfulMapDescentData _ fun Y ↦ fullyFaithfulι F Y.hom)).comp
    (DescentData.overEquivalence (sigmaOver F) (overFamily f a)).fullyFaithfulFunctor).ofIso
    (ιCompToDescentDataIso F f a).symm

/-- The descent functor of `sigmaOver F` along a covering family is fully faithful. -/
noncomputable def fullyFaithfulToDescentData (hS : Presieve.IsSheaf J (yoneda.obj S))
    (hf : Sieve.ofArrows X f ∈ J U) : ((sigmaOver F).toDescentData f).FullyFaithful :=
  have : ((sigmaOver F).toDescentData f).Faithful := ⟨fun {P Q} φ ψ h ↦ by
    obtain ⟨a, x⟩ := P
    obtain ⟨b, y⟩ := Q
    obtain rfl : a = b := Hom.base_eq φ
    rw [← (fullyFaithfulι F a).map_preimage φ, ← (fullyFaithfulι F a).map_preimage ψ] at h ⊢
    exact congrArg (ι F a).map ((fullyFaithfulιCompToDescentData F f a hf).map_injective h)⟩
  have : ((sigmaOver F).toDescentData f).Full := ⟨fun {P Q} m ↦ by
    obtain ⟨a, x⟩ := P
    obtain ⟨b, y⟩ := Q
    obtain rfl : a = b := hS.hom_ext_ofArrows f hf fun i ↦ Hom.base_eq (m.hom i)
    exact ⟨_, (fullyFaithfulιCompToDescentData F f a hf).map_preimage m⟩⟩
  .ofFullyFaithful _

end sigmaOver

variable {J : GrothendieckTopology C}

/-- **The extension of a prestack on a slice is a prestack.** If `F` is a prestack for the
topology `J.over S` on `Over S` and `yoneda.obj S` is a sheaf for `J`, then `sigmaOver F` is a
prestack for `J`. -/
theorem isPrestack_sigmaOver [F.IsPrestack (J.over S)] (hS : Presieve.IsSheaf J (yoneda.obj S)) :
    (sigmaOver F).IsPrestack J :=
  .of_isPrestackFor fun _ R hR ↦ by
    rw [isPrestackFor_iff]
    exact ⟨sigmaOver.fullyFaithfulToDescentData F _ hS (by rwa [Sieve.ofArrows_category])⟩

namespace sigmaOver

variable {I : Type t} {U : C} {X : I → C} (f : ∀ i, X i ⟶ U) [F.IsStack (J.over S)]

/-- Every descent datum for `sigmaOver F` along a covering family is effective. -/
lemma essSurj_toDescentData (hS : Presieve.IsSheaf J (yoneda.obj S))
    (hf : Sieve.ofArrows X f ∈ J U) : ((sigmaOver F).toDescentData f).EssSurj where
  mem_essImage D := by
    -- The morphisms to `S` glue to `a : U ⟶ S`.
    obtain ⟨a, ha⟩ := hS.exists_ofArrows_comp_eq f hf (fun i ↦ (D.obj i).base)
      fun i j Z g₁ g₂ h ↦ Hom.base_eq (D.hom (g₁ ≫ f i) g₁ g₂ rfl h.symm)
    -- Over `a`, the descent datum `D` comes from a descent datum for `F`, which is effective.
    let e := DescentData.overEquivalence (sigmaOver F) (overFamily f a)
    let D' := (ιStrongTrans F).liftDescentData (overFamily f a)
      (fun Y ↦ fullyFaithfulι F Y.hom) (e.inverse.obj D)
      (M := fun i ↦ (pull F (vert (ha i))).obj (D.obj i).fiber)
      (fun i ↦ isoMk (ha i) (Iso.refl _))
    have := F.isEquivalence_toDescentData (overFamily f a) (ofArrows_overFamily_mem f a hf)
    exact ⟨(ι F a).obj ((F.toDescentData (overFamily f a)).objPreimage D'),
      ⟨(ιCompToDescentDataIso F f a).app _ ≪≫ e.functor.mapIso
        (((ιStrongTrans F).mapDescentData (overFamily f a)).mapIso
          ((F.toDescentData (overFamily f a)).objObjPreimageIso D') ≪≫
          (ιStrongTrans F).mapDescentDataLiftDescentDataIso _ _ _ _) ≪≫ e.counitIso.app D⟩⟩

/-- The descent functor of `sigmaOver F` along a covering family is an equivalence. -/
lemma isEquivalence_toDescentData (hS : Presieve.IsSheaf J (yoneda.obj S))
    (hf : Sieve.ofArrows X f ∈ J U) : ((sigmaOver F).toDescentData f).IsEquivalence :=
  have hff := fullyFaithfulToDescentData F f hS hf
  have := hff.full
  have := hff.faithful
  have := essSurj_toDescentData F f hS hf
  { }

end sigmaOver

/-- **The extension of a stack on a slice is a stack.** If `F` is a stack for the topology
`J.over S` on `Over S` and `yoneda.obj S` is a sheaf for `J`, then `sigmaOver F` is a stack for
`J`. -/
theorem isStack_sigmaOver [F.IsStack (J.over S)] (hS : Presieve.IsSheaf J (yoneda.obj S)) :
    (sigmaOver F).IsStack J :=
  .of_isStackFor fun _ R hR ↦ by
    rw [isStackFor_iff]
    exact sigmaOver.isEquivalence_toDescentData F _ hS (by rwa [Sieve.ofArrows_category])

end CategoryTheory.Pseudofunctor
