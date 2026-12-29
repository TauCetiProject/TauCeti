/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Homology.Ext.Map.Precomp
public import TauCeti.CategoryTheory.Preadditive.TorsionFree
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Linear
public import TauCeti.CategoryTheory.Sites.Monoidal
public import TauCeti.CategoryTheory.Sites.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Adjunction.Whiskering
import TauCeti.Algebra.Category.ModuleCat.Forget.Adjunction
import TauCeti.Algebra.Homology.Ext.VanishingClass
import TauCeti.CategoryTheory.Sites.TorsionFree

/-!
# Cohomology of a sheaf of modules and of its underlying abelian sheaf

Let `Λ` be a ring and `(C, J)` a site. For a sheaf of `Λ`-modules `F`, the group
`Extⁿ(Λ, F)` computed in sheaves of `Λ`-modules, where `Λ` is the constant sheaf, is the cohomology
`Hⁿ(F) = Extⁿ(ℤ, F)` of the underlying abelian sheaf (`CategoryTheory.Sheaf.H`). This file
constructs the comparison isomorphism. If `Λ` is commutative, the constant sheaf `Λ` is isomorphic
to the unit of the tensor product of sheaves of `Λ`-modules, and the comparison is also stated for
the unit, which is the form that cup products use.

The map forgets the module structures and composes with the morphism of abelian sheaves `ℤ ⟶ Λ`
given by `1 ∈ Λ`. In degree `0` it is bijective because both sides are the compatible families of
sections of `F` over all objects of the site. In higher degrees one shifts dimension along an
embedding of `F` in an injective sheaf of `Λ`-modules `I`. The underlying abelian sheaf of `I` need
not be injective, but it has no cohomology in positive degrees: for a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of torsion-free abelian sheaves, the maps `Λ ⊗ X₁(V) ⟶ Λ ⊗ X₂(V)` are
injective, so that every morphism `X₁ ⟶ I` extends to `X₂`, and this suffices by
`CategoryTheory.Abelian.Ext.subsingleton_of_forall_exists_extension`.

No condition is imposed on the site beyond the existence of sheafification and of enough injective
sheaves of modules; for the statements about the unit, sheafification is also assumed to be
compatible with tensor products. In particular it need not have a final object,
and it may be large, like the small étale site of a scheme.

For the relative cohomology along a morphism `U ⟶ V` of a small site,
`TauCeti.CategoryTheory.relativeExtToForget` is the analogous comparison.

## Main declarations

* `CategoryTheory.Sheaf.subsingleton_H_forget_of_injective`: the underlying abelian sheaf of an
  injective sheaf of `Λ`-modules has no cohomology in positive degrees.
* `CategoryTheory.Sheaf.constantIntToForget J Λ`: the morphism `ℤ ⟶ Λ` of abelian sheaves, to the
  constant sheaf `Λ`.
* `CategoryTheory.Sheaf.extConstantEquivH`: the isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` for the constant
  sheaf `Λ`.
* `CategoryTheory.Sheaf.intToForgetUnit J Λ`: the morphism `ℤ ⟶ Λ` to the unit of the tensor
  product.
* `CategoryTheory.Sheaf.intToForgetUnit_comp_bijective`: morphisms `Λ ⟶ F` correspond to morphisms
  from `ℤ` to the underlying abelian sheaf of `F`.
* `CategoryTheory.Sheaf.extUnitEquivH`: the isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` for the unit `Λ`.
* `CategoryTheory.Sheaf.extUnitEquivH_mk₀`: its value on classes of degree `0`.
* `CategoryTheory.Sheaf.extUnitEquivH_comp`: naturality in `Ext` classes between sheaves of
  `Λ`-modules.

## References

* The Stacks Project, [Tag 03FD](https://stacks.math.columbia.edu/tag/03FD) (Lemma 21.12.4).
-/

public section

noncomputable section

open CategoryTheory Limits Abelian MonoidalCategory Opposite

universe s t t' w v u

namespace CategoryTheory.Sheaf

section Vanishing

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of abelian sheaves with `X₃` torsion-free,
and let `I` be an injective sheaf of `Λ`-modules. Every morphism from `X₁` to the underlying abelian
sheaf of `I` extends to `X₂`. -/
private lemma exists_extension [HasSheafify J AddCommGrpCat.{w}] {Λ : Type w} [Ring Λ]
    [HasSheafify J (ModuleCat.{w} Λ)]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)
    (h : ObjectProperty.torsionFree _ S.X₃) (I : Sheaf J (ModuleCat.{w} Λ)) [Injective I]
    (φ : S.X₁ ⟶ (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj I) :
    ∃ ψ : S.X₂ ⟶ (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj I,
      S.f ≫ ψ = φ := by
  let U := forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}
  let L := (Functor.whiskeringRight Cᵒᵖ _ _).obj U.leftAdjoint
  let adj := (Adjunction.ofIsRightAdjoint U).whiskerRight Cᵒᵖ
  have : Injective ((sheafToPresheaf J (ModuleCat.{w} Λ)).obj I) :=
    Injective.injective_of_adjoint (sheafificationAdjunction J (ModuleCat.{w} Λ)) I
  have := hS.mono_f
  have (V : Cᵒᵖ) : Mono ((L.map S.f.hom).app V) := by
    let G := sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj V
    have : Mono (S.map G).f := inferInstanceAs (Mono (G.map S.f))
    exact ModuleCat.mono_leftAdjoint_forget₂_map Λ (S := S.map G)
      (hS.exact.map_of_mono_of_preservesKernel G hS.mono_f inferInstance) (h.map G)
  have : Mono (L.map S.f.hom) := NatTrans.mono_of_mono_app _
  refine ⟨⟨adj.homEquiv _ _ (Injective.factorThru ((adj.homEquiv _ _).symm φ.hom)
    (L.map S.f.hom))⟩, Sheaf.hom_ext ?_⟩
  refine (adj.homEquiv_naturality_left _ _).symm.trans ?_
  rw [Injective.comp_factorThru, Equiv.apply_symm_apply]

/-- **Vanishing.** The underlying abelian sheaf of an injective sheaf of `Λ`-modules has no
cohomology in positive degrees. More generally, `Extⁿ⁺¹(X, I) = 0` for every torsion-free abelian
sheaf `X`. -/
theorem subsingleton_ext_forget_of_injective [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{t'} (Sheaf J AddCommGrpCat.{w})] {Λ : Type w} [Ring Λ]
    [HasSheafify J (ModuleCat.{w} Λ)]
    {X : Sheaf J AddCommGrpCat.{w}} (hX : ObjectProperty.torsionFree _ X)
    (I : Sheaf J (ModuleCat.{w} Λ)) [Injective I] (n : ℕ) :
    Subsingleton (Ext.{t'} X
      ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj I) (n + 1)) :=
  Ext.subsingleton_of_forall_exists_extension (ObjectProperty.torsionFree _)
    exists_epi_torsionFree (fun hS _ h₃ φ ↦ exists_extension hS h₃ I φ) hX n

/-- The underlying abelian sheaf of an injective sheaf of `Λ`-modules has no cohomology in positive
degrees. -/
theorem subsingleton_H_forget_of_injective [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{t'} (Sheaf J AddCommGrpCat.{w})] {Λ : Type w} [Ring Λ]
    [HasSheafify J (ModuleCat.{w} Λ)]
    (I : Sheaf J (ModuleCat.{w} Λ)) [Injective I] (n : ℕ) :
    Subsingleton (H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj I)
      (n + 1)) :=
  subsingleton_ext_forget_of_injective torsionFree_constantSheaf_int I n

end Vanishing

section Constant

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (Λ : Type w) [Ring Λ]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify J (ModuleCat.{w} Λ)]

/-- The morphism of constant presheaves `ℤ ⟶ Λ` given by `1 ∈ Λ`. -/
private def constIntToForget : (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶
    (Functor.const Cᵒᵖ).obj (ModuleCat.of Λ Λ) ⋙ forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w} where
  app _ := AddCommGrpCat.ofHom (uliftZMultiplesHom Λ 1)

private lemma constIntToForget_app_apply (V : Cᵒᵖ) (m : ULift.{w} ℤ) :
    (constIntToForget Λ).app V m = (m.down : Λ) :=
  -- By definition of `uliftZMultiplesHom` the left side is `m.down • 1`.
  zsmul_one (R := Λ) m.down

/-- The morphism of abelian sheaves `ℤ ⟶ Λ` between constant sheaves which is given by `1 ∈ Λ`. The
target is the underlying abelian sheaf of the constant sheaf of `Λ`-modules `Λ`. -/
def constantIntToForget : (constantSheaf J AddCommGrpCat.{w}).obj (.of (ULift.{w} ℤ)) ⟶
    (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
      ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) :=
  ⟨sheafifyLift J (constIntToForget Λ ≫ Functor.whiskerRight (toSheafify J _) _)
    (ObjectProperty.FullSubcategory.property _)⟩

/-- The morphism `ℤ ⟶ Λ` sends the section `m` of the constant sheaf `ℤ` to the section `m` of the
constant sheaf `Λ`. -/
lemma constantIntToForget_app_toSheafify (V : Cᵒᵖ) (m : ULift.{w} ℤ) :
    (constantIntToForget J Λ).hom.app V
        ((toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))).app V m) =
      (toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of Λ Λ))).app V (m.down : Λ) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_sheafifyLift J
    (constIntToForget Λ ≫ Functor.whiskerRight (toSheafify J _) _)
    ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
      ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ))).property) V) m
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, constIntToForget_app_apply] at h
  exact h

variable {J Λ}

private lemma toSheafify_comp_constantIntToForget_comp {F : Sheaf J (ModuleCat.{w} Λ)}
    (f : (constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ) ⟶ F) :
    toSheafify J _ ≫ (constantIntToForget J Λ ≫
        (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map f).hom =
      constIntToForget Λ ≫ Functor.whiskerRight (toSheafify J _ ≫ f.hom) _ := by
  have h : toSheafify J _ ≫ (constantIntToForget J Λ).hom =
      constIntToForget Λ ≫ Functor.whiskerRight (toSheafify J _) _ :=
    toSheafify_sheafifyLift J _ (ObjectProperty.FullSubcategory.property _)
  rw [ObjectProperty.FullSubcategory.comp_hom, sheafCompose_map_hom, reassoc_of% h,
    Functor.whiskerRight_comp]

/-- Morphisms from the constant sheaf `Λ` to a sheaf of `Λ`-modules `F` correspond to morphisms from
the constant sheaf `ℤ` to the underlying abelian sheaf of `F`: both are compatible families of
sections of `F`. -/
theorem constantIntToForget_comp_bijective (F : Sheaf J (ModuleCat.{w} Λ)) :
    Function.Bijective fun f : (constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ) ⟶ F ↦
      constantIntToForget J Λ ≫
        (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map f := by
  constructor
  · intro f f' h
    have h' := congrArg (fun u ↦ toSheafify J _ ≫ u.hom) h
    simp only [toSheafify_comp_constantIntToForget_comp] at h'
    refine Sheaf.hom_ext (sheafify_hom_ext J _ _ F.property ?_)
    ext V
    have hV := ConcreteCategory.congr_hom (NatTrans.congr_app h' V) ⟨1⟩
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, constIntToForget_app_apply, Int.cast_one] at hV
    exact hV
  · intro β
    let b := toSheafify J _ ≫ β.hom
    let g : (Functor.const Cᵒᵖ).obj (ModuleCat.of Λ Λ) ⟶ F.obj :=
      { app V := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ (F.obj.obj V) (b.app V ⟨1⟩))
        naturality V W i := by
          have := ConcreteCategory.congr_hom (b.naturality i) ⟨1⟩
          ext
          simpa using this }
    refine ⟨⟨sheafifyLift J g F.property⟩, Sheaf.hom_ext (sheafify_hom_ext J _ _
      ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F).property ?_)⟩
    refine (toSheafify_comp_constantIntToForget_comp _).trans ?_
    rw [toSheafify_sheafifyLift]
    ext V m
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, constIntToForget_app_apply]
    -- Both sides are `m` times the section `b.app V ⟨1⟩`.
    have hm (k : ULift.{w} ℤ) : k = k.down • (⟨1⟩ : ULift.{w} ℤ) := ULift.ext (by simp)
    refine (Int.cast_smul_eq_zsmul Λ m.down (b := (show F.obj.obj V from b.app V ⟨1⟩))).trans ?_
    exact ((map_zsmul (b.app V).hom m.down _).symm.trans (congrArg (b.app V).hom (hm m).symm))

variable [HasExt.{t} (Sheaf J (ModuleCat.{w} Λ))] [HasExt.{t'} (Sheaf J AddCommGrpCat.{w})]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))]

/-- **Cohomology of a sheaf of modules and of its underlying abelian sheaf.** For any ring `Λ`, the
groups `Extⁿ(Λ, F)`, computed in sheaves of `Λ`-modules for the constant sheaf `Λ`, are the
cohomology of the underlying abelian sheaf of `F`. The isomorphism forgets the module structures and
composes with the morphism `ℤ ⟶ Λ` given by `1 ∈ Λ`. -/
def extConstantEquivH (F : Sheaf J (ModuleCat.{w} Λ)) (n : ℕ) :
    Ext.{t} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n ≃+
      H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) n :=
  Functor.mapExtPrecompEquiv _ (constantIntToForget J Λ) constantIntToForget_comp_bijective
    (fun I _ n ↦ subsingleton_H_forget_of_injective I n) F n

/-- The isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` for the constant sheaf `Λ` is the map on `Ext` induced by
the functor forgetting the module structures and the morphism `ℤ ⟶ Λ`. -/
lemma extConstantEquivH_eq_mapExtPrecomp {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{t} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n) :
    extConstantEquivH.{t, t'} F n x =
      (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).mapExtPrecomp
        (constantIntToForget J Λ) F n x :=
  Functor.mapExtPrecompEquiv_apply _ _ _ _ x

/-- In degree `0`, the isomorphism `Ext⁰(Λ, F) ≃+ H⁰(F)` for the constant sheaf `Λ` sends the class
of `f : Λ ⟶ F` to the class of the composite of `ℤ ⟶ Λ` with the morphism of abelian sheaves
underlying `f`. -/
@[simp]
lemma extConstantEquivH_mk₀ {F : Sheaf J (ModuleCat.{w} Λ)}
    (f : (constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ) ⟶ F) :
    extConstantEquivH.{t, t'} F 0 (Ext.mk₀ f) = Ext.mk₀ (constantIntToForget J Λ ≫
      (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map f) :=
  (extConstantEquivH_eq_mapExtPrecomp _).trans (Functor.mapExtPrecomp_mk₀ _ _ f)

/-- The isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` for the constant sheaf `Λ` does not depend on the universe
of the group `Extⁿ(Λ, F)`. -/
@[simp]
lemma extConstantEquivH_chgUniv [HasExt.{s} (Sheaf J (ModuleCat.{w} Λ))]
    {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{t} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n) :
    extConstantEquivH.{s, t'} F n (Ext.chgUniv.{s} x) = extConstantEquivH.{t, t'} F n x := by
  rw [extConstantEquivH_eq_mapExtPrecomp, extConstantEquivH_eq_mapExtPrecomp,
    Functor.mapExtPrecomp_chgUniv]

/-- The isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` for the constant sheaf `Λ` is natural for `Ext` classes
between sheaves of `Λ`-modules, in particular for morphisms and for connecting maps. -/
lemma extConstantEquivH_comp {F G : Sheaf J (ModuleCat.{w} Λ)} {n m p : ℕ}
    (x : Ext.{t} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n) (y : Ext.{t} F G m)
    (h : n + m = p) :
    extConstantEquivH.{t, t'} G p (x.comp y h) = (extConstantEquivH.{t, t'} F n x).comp
      (y.mapExactFunctor (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}))) h :=
  Functor.mapExtPrecompEquiv_comp _ _ _ _ x y h

end Constant

section Unit

attribute [local instance] Sheaf.monoidalCategory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (Λ : Type w) [CommRing Λ]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify J (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal]

/-- The morphism of abelian sheaves `ℤ ⟶ Λ` given by `1 ∈ Λ`. The target is the underlying abelian
sheaf of the unit of the tensor product of sheaves of `Λ`-modules, which is the constant sheaf
`Λ`. -/
def intToForgetUnit : (constantSheaf J AddCommGrpCat.{w}).obj (.of (ULift.{w} ℤ)) ⟶
    (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
      (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) :=
  constantIntToForget J Λ ≫
    (sheafCompose J _).map (tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)).inv

/-- The formula for the morphism `ℤ ⟶ Λ` to the unit. -/
lemma intToForgetUnit_eq : intToForgetUnit J Λ = constantIntToForget J Λ ≫
    (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
      (tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)).inv :=
  (rfl)

/-- The morphism `ℤ ⟶ Λ` sends the section `m` of the constant sheaf `ℤ` to the section `m` of the
unit. -/
lemma intToForgetUnit_app_toSheafify (V : Cᵒᵖ) (m : ULift.{w} ℤ) :
    (intToForgetUnit J Λ).hom.app V
        ((toSheafify J ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))).app V m) =
      (toTensorUnit J (ModuleCat.{w} Λ)).app V (m.down : Λ) := by
  let e := tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)
  have h : toTensorUnit J (ModuleCat.{w} Λ) =
      toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of Λ Λ)) ≫ e.inv.hom := by
    have he : e.hom.hom ≫ e.inv.hom = 𝟙 _ := congrArg (·.hom) e.hom_inv_id
    refine Eq.trans ?_ (congrArg (· ≫ e.inv.hom)
      (toTensorUnit_comp_tensorUnitIsoConstantSheaf_hom_hom J (ModuleCat.{w} Λ)))
    rw [Category.assoc, he, Category.comp_id]
  -- The second factor of `intToForgetUnit` is the additive map underlying `e.inv`, on sections.
  have h' : (intToForgetUnit J Λ).hom.app V = (constantIntToForget J Λ).hom.app V ≫
      (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).map (e.inv.hom.app V) := by
    rw [intToForgetUnit_eq, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      sheafCompose_map_hom, Functor.whiskerRight_app]
  rw [h, h', NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    constantIntToForget_app_toSheafify]
  -- By definition `forget₂` does not change the underlying function of a morphism.
  rfl

/-- Morphisms from the unit `Λ` to a sheaf of `Λ`-modules `F` correspond to morphisms from the
constant sheaf `ℤ` to the underlying abelian sheaf of `F`. -/
theorem intToForgetUnit_comp_bijective (F : Sheaf J (ModuleCat.{w} Λ)) :
    Function.Bijective fun f : 𝟙_ (Sheaf J (ModuleCat.{w} Λ)) ⟶ F ↦ intToForgetUnit J Λ ≫
      (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map f := by
  let e := tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)
  have h := (constantIntToForget_comp_bijective F).comp (e.homCongr (Iso.refl F)).bijective
  convert h using 2 with f
  simp [intToForgetUnit_eq, e]

variable {J Λ} [HasExt.{t} (Sheaf J (ModuleCat.{w} Λ))] [HasExt.{t'} (Sheaf J AddCommGrpCat.{w})]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))]

/-- **Cohomology as `Ext` from the unit.** The groups `Extⁿ(Λ, F)`, computed in sheaves of
`Λ`-modules for the unit `Λ` of the tensor product, are the cohomology of the underlying abelian
sheaf of `F`. This is `CategoryTheory.Sheaf.extConstantEquivH`, precomposed with the isomorphism of
the constant sheaf `Λ` with the unit. -/
def extUnitEquivH (F : Sheaf J (ModuleCat.{w} Λ)) (n : ℕ) :
    Ext.{t} (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) F n ≃+
      H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) n :=
  (((extFunctor.{t} n).mapIso (tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)).symm.op).app
    F).addCommGroupIsoToAddEquiv.trans (extConstantEquivH F n)

/-- The isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` for the unit `Λ`, in terms of that for the constant
sheaf. -/
lemma extUnitEquivH_eq_extConstantEquivH {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{t} (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) F n) :
    extUnitEquivH.{t, t'} F n x = extConstantEquivH F n
      ((Ext.mk₀ (tensorUnitIsoConstantSheaf J (ModuleCat.{w} Λ)).inv).comp x (zero_add n)) :=
  (rfl)

/-- The isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` is the map on `Ext` induced by the functor forgetting the
module structures and the morphism `ℤ ⟶ Λ`. -/
lemma extUnitEquivH_eq_mapExtPrecomp {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{t} (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) F n) :
    extUnitEquivH.{t, t'} F n x =
      (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).mapExtPrecomp
        (intToForgetUnit J Λ) F n x :=
  (extConstantEquivH_eq_mapExtPrecomp _).trans (Functor.mapExtPrecomp_mk₀_comp _ _ _ x)

/-- The formula for the isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)`. -/
lemma extUnitEquivH_apply {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{t} (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) F n) :
    extUnitEquivH.{t, t'} F n x = (Ext.mk₀ (intToForgetUnit J Λ)).comp
      (x.mapExactFunctor (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})))
        (zero_add n) :=
  (extUnitEquivH_eq_mapExtPrecomp x).trans (Functor.mapExtPrecomp_apply _ _ x)

/-- In degree `0`, the isomorphism `Ext⁰(Λ, F) ≃+ H⁰(F)` sends the class of `f : Λ ⟶ F` to the
class of the composite of `ℤ ⟶ Λ` with the morphism of abelian sheaves underlying `f`. -/
@[simp]
lemma extUnitEquivH_mk₀ {F : Sheaf J (ModuleCat.{w} Λ)} (f : 𝟙_ (Sheaf J (ModuleCat.{w} Λ)) ⟶ F) :
    extUnitEquivH.{t, t'} F 0 (Ext.mk₀ f) = Ext.mk₀ (intToForgetUnit J Λ ≫
      (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map f) :=
  (extUnitEquivH_eq_mapExtPrecomp _).trans (Functor.mapExtPrecomp_mk₀ _ _ f)

/-- The isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` does not depend on the universe of the group
`Extⁿ(Λ, F)`. -/
@[simp]
lemma extUnitEquivH_chgUniv [HasExt.{s} (Sheaf J (ModuleCat.{w} Λ))]
    {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{t} (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) F n) :
    extUnitEquivH.{s, t'} F n (Ext.chgUniv.{s} x) = extUnitEquivH.{t, t'} F n x := by
  rw [extUnitEquivH_eq_mapExtPrecomp, extUnitEquivH_eq_mapExtPrecomp,
    Functor.mapExtPrecomp_chgUniv]

/-- The isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` is natural for `Ext` classes between sheaves of
`Λ`-modules, in particular for morphisms and for connecting maps. -/
lemma extUnitEquivH_comp {F G : Sheaf J (ModuleCat.{w} Λ)} {n m p : ℕ}
    (x : Ext.{t} (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) F n) (y : Ext.{t} F G m) (h : n + m = p) :
    extUnitEquivH.{t, t'} G p (x.comp y h) = (extUnitEquivH.{t, t'} F n x).comp
      (y.mapExactFunctor (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}))) h := by
  rw [extUnitEquivH_eq_mapExtPrecomp, extUnitEquivH_eq_mapExtPrecomp, Functor.mapExtPrecomp_comp]

/-- The isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)` is natural in `F`. -/
lemma extUnitEquivH_comp_mk₀ {F G : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{t} (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) F n) (f : F ⟶ G) :
    extUnitEquivH.{t, t'} G n (x.comp (Ext.mk₀ f) (add_zero n)) =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map f) n
        (extUnitEquivH F n x) := by
  rw [extUnitEquivH_comp, Ext.mapExactFunctor_mk₀, H.map_apply]

/-- Under the isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(F)`, multiplication by `r : Λ` is the map induced by
multiplication by `r` on `F`. -/
lemma extUnitEquivH_smul {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ} (r : Λ)
    (x : Ext.{t} (𝟙_ (Sheaf J (ModuleCat.{w} Λ))) F n) :
    extUnitEquivH.{t, t'} F n (r • x) =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (r • 𝟙 F)) n
        (extUnitEquivH F n x) := by
  rw [← extUnitEquivH_comp_mk₀, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]

end Unit

end CategoryTheory.Sheaf
