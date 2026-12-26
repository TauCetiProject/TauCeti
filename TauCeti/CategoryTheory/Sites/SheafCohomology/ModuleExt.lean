/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Algebra.Homology.Ext.Map.Precomp
public import TauCeti.CategoryTheory.Preadditive.TorsionFree
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.ModuleCat
public import TauCeti.CategoryTheory.Sites.Preadditive
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Homology.Ext.VanishingClass

/-!
# Cohomology of a sheaf of modules and of its underlying abelian sheaf

Let `Λ` be a ring and `(C, J)` a site. For a sheaf of `Λ`-modules `F`, the group
`Extⁿ(Λ, F)` computed in sheaves of `Λ`-modules, where `Λ` is the constant sheaf, is the cohomology
`Hⁿ(F) = Extⁿ(ℤ, F)` of the underlying abelian sheaf (`CategoryTheory.Sheaf.H`). This file
constructs the comparison map and proves that it is bijective in every degree.

The map forgets the module structures and composes with the morphism of abelian sheaves `ℤ ⟶ Λ`
given by `1 ∈ Λ`. In degree `0` it is bijective because both sides are the compatible families of
sections of `F` over all objects of the site. In higher degrees one shifts dimension along an
embedding of `F` in an injective sheaf of `Λ`-modules `I`. The underlying abelian sheaf of `I` need
not be injective, but it has no cohomology in positive degrees: for a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of torsion-free abelian sheaves, the maps `Λ ⊗ X₁(V) ⟶ Λ ⊗ X₂(V)` are
injective, so that every morphism `X₁ ⟶ I` extends to `X₂`, and this suffices by
`CategoryTheory.Abelian.Ext.subsingleton_of_forall_exists_extension`.

No condition is imposed on the site beyond the existence of sheafification and of enough injective
sheaves of modules. In particular it need not have a final object, and it may be large, like the
small étale site of a scheme.

For the relative cohomology along a morphism `U ⟶ V` of a small site,
`TauCeti.CategoryTheory.relativeExtToForget` is the analogous comparison.

## Main declarations

* `CategoryTheory.Sheaf.constantIntToForget J Λ`: the morphism `ℤ ⟶ Λ` of abelian sheaves.
* `CategoryTheory.Sheaf.subsingleton_H_forget_of_injective`: the underlying abelian sheaf of an
  injective sheaf of `Λ`-modules has no cohomology in positive degrees.
* `CategoryTheory.Sheaf.extConstantToH`: the comparison `Extⁿ(Λ, F) →+ Hⁿ(F)`.
* `CategoryTheory.Sheaf.extConstantToH_bijective`: it is bijective.
* `CategoryTheory.Sheaf.extConstantEquivH`: the resulting isomorphism.
* `CategoryTheory.Sheaf.extConstantToH_comp`: naturality in `Ext` classes between sheaves of
  `Λ`-modules.

## References

* The Stacks Project, [Tag 03FD](https://stacks.math.columbia.edu/tag/03FD) (Lemma 21.12.4).
-/

public section

noncomputable section

open CategoryTheory Limits Abelian Opposite TensorProduct

universe t t' w v u

namespace CategoryTheory.Sheaf

section Extension

variable (Λ : Type w) [Ring Λ]

/-- Extension of scalars `A ↦ Λ ⊗ A` from abelian groups to `Λ`-modules. -/
private def extendInt : AddCommGrpCat.{w} ⥤ ModuleCat.{w} Λ where
  obj A := .of Λ (Λ ⊗[ℤ] A)
  map f := ModuleCat.ofHom (AlgebraTensorModule.map LinearMap.id f.hom.toIntLinearMap)
  map_id A := by
    ext : 1
    exact AlgebraTensorModule.map_id
  map_comp f g := by
    ext : 1
    exact AlgebraTensorModule.ext fun _ _ ↦ rfl

/-- Extension of scalars is left adjoint to the functor forgetting the module structure. -/
private def extendIntAdj : extendInt Λ ⊣ forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w} :=
  Adjunction.mkOfHomEquiv
    { homEquiv A M :=
        { toFun f := AddCommGrpCat.ofHom
            (f.hom.toAddMonoidHom.comp (TensorProduct.mk ℤ Λ A 1).toAddMonoidHom)
          invFun g := ModuleCat.ofHom (AlgebraTensorModule.lift
            ((LinearMap.toSpanSingleton Λ (A →ₗ[ℤ] M) (AddMonoidHom.toIntLinearMap g.hom))))
          left_inv f := by
            ext : 1
            refine AlgebraTensorModule.ext fun r a ↦ ?_
            exact (f.hom.map_smul r (1 ⊗ₜ a)).symm.trans
              (congrArg (fun s : Λ ↦ f.hom (s ⊗ₜ[ℤ] a)) (mul_one r))
          right_inv g := by
            ext a
            exact one_smul Λ (show M from g.hom a) }
      homEquiv_naturality_left_symm f g := by
        ext : 1
        exact AlgebraTensorModule.ext fun _ _ ↦ rfl
      homEquiv_naturality_right f g := rfl }

/-- If `f : X₁ ⟶ X₂` is injective and is the kernel of a morphism to a torsion-free abelian group,
then `Λ ⊗ X₁ ⟶ Λ ⊗ X₂` is injective: the image of the morphism is torsion-free, hence flat. -/
private lemma mono_extendInt_map {S : ShortComplex AddCommGrpCat.{w}} (hS : S.Exact) [Mono S.f]
    (h : ObjectProperty.torsionFree _ S.X₃) : Mono ((extendInt Λ).map S.f) := by
  have : Module.IsTorsionFree ℤ S.X₃ := by
    refine ⟨fun m hm ↦ ?_⟩
    have := (ObjectProperty.torsionFree_iff _).1 h m hm.ne_zero
    exact fun x y hxy ↦ (AddCommGrpCat.mono_iff_injective (m • 𝟙 S.X₃)).1 this (by simpa using hxy)
  let g := S.g.hom.toIntLinearMap
  exact (ModuleCat.mono_iff_injective _).2 (LinearMap.lTensor_injective_of_exact_of_flat
    g.rangeRestrict g.surjective_rangeRestrict S.f.hom.toIntLinearMap
    ((AddCommGrpCat.mono_iff_injective S.f).1 inferInstance)
    (fun x ↦ Subtype.ext_iff.trans ((ShortComplex.ab_exact_iff_function_exact _).1 hS x)) Λ)

end Extension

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
  let L := (Functor.whiskeringRight Cᵒᵖ _ _).obj (extendInt Λ)
  let adj := (extendIntAdj Λ).whiskerRight Cᵒᵖ
  have : Injective ((sheafToPresheaf J (ModuleCat.{w} Λ)).obj I) :=
    Injective.injective_of_adjoint (sheafificationAdjunction J (ModuleCat.{w} Λ)) I
  have := hS.mono_f
  have hmono : Mono (L.map S.f.hom) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun V ↦ ?_
    let G := sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj V
    have : Mono (S.map G).f := inferInstanceAs (Mono (G.map S.f))
    exact mono_extendInt_map Λ (S := S.map G)
      (hS.exact.map_of_mono_of_preservesKernel G hS.mono_f inferInstance) (h.map G)
  refine ⟨⟨adj.homEquiv _ _ (Injective.factorThru ((adj.homEquiv _ _).symm φ.hom)
    (L.map S.f.hom))⟩, Sheaf.hom_ext ?_⟩
  refine (adj.homEquiv_naturality_left _ _).symm.trans ?_
  rw [Injective.comp_factorThru, Equiv.apply_symm_apply]

/-- A presheaf of torsion-free abelian groups is torsion-free. -/
private lemma torsionFree_presheaf (P : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (h : ∀ V, Module.IsTorsionFree ℤ (P.obj V)) : ObjectProperty.torsionFree _ P := by
  refine (ObjectProperty.torsionFree_iff _).2 fun m hm ↦ ?_
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun V ↦ ?_
  refine (AddCommGrpCat.mono_iff_injective _).2 fun x y hxy ↦ ?_
  rw [NatTrans.app_zsmul, NatTrans.id_app] at hxy
  exact (h V).isSMulRegular (isRegular_iff_ne_zero.2 hm) (by simpa using hxy)

/-- Every abelian sheaf is a quotient of a torsion-free one. -/
private lemma exists_epi_torsionFree [HasSheafify J AddCommGrpCat.{w}]
    (F : Sheaf J AddCommGrpCat.{w}) :
    ∃ (Z : Sheaf J AddCommGrpCat.{w}) (f : Z ⟶ F), Epi f ∧ ObjectProperty.torsionFree _ Z := by
  let p := Functor.whiskerLeft F.obj AddCommGrpCat.adj.counit
  have : Epi p := by
    refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ fun V ↦ ?_
    refine (AddCommGrpCat.epi_iff_surjective _).2 fun x ↦ ⟨FreeAddCommGroup.of x, ?_⟩
    exact FreeAddCommGroup.lift_apply_of _ _
  refine ⟨_, (presheafToSheaf J _).map p ≫ (sheafificationAdjunction J _).counit.app F,
    inferInstance, ObjectProperty.torsionFree.map (torsionFree_presheaf _ fun V ↦ ?_) _⟩
  exact (FreeAddCommGroup.equivFinsupp _).injective.moduleIsTorsionFree _ fun m x ↦
    map_zsmul (FreeAddCommGroup.equivFinsupp _) m x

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

/-- The constant abelian sheaf `ℤ` is torsion-free. -/
lemma torsionFree_constantSheaf_int [HasSheafify J AddCommGrpCat.{w}] :
    ObjectProperty.torsionFree _ ((constantSheaf J AddCommGrpCat.{w}).obj (.of (ULift ℤ))) :=
  ObjectProperty.torsionFree.map (torsionFree_presheaf _ fun _ ↦
    inferInstanceAs (Module.IsTorsionFree ℤ (ULift.{w} ℤ))) (presheafToSheaf J _)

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

section Comparison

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
  have h := toSheafify_sheafifyLift J (constIntToForget Λ ≫ Functor.whiskerRight (toSheafify J _) _)
    ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
      ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ))).property
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  rw [Functor.whiskerRight_comp, Category.assoc]
  rfl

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

/-- The comparison `Extⁿ(Λ, F) ⟶ Hⁿ(F)` from the cohomology of a sheaf of `Λ`-modules, computed in
sheaves of `Λ`-modules, to the cohomology of the underlying abelian sheaf: forget the module
structures, and compose with `ℤ ⟶ Λ`. -/
def extConstantToH (F : Sheaf J (ModuleCat.{w} Λ)) (n : ℕ) :
    Ext.{t} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n →+
      H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) n :=
  (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).mapExtPrecomp
    (constantIntToForget J Λ) F n

/-- The formula for the comparison `Extⁿ(Λ, F) ⟶ Hⁿ(F)`. -/
lemma extConstantToH_apply {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{t} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n) :
    extConstantToH.{t, t'} F n x = (Ext.mk₀ (constantIntToForget J Λ)).comp
      (x.mapExactFunctor (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})))
        (zero_add n) :=
  Functor.mapExtPrecomp_apply _ _ x

/-- **Cohomology of a sheaf of modules and of its underlying abelian sheaf.** The comparison
`Extⁿ(Λ, F) ⟶ Hⁿ(F)` is bijective in every degree. -/
theorem extConstantToH_bijective [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))]
    (F : Sheaf J (ModuleCat.{w} Λ)) (n : ℕ) :
    Function.Bijective (extConstantToH.{t, t'} F n) :=
  Functor.mapExtPrecomp_bijective _ _ constantIntToForget_comp_bijective
    (fun I _ n ↦ subsingleton_H_forget_of_injective I n) F n

/-- The cohomology `Extⁿ(Λ, F)` of a sheaf of `Λ`-modules, computed in sheaves of `Λ`-modules, is
the cohomology of the underlying abelian sheaf. -/
def extConstantEquivH [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))]
    (F : Sheaf J (ModuleCat.{w} Λ)) (n : ℕ) :
    Ext.{t} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n ≃+
      H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) n :=
  Functor.mapExtPrecompEquiv _ (constantIntToForget J Λ) constantIntToForget_comp_bijective
    (fun I _ n ↦ subsingleton_H_forget_of_injective I n) F n

@[simp]
lemma extConstantEquivH_apply [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))]
    {F : Sheaf J (ModuleCat.{w} Λ)} {n : ℕ}
    (x : Ext.{t} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n) :
    extConstantEquivH.{t, t'} F n x = extConstantToH F n x :=
  Functor.mapExtPrecompEquiv_apply _ _ _ _ x

/-- The comparison `Extⁿ(Λ, F) ⟶ Hⁿ(F)` is natural for `Ext` classes between sheaves of
`Λ`-modules, in particular for morphisms and for connecting maps. -/
lemma extConstantToH_comp {F G : Sheaf J (ModuleCat.{w} Λ)} {n m p : ℕ}
    (x : Ext.{t} ((constantSheaf J (ModuleCat.{w} Λ)).obj (.of Λ Λ)) F n) (y : Ext.{t} F G m)
    (h : n + m = p) :
    extConstantToH.{t, t'} G p (x.comp y h) = (extConstantToH.{t, t'} F n x).comp
      (y.mapExactFunctor (sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}))) h :=
  Functor.mapExtPrecomp_comp _ _ x y h

end Comparison

end CategoryTheory.Sheaf
