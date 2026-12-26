/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.Algebra.Group.Hom.Congr
public import TauCeti.Algebra.Homology.Monoidal.KFlat.ExtCup
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Tensor
public import TauCeti.CategoryTheory.Sites.Monoidal.Exact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.Pullback

/-!
# The cup product on étale cohomology

Let `X` be a scheme and `Λ` a commutative ring. For étale sheaves of `Λ`-modules `F` and `G` on `X`
this file defines the cup product
`Hⁱ(X, F) × Hʲ(X, G) → Hⁱ⁺ʲ(X, F ⊗ G)`, where `F ⊗ G` is the tensor product of sheaves of
`Λ`-modules, and proves that it is bilinear and natural in `F`, `G` and `X`. No condition is imposed
on `X` or `Λ`.

The étale cohomology `Hⁿ(X, F)` has two descriptions: as `Extⁿ(Λ, F)` in étale sheaves of
`Λ`-modules, where `Λ` is the constant sheaf, which is the unit of the tensor product; and as
Mathlib's `CategoryTheory.Sheaf.H`, the group `Extⁿ(ℤ, F)` for the underlying abelian sheaf of `F`.
They are identified by `AlgebraicGeometry.Scheme.extUnitEquivEtaleH`, which is
`CategoryTheory.Sheaf.extUnitEquivH` for the étale site. In the first description the
cup product is `CategoryTheory.Abelian.Ext.cup`, the cup product with values in the derived tensor
product followed by the map to the tensor product; it is transported to the second.

## Main declarations

* `AlgebraicGeometry.Scheme.EtaleH F n`: the étale cohomology of a sheaf of `Λ`-modules.
* `AlgebraicGeometry.Scheme.extUnitEquivEtaleH`: the isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(X, F)`.
* `AlgebraicGeometry.Scheme.EtaleH.cup`: the cup product, a biadditive map.
* `AlgebraicGeometry.Scheme.EtaleH.map_cup_map`: naturality in `F` and `G`.
* `AlgebraicGeometry.Scheme.EtaleH.map_smul_cup`, `AlgebraicGeometry.Scheme.EtaleH.cup_map_smul`:
  linearity over `Λ`.
* `AlgebraicGeometry.Scheme.Hom.etaleHPullback`: the map `Hⁿ(Y, F) → Hⁿ(X, f^* F)` for `f : X ⟶ Y`.
* `AlgebraicGeometry.Scheme.Hom.etaleHPullback_cup`: compatibility of cup products with it.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

universe w w' t t' u

open CategoryTheory Limits MonoidalCategory Abelian AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

/-- The abelian category structure on étale sheaves of `Λ`-modules, named so that it has no proofs
among its arguments. Proofs inside the body of a definition are replaced by auxiliary lemmas, so
that instances which contain proofs differ syntactically between the body and the type, and the
kernel compares them by unfolding the additive structure of the `Ext` groups, which is slow. -/
abbrev abelianSheafModuleCat (X : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    Abelian (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :=
  inferInstance

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]
  [HasExt.{t} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]

/-- The étale cohomology `Hⁿ(X, F)` of an étale sheaf of `Λ`-modules `F` on `X`: the cohomology of
the underlying abelian sheaf. -/
abbrev EtaleH (F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) (n : ℕ) : Type t :=
  Sheaf.H.{t} ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj F) n

/-- The group structure on étale cohomology, named for the same reason as
`AlgebraicGeometry.Scheme.abelianSheafModuleCat`. -/
abbrev EtaleH.addCommGroup (F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) (n : ℕ) :
    AddCommGroup (EtaleH.{t} F n) :=
  inferInstance

attribute [local instance] abelianSheafModuleCat EtaleH.addCommGroup

/-- The isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(X, F)` between the two descriptions of the étale cohomology of
a sheaf of `Λ`-modules `F`. This abbreviates `CategoryTheory.Sheaf.extUnitEquivH` for the small
étale site, whose lemmas apply to it; it is stated with the instances named above. -/
abbrev extUnitEquivEtaleH [HasExt.{w} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
    (F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) (n : ℕ) :
    Ext.{w} (𝟙_ _) F n ≃+ EtaleH.{t} F n :=
  Sheaf.extUnitEquivH F n

/-- **The cup product on étale cohomology.** For étale sheaves of `Λ`-modules `F` and `G` on a
scheme `X`, the biadditive map `Hⁱ(X, F) × Hʲ(X, G) → Hⁿ(X, F ⊗ G)` for `i + j = n`. Under the
isomorphisms `Extⁿ(Λ, F) ≃+ Hⁿ(X, F)` it is `CategoryTheory.Abelian.Ext.cup`, by
`AlgebraicGeometry.Scheme.extUnitEquivEtaleH_cup`. -/
def EtaleH.cup (F G : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) {i j n : ℕ} (h : i + j = n) :
    EtaleH.{t} F i →+ EtaleH.{t} G j →+ EtaleH.{t} (F ⊗ G) n :=
  AddEquiv.addMonoidHomCongr₂ (extUnitEquivEtaleH.{u} F i) (extUnitEquivEtaleH.{u} G j)
    (extUnitEquivEtaleH.{u} (F ⊗ G) n) (Ext.cupAddMonoidHom F G i j n h)

/-- The isomorphisms `Extⁿ(Λ, F) ≃+ Hⁿ(X, F)` are compatible with cup products. -/
theorem extUnitEquivEtaleH_cup {F G : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)} {i j n : ℕ}
    (x : Ext.{u} (𝟙_ _) F i) (y : Ext.{u} (𝟙_ _) G j) (h : i + j = n) :
    (extUnitEquivEtaleH (F ⊗ G) n (x.cup y h) : EtaleH.{t} (F ⊗ G) n) =
      EtaleH.cup F G h (extUnitEquivEtaleH F i x) (extUnitEquivEtaleH G j y) :=
  (congrArg (extUnitEquivEtaleH.{u} (F ⊗ G) n) (Ext.cupAddMonoidHom_apply x y h)).symm.trans
    (AddEquiv.addMonoidHomCongr₂_apply_apply (extUnitEquivEtaleH.{u} F i)
      (extUnitEquivEtaleH.{u} G j) (extUnitEquivEtaleH.{u} (F ⊗ G) n)
      (Ext.cupAddMonoidHom F G i j n h) x y).symm

namespace EtaleH

variable {F F' G G' : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)} {i j n : ℕ}

/-- **Naturality of the cup product in the coefficients.** For morphisms `f : F ⟶ F'` and
`g : G ⟶ G'` of étale sheaves of `Λ`-modules, `f_* x ∪ g_* y = (f ⊗ g)_* (x ∪ y)`. -/
theorem map_cup_map (f : F ⟶ F') (g : G ⟶ G') (h : i + j = n) (x : EtaleH.{t} F i)
    (y : EtaleH.{t} G j) :
    cup F' G' h
        (Sheaf.H.map ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map f) i x)
        (Sheaf.H.map ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map g) j y) =
      Sheaf.H.map ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map (f ⊗ₘ g)) n
        (cup F G h x y) := by
  obtain ⟨x, rfl⟩ := (extUnitEquivEtaleH.{u} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivEtaleH.{u} G j).surjective y
  rw [← Sheaf.extUnitEquivH_comp_mk₀, ← Sheaf.extUnitEquivH_comp_mk₀, ← extUnitEquivEtaleH_cup,
    ← extUnitEquivEtaleH_cup, ← Sheaf.extUnitEquivH_comp_mk₀, Ext.cup_naturality]

/-- The cup product is `Λ`-linear in the first class: multiplication by `r : Λ` on `F` corresponds
to multiplication by `r` on `F ⊗ G`. -/
theorem map_smul_cup (r : Λ) (h : i + j = n) (x : EtaleH.{t} F i) (y : EtaleH.{t} G j) :
    cup F G h (Sheaf.H.map
        ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map (r • 𝟙 F)) i x) y =
      Sheaf.H.map ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map
        (r • 𝟙 (F ⊗ G))) n (cup F G h x y) := by
  obtain ⟨x, rfl⟩ := (extUnitEquivEtaleH.{u} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivEtaleH.{u} G j).surjective y
  rw [← Sheaf.extUnitEquivH_smul, ← extUnitEquivEtaleH_cup, ← extUnitEquivEtaleH_cup,
    ← Sheaf.extUnitEquivH_smul, Ext.smul_cup]

/-- The cup product is `Λ`-linear in the second class: multiplication by `r : Λ` on `G` corresponds
to multiplication by `r` on `F ⊗ G`. -/
theorem cup_map_smul (r : Λ) (h : i + j = n) (x : EtaleH.{t} F i) (y : EtaleH.{t} G j) :
    cup F G h x (Sheaf.H.map
        ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map (r • 𝟙 G)) j y) =
      Sheaf.H.map ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map
        (r • 𝟙 (F ⊗ G))) n (cup F G h x y) := by
  obtain ⟨x, rfl⟩ := (extUnitEquivEtaleH.{u} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivEtaleH.{u} G j).surjective y
  rw [← Sheaf.extUnitEquivH_smul, ← extUnitEquivEtaleH_cup, ← extUnitEquivEtaleH_cup,
    ← Sheaf.extUnitEquivH_smul, Ext.cup_smul]

end EtaleH

namespace Hom

variable {Y : Scheme.{u}} [HasExt.{t'} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})] (f : X ⟶ Y)

/-- The pullback `Hⁿ(Y, F) → Hⁿ(X, f^* F)` on étale cohomology along a morphism of schemes
`f : X ⟶ Y`, where `f^* F` is the inverse image as a sheaf of `Λ`-modules. It is the pullback
`CategoryTheory.Sheaf.H.pullback` of cohomology of abelian sheaves, followed by the canonical
morphism from the inverse image of the underlying abelian sheaf of `F` to the underlying abelian
sheaf of `f^* F`. -/
def etaleHPullback (F : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) (n : ℕ) :
    EtaleH.{t'} F n →+ EtaleH.{t} ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F) n :=
  (Sheaf.H.map ((f.smallEtaleBaseChange.sheafPullbackForget (smallEtaleTopology Y)
    (smallEtaleTopology X) Λ).app F) n).comp
      (Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
        (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          (smallEtaleTopology Y) (smallEtaleTopology X) (.of (ULift.{u} ℤ))).inv _ n)

/-- The formula for the pullback on étale cohomology. -/
lemma etaleHPullback_apply {F : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)} {n : ℕ}
    (x : EtaleH.{t'} F n) :
    (f.etaleHPullback F n x : EtaleH.{t} _ n) =
      Sheaf.H.map ((f.smallEtaleBaseChange.sheafPullbackForget (smallEtaleTopology Y)
        (smallEtaleTopology X) Λ).app F) n
        (Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
          (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
            (smallEtaleTopology Y) (smallEtaleTopology X) (.of (ULift.{u} ℤ))).inv _ n x) :=
  (rfl)

/-- **The two pullbacks agree.** Under the isomorphisms `Extⁿ(Λ, F) ≃+ Hⁿ(X, F)`, the pullback on
étale cohomology is the map induced by the exact monoidal functor `f^*` on étale sheaves of
`Λ`-modules. -/
theorem extUnitEquivEtaleH_mapExtUnit
    [HasExt.{w} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
    [HasExt.{w'} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
    {F : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)} {n : ℕ}
    (x : Ext.{w'} (𝟙_ _) F n) :
    (extUnitEquivEtaleH _ n
        ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapExtUnit x : Ext.{w} _ _ n) : EtaleH.{t} _ n) =
      f.etaleHPullback F n (extUnitEquivEtaleH F n x : EtaleH.{t'} F n) := by
  let U := sheafCompose (smallEtaleTopology X) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
  let κ := f.smallEtaleBaseChange.sheafPullbackForget (smallEtaleTopology Y)
    (smallEtaleTopology X) Λ
  -- The two morphisms `ℤ ⟶ f^* Λ` obtained from `1 ∈ Λ` on `X` and on `Y` agree.
  have hε : U.map (Functor.OplaxMonoidal.η (f.smallEtalePullback (ModuleCat.{u} Λ))) ≫
      U.map (Functor.LaxMonoidal.ε (f.smallEtalePullback (ModuleCat.{u} Λ))) = 𝟙 _ := by
    rw [← Functor.map_comp, Functor.Monoidal.η_ε, U.map_id]
  have h : Sheaf.intToForgetUnit _ Λ ≫
        U.map (Functor.LaxMonoidal.ε (f.smallEtalePullback (ModuleCat.{u} Λ))) =
      ((f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          (smallEtaleTopology Y) (smallEtaleTopology X) (.of (ULift.{u} ℤ))).inv ≫
        (f.smallEtalePullback AddCommGrpCat.{u}).map (Sheaf.intToForgetUnit _ Λ)) ≫ κ.app _ := by
    refine (congrArg (· ≫ U.map _) (f.smallEtaleBaseChange.sheafPullback_map_intToForgetUnit
      (J := smallEtaleTopology Y) (K := smallEtaleTopology X) Λ)).symm.trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (κ.app _ ≫ ·) hε).trans (Category.comp_id _)
  -- Exchange the class of `x` with the natural transformation `κ`.
  have hκ := x.mapExactFunctor_comp_mk₀_natTransApp κ
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hκ
  -- Write both sides as composites of degree `0` classes with the images of `x`.
  rw [etaleHPullback_apply, Sheaf.extUnitEquivH_apply, Sheaf.extUnitEquivH_apply,
    Functor.mapExtPrecomp_apply, Sheaf.H.pullback_apply, Sheaf.H.map_apply]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  -- Collapse the degree `0` classes, and compare them by `h`.
  rw [Ext.mk₀_comp_mk₀_assoc, h, ← Ext.mk₀_comp_mk₀_assoc, ← hκ, Ext.mk₀_comp_mk₀_assoc,
    Ext.comp_assoc_of_third_deg_zero]

/-- **Naturality of the cup product in the scheme.** For a morphism of schemes `f : X ⟶ Y` and
classes `x ∈ Hⁱ(Y, F)` and `y ∈ Hʲ(Y, G)`, the classes `f^* x ∪ f^* y` and `f^* (x ∪ y)` correspond
to each other under the isomorphism `f^* F ⊗ f^* G ≅ f^* (F ⊗ G)`. -/
theorem etaleHPullback_cup {F G : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)} {i j n : ℕ}
    (h : i + j = n) (x : EtaleH.{t'} F i) (y : EtaleH.{t'} G j) :
    Sheaf.H.map ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map
        (Functor.LaxMonoidal.μ (f.smallEtalePullback (ModuleCat.{u} Λ)) F G)) n
        (EtaleH.cup _ _ h (f.etaleHPullback F i x) (f.etaleHPullback G j y) : EtaleH.{t} _ n) =
      f.etaleHPullback (F ⊗ G) n (EtaleH.cup F G h x y) := by
  obtain ⟨x, rfl⟩ := (extUnitEquivEtaleH.{u} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivEtaleH.{u} G j).surjective y
  rw [← extUnitEquivEtaleH_cup, ← extUnitEquivEtaleH_mapExtUnit.{u, u},
    ← extUnitEquivEtaleH_mapExtUnit.{u, u}, ← extUnitEquivEtaleH_mapExtUnit.{u, u},
    ← extUnitEquivEtaleH_cup, ← Sheaf.extUnitEquivH_comp_mk₀, Functor.mapExtUnit_cup]

end Hom

end AlgebraicGeometry.Scheme
