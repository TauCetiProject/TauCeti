/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Tensor
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.CupProduct
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.Pullback

/-!
# The cup product on étale cohomology

Let `X` be a scheme and `Λ` a commutative ring. For étale sheaves of `Λ`-modules `F` and `G` on `X`
this file defines the cup product
`Hⁱ(X, F) × Hʲ(X, G) → Hⁱ⁺ʲ(X, F ⊗ G)`, where `F ⊗ G` is the tensor product of sheaves of
`Λ`-modules, and proves that it is natural in `X`. No condition is imposed on `X` or `Λ`. The cup
product is the case of the small étale site of `CategoryTheory.Sheaf.H.cup`, which is defined on
sites with sheafification compatible with tensor products and enough injective sheaves of modules.
Its bilinearity and its naturality in `F` and `G` are proved there. Likewise the pullback along a
morphism of schemes is the case of the small étale sites of `CategoryTheory.Sheaf.H.pullbackModule`.

The étale cohomology `Hⁿ(X, F)` has two descriptions: as `Extⁿ(Λ, F)` in étale sheaves of
`Λ`-modules, where `Λ` is the constant sheaf, which is the unit of the tensor product; and as
Mathlib's `CategoryTheory.Sheaf.H`, the group `Extⁿ(ℤ, F)` for the underlying abelian sheaf of `F`.
They are identified by `AlgebraicGeometry.Scheme.extUnitEquivEtaleH`, which is
`CategoryTheory.Sheaf.extUnitEquivH` for the étale site. In the first description the
cup product is `CategoryTheory.Abelian.Ext.cup`, by `CategoryTheory.Sheaf.extUnitEquivH_cup`.

## Main declarations

* `AlgebraicGeometry.Scheme.EtaleH F n`: the étale cohomology of a sheaf of `Λ`-modules.
* `AlgebraicGeometry.Scheme.extUnitEquivEtaleH`: the isomorphism `Extⁿ(Λ, F) ≃+ Hⁿ(X, F)`.
* `AlgebraicGeometry.Scheme.EtaleH.cup`: the cup product, a biadditive map.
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
scheme `X`, the biadditive map `Hⁱ(X, F) × Hʲ(X, G) → Hⁿ(X, F ⊗ G)` for `i + j = n`. This
abbreviates `CategoryTheory.Sheaf.H.cup` for the small étale site, whose lemmas apply to it: it is
natural in `F` and `G` by `CategoryTheory.Sheaf.H.map_cup_map`, and `Λ`-linear in each class by
`CategoryTheory.Sheaf.H.map_smul_cup` and `CategoryTheory.Sheaf.H.cup_map_smul`. -/
abbrev EtaleH.cup (F G : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) {i j n : ℕ}
    (h : i + j = n) : EtaleH.{t} F i →+ EtaleH.{t} G j →+ EtaleH.{t} (F ⊗ G) n :=
  Sheaf.H.cup.{u, t} F G h

namespace Hom

variable {Y : Scheme.{u}} [HasExt.{t'} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})] (f : X ⟶ Y)

/-- The pullback `Hⁿ(Y, F) → Hⁿ(X, f^* F)` on étale cohomology along a morphism of schemes
`f : X ⟶ Y`, where `f^* F` is the inverse image as a sheaf of `Λ`-modules. This abbreviates
`CategoryTheory.Sheaf.H.pullbackModule` for the base change functor between the small étale sites,
whose lemmas apply to it: it is natural in `F` by `CategoryTheory.Sheaf.H.pullbackModule_map`, and
`CategoryTheory.Sheaf.extUnitEquivH_mapExtPrecomp` describes it on the groups `Extⁿ(Λ, F)`. -/
abbrev etaleHPullback (F : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) (n : ℕ) :
    EtaleH.{t'} F n →+ EtaleH.{t} ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F) n :=
  Sheaf.H.pullbackModule (smallEtaleTopology X) f.smallEtaleBaseChange F n

/-- **Naturality of the cup product in the scheme.** For a morphism of schemes `f : X ⟶ Y` and
classes `x ∈ Hⁱ(Y, F)` and `y ∈ Hʲ(Y, G)`, the classes `f^* x ∪ f^* y` and `f^* (x ∪ y)` correspond
to each other under the isomorphism `f^* F ⊗ f^* G ≅ f^* (F ⊗ G)`. This is the form of
`CategoryTheory.Sheaf.H.cup_pullbackModule` for the monoidal functor `f^*`. -/
theorem etaleHPullback_cup {F G : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)} {i j n : ℕ}
    (h : i + j = n) (x : EtaleH.{t'} F i) (y : EtaleH.{t'} G j) :
    Sheaf.H.map ((sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map
        (Functor.LaxMonoidal.μ (f.smallEtalePullback (ModuleCat.{u} Λ)) F G)) n
        (EtaleH.cup _ _ h (f.etaleHPullback F i x) (f.etaleHPullback G j y) : EtaleH.{t} _ n) =
      f.etaleHPullback (F ⊗ G) n (EtaleH.cup F G h x y) := by
  have hμ : (sheafCompose (smallEtaleTopology X) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map
        (Functor.OplaxMonoidal.δ (f.smallEtalePullback (ModuleCat.{u} Λ)) F G) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map
        (Functor.LaxMonoidal.μ (f.smallEtalePullback (ModuleCat.{u} Λ)) F G) = 𝟙 _ := by
    rw [← Functor.map_comp, Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id]
  rw [Sheaf.H.cup_pullbackModule.{t', t, u, u}, Sheaf.H.map_apply, Sheaf.H.map_apply,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hμ, Ext.comp_mk₀_id]

end Hom

end AlgebraicGeometry.Scheme
