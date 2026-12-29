/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cohomology
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Tensor
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.CupProduct
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.Pullback.CupProduct

/-!
# The cup product on étale cohomology

Let `X` be a scheme and `Λ` a commutative ring. For étale sheaves of `Λ`-modules `F` and `G` on `X`
this file defines the cup product
`Hⁱ(X, F) × Hʲ(X, G) → Hⁱ⁺ʲ(X, F ⊗ G)`, where `F ⊗ G` is the tensor product of sheaves of
`Λ`-modules, and proves that it is natural in `X`. No condition is imposed on `X` or `Λ`. The cup
product is the case of the small étale site of `CategoryTheory.Sheaf.H.cup`, which is defined on
sites with sheafification compatible with tensor products and enough injective sheaves of modules.
Its bilinearity and its naturality in `F` and `G` are proved there.

The étale cohomology `Hⁿ(X, F)`, which is `AlgebraicGeometry.Scheme.EtaleH F n`, has two
descriptions: as `Extⁿ(Λ, F)` in étale sheaves of `Λ`-modules, where `Λ` is the constant sheaf,
which is the unit of the tensor product; and as Mathlib's `CategoryTheory.Sheaf.H`, the group
`Extⁿ(ℤ, F)` for the underlying abelian sheaf of `F`. They are identified by the isomorphism
`CategoryTheory.Sheaf.extUnitEquivH F n`. In the first description the cup product is
`CategoryTheory.Abelian.Ext.cup`, by `CategoryTheory.Sheaf.extUnitEquivH_cup`.

## Main declarations

* `AlgebraicGeometry.Scheme.EtaleH.cup`: the cup product, a biadditive map.
* `AlgebraicGeometry.Scheme.Hom.etaleHPullback_cup`: compatibility of cup products with
  the pullback `AlgebraicGeometry.Scheme.Hom.etaleHPullback` along a morphism of schemes.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

universe t t' u

open CategoryTheory Limits MonoidalCategory Abelian AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]
  [HasExt.{t} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]

/-- **The cup product on étale cohomology.** For étale sheaves of `Λ`-modules `F` and `G` on a
scheme `X`, the biadditive map `Hⁱ(X, F) × Hʲ(X, G) → Hⁿ(X, F ⊗ G)` for `i + j = n`. This
abbreviates `CategoryTheory.Sheaf.H.cup` for the small étale site, whose lemmas apply to it: it is
natural in `F` and `G` by `CategoryTheory.Sheaf.H.map_cup_map`, graded commutative by
`CategoryTheory.Sheaf.H.cup_comm`, `Λ`-linear in each class by
`CategoryTheory.Sheaf.H.map_smul_cup` and `CategoryTheory.Sheaf.H.cup_map_smul`, and has a two-sided
unit by `CategoryTheory.Sheaf.H.mk₀_intToForgetUnit_cup` and
`CategoryTheory.Sheaf.H.cup_mk₀_intToForgetUnit`. -/
abbrev EtaleH.cup (F G : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) {i j n : ℕ}
    (h : i + j = n) : EtaleH.{t} F i →+ EtaleH.{t} G j →+ EtaleH.{t} (F ⊗ G) n :=
  Sheaf.H.cup.{t} F G h

namespace Hom

variable {Y : Scheme.{u}} [HasExt.{t'} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})] (f : X ⟶ Y)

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
  rw [Sheaf.H.cup_pullbackModule.{t', t}, Sheaf.H.map_apply, Sheaf.H.map_apply,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hμ, Ext.comp_mk₀_id]

end Hom

end AlgebraicGeometry.Scheme
