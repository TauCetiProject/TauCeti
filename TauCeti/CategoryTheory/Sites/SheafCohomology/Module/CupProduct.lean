/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Equiv.Congr
public import TauCeti.Algebra.Homology.Monoidal.KFlat.ExtCup
public import TauCeti.CategoryTheory.Sites.Monoidal.KFlat
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module.Ext

/-!
# The cup product on the cohomology of sheaves of modules

Let `Λ` be a commutative ring and `(C, J)` a site. For sheaves of `Λ`-modules `F` and `G` this file
defines the cup product `Hⁱ(F) × Hʲ(G) → Hⁱ⁺ʲ(F ⊗ G)`, where `F ⊗ G` is the tensor product of
sheaves of `Λ`-modules and `Hⁿ(F)` is the cohomology of the underlying abelian sheaf of `F`
(`CategoryTheory.Sheaf.H`), and proves that it is bilinear and natural in `F` and `G`.

On the groups `Extⁿ(Λ, F)`, computed in sheaves of `Λ`-modules, the cup product is
`CategoryTheory.Abelian.Ext.cup`: the cup product with values in the derived tensor product followed
by the map to the tensor product. It is transported along the isomorphisms
`Extⁿ(Λ, F) ≃+ Hⁿ(F)` of `CategoryTheory.Sheaf.extUnitEquivH`.

The conditions on the site are those of that isomorphism: sheafification exists and is compatible
with tensor products, and there are enough injective sheaves of modules. The site may be large, like
the small étale site of a scheme.

## Main declarations

* `CategoryTheory.Sheaf.H.cup`: the cup product, a biadditive map.
* `CategoryTheory.Sheaf.extUnitEquivH_cup`: its description on `Extⁿ(Λ, F)`.
* `CategoryTheory.Sheaf.H.map_cup_map`: naturality in `F` and `G`.
* `CategoryTheory.Sheaf.H.map_smul_cup`, `CategoryTheory.Sheaf.H.cup_map_smul`: linearity over `Λ`.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Abelian

universe t t' w v u

namespace CategoryTheory.Sheaf

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {Λ : Type w} [CommRing Λ]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify J (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal] [HasExt.{t} (Sheaf J (ModuleCat.{w} Λ))]
  [HasExt.{t'} (Sheaf J AddCommGrpCat.{w})] [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))]

/-- **The cup product on the cohomology of sheaves of modules.** For sheaves of `Λ`-modules `F` and
`G`, the biadditive map `Hⁱ(F) × Hʲ(G) → Hⁿ(F ⊗ G)` for `i + j = n`. Under the isomorphisms
`Extⁿ(Λ, F) ≃+ Hⁿ(F)` it is `CategoryTheory.Abelian.Ext.cup`, by
`CategoryTheory.Sheaf.extUnitEquivH_cup`. The universe `t` is that of the groups `Extⁿ(Λ, F)` used
in the construction. -/
def H.cup (F G : Sheaf J (ModuleCat.{w} Λ)) {i j n : ℕ} (h : i + j = n) :
    H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i →+
      H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j →+
      H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj (F ⊗ G)) n :=
  AddEquiv.addMonoidHomCongr₂ (extUnitEquivH.{t, t'} F i) (extUnitEquivH.{t, t'} G j)
    (extUnitEquivH.{t, t'} (F ⊗ G) n) (Ext.cupAddMonoidHom F G i j n h)

/-- The isomorphisms `Extⁿ(Λ, F) ≃+ Hⁿ(F)` are compatible with cup products. -/
theorem extUnitEquivH_cup {F G : Sheaf J (ModuleCat.{w} Λ)} {i j n : ℕ}
    (x : Ext.{t} (𝟙_ _) F i) (y : Ext.{t} (𝟙_ _) G j) (h : i + j = n) :
    extUnitEquivH.{t, t'} (F ⊗ G) n (x.cup y h) =
      H.cup.{t, t'} F G h (extUnitEquivH.{t, t'} F i x) (extUnitEquivH.{t, t'} G j y) :=
  (congrArg (extUnitEquivH.{t, t'} (F ⊗ G) n) (Ext.cupAddMonoidHom_apply x y h)).symm.trans
    (AddEquiv.addMonoidHomCongr₂_apply_apply (extUnitEquivH.{t, t'} F i)
      (extUnitEquivH.{t, t'} G j) (extUnitEquivH.{t, t'} (F ⊗ G) n)
      (Ext.cupAddMonoidHom F G i j n h) x y).symm

variable {F F' G G' : Sheaf J (ModuleCat.{w} Λ)} {i j n : ℕ}

/-- **Naturality of the cup product in the coefficients.** For morphisms `f : F ⟶ F'` and
`g : G ⟶ G'` of sheaves of `Λ`-modules, `f_* x ∪ g_* y = (f ⊗ g)_* (x ∪ y)`. -/
theorem H.map_cup_map (f : F ⟶ F') (g : G ⟶ G') (h : i + j = n)
    (x : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i)
    (y : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.cup.{t, t'} F' G' h
        (H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map f) i x)
        (H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map g) j y) =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (f ⊗ₘ g)) n
        (H.cup.{t, t'} F G h x y) := by
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{t, t'} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{t, t'} G j).surjective y
  rw [← extUnitEquivH_comp_mk₀, ← extUnitEquivH_comp_mk₀, ← extUnitEquivH_cup,
    ← extUnitEquivH_cup, ← extUnitEquivH_comp_mk₀, Ext.cup_naturality]

/-- The cup product is `Λ`-linear in the first class: multiplication by `r : Λ` on `F` corresponds
to multiplication by `r` on `F ⊗ G`. -/
theorem H.map_smul_cup (r : Λ) (h : i + j = n)
    (x : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i)
    (y : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.cup.{t, t'} F G h
        (H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (r • 𝟙 F)) i x)
        y =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (r • 𝟙 (F ⊗ G))) n
        (H.cup.{t, t'} F G h x y) := by
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{t, t'} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{t, t'} G j).surjective y
  rw [← extUnitEquivH_smul, ← extUnitEquivH_cup, ← extUnitEquivH_cup, ← extUnitEquivH_smul,
    Ext.smul_cup]

/-- The cup product is `Λ`-linear in the second class: multiplication by `r : Λ` on `G` corresponds
to multiplication by `r` on `F ⊗ G`. -/
theorem H.cup_map_smul (r : Λ) (h : i + j = n)
    (x : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i)
    (y : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.cup.{t, t'} F G h x
        (H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (r • 𝟙 G)) j
          y) =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (r • 𝟙 (F ⊗ G))) n
        (H.cup.{t, t'} F G h x y) := by
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{t, t'} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{t, t'} G j).surjective y
  rw [← extUnitEquivH_smul, ← extUnitEquivH_cup, ← extUnitEquivH_cup, ← extUnitEquivH_smul,
    Ext.cup_smul]

end CategoryTheory.Sheaf
