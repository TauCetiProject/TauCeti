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
(`CategoryTheory.Sheaf.H`), and proves that it is bilinear, graded commutative, and natural in `F`
and `G`.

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
* `CategoryTheory.Sheaf.H.cup_comm`: graded commutativity.
* `CategoryTheory.Sheaf.H.map_smul_cup`, `CategoryTheory.Sheaf.H.cup_map_smul`: linearity over `Λ`.
* `CategoryTheory.Sheaf.H.mk₀_intToForgetUnit_cup`,
  `CategoryTheory.Sheaf.H.cup_mk₀_intToForgetUnit`: the class of `ℤ ⟶ Λ` is a unit.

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
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal] [HasExt.{t'} (Sheaf J AddCommGrpCat.{w})]
  [EnoughInjectives (Sheaf J (ModuleCat.{w} Λ))]

/-- **The cup product on the cohomology of sheaves of modules.** For sheaves of `Λ`-modules `F` and
`G`, the biadditive map `Hⁱ(F) × Hʲ(G) → Hⁿ(F ⊗ G)` for `i + j = n`. Under the isomorphisms
`Extⁿ(Λ, F) ≃+ Hⁿ(F)` it is `CategoryTheory.Abelian.Ext.cup`, by
`CategoryTheory.Sheaf.extUnitEquivH_cup`, where the groups `Extⁿ(Λ, F)` may be taken in any
universe. -/
def H.cup (F G : Sheaf J (ModuleCat.{w} Λ)) {i j n : ℕ} (h : i + j = n) :
    H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i →+
      H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j →+
      H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj (F ⊗ G)) n :=
  have := HasExt.standard (Sheaf J (ModuleCat.{w} Λ))
  AddEquiv.addMonoidHomCongr₂ (extUnitEquivH.{max u v (w + 1), t'} F i)
    (extUnitEquivH.{max u v (w + 1), t'} G j) (extUnitEquivH.{max u v (w + 1), t'} (F ⊗ G) n)
    (Ext.cupAddMonoidHom F G i j n h)

/-- The isomorphisms `Extⁿ(Λ, F) ≃+ Hⁿ(F)` are compatible with cup products, for the groups
`Extⁿ(Λ, F)` in any universe. -/
theorem extUnitEquivH_cup [HasExt.{t} (Sheaf J (ModuleCat.{w} Λ))]
    {F G : Sheaf J (ModuleCat.{w} Λ)} {i j n : ℕ}
    (x : Ext.{t} (𝟙_ _) F i) (y : Ext.{t} (𝟙_ _) G j) (h : i + j = n) :
    extUnitEquivH.{t, t'} (F ⊗ G) n (x.cup y h) =
      H.cup.{t'} F G h (extUnitEquivH.{t, t'} F i x) (extUnitEquivH.{t, t'} G j y) := by
  have := HasExt.standard (Sheaf J (ModuleCat.{w} Λ))
  rw [← extUnitEquivH_chgUniv.{max u v (w + 1), t, t'} (x.cup y h),
    ← extUnitEquivH_chgUniv.{max u v (w + 1), t, t'} x,
    ← extUnitEquivH_chgUniv.{max u v (w + 1), t, t'} y, Ext.chgUniv_cup,
    ← Ext.cupAddMonoidHom_apply]
  exact (AddEquiv.addMonoidHomCongr₂_apply_apply (extUnitEquivH.{max u v (w + 1), t'} F i)
    (extUnitEquivH.{max u v (w + 1), t'} G j) (extUnitEquivH.{max u v (w + 1), t'} (F ⊗ G) n)
    (Ext.cupAddMonoidHom F G i j n h) _ _).symm

variable {F F' G G' : Sheaf J (ModuleCat.{w} Λ)} {i j n : ℕ}

/-- **Naturality of the cup product in the coefficients.** For morphisms `f : F ⟶ F'` and
`g : G ⟶ G'` of sheaves of `Λ`-modules, `f_* x ∪ g_* y = (f ⊗ g)_* (x ∪ y)`. -/
theorem H.map_cup_map (f : F ⟶ F') (g : G ⟶ G') (h : i + j = n)
    (x : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i)
    (y : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.cup.{t'} F' G' h
        (H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map f) i x)
        (H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map g) j y) =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (f ⊗ₘ g)) n
        (H.cup.{t'} F G h x y) := by
  have := HasExt.standard (Sheaf J (ModuleCat.{w} Λ))
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} G j).surjective y
  rw [← extUnitEquivH_comp_mk₀, ← extUnitEquivH_comp_mk₀, ← extUnitEquivH_cup,
    ← extUnitEquivH_cup, ← extUnitEquivH_comp_mk₀, Ext.cup_naturality]

/-- **Graded commutativity of the cup product.** For `x ∈ Hⁱ(F)` and `y ∈ Hʲ(G)`, the braiding
`F ⊗ G ≅ G ⊗ F` sends `x ∪ y` to `(-1)^(i*j) • (y ∪ x)`. -/
theorem H.cup_comm (h : i + j = n)
    (x : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i)
    (y : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (β_ F G).hom) n
        (H.cup.{t'} F G h x y) =
      (i * j : ℤ).negOnePow • H.cup.{t'} G F ((add_comm j i).trans h) y x := by
  have := HasExt.standard (Sheaf J (ModuleCat.{w} Λ))
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} G j).surjective y
  rw [← extUnitEquivH_cup, ← extUnitEquivH_cup, ← extUnitEquivH_comp_mk₀, Ext.cup_comm,
    Units.smul_def, Units.smul_def, map_zsmul]

/-- The cup product is `Λ`-linear in the first class: multiplication by `r : Λ` on `F` corresponds
to multiplication by `r` on `F ⊗ G`. -/
theorem H.map_smul_cup (r : Λ) (h : i + j = n)
    (x : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i)
    (y : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.cup.{t'} F G h
        (H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (r • 𝟙 F)) i x)
        y =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (r • 𝟙 (F ⊗ G))) n
        (H.cup.{t'} F G h x y) := by
  have := HasExt.standard (Sheaf J (ModuleCat.{w} Λ))
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} G j).surjective y
  rw [← extUnitEquivH_smul, ← extUnitEquivH_cup, ← extUnitEquivH_cup, ← extUnitEquivH_smul,
    Ext.smul_cup]

/-- The cup product is `Λ`-linear in the second class: multiplication by `r : Λ` on `G` corresponds
to multiplication by `r` on `F ⊗ G`. -/
theorem H.cup_map_smul (r : Λ) (h : i + j = n)
    (x : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i)
    (y : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.cup.{t'} F G h x
        (H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (r • 𝟙 G)) j
          y) =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (r • 𝟙 (F ⊗ G))) n
        (H.cup.{t'} F G h x y) := by
  have := HasExt.standard (Sheaf J (ModuleCat.{w} Λ))
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} F i).surjective x
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} G j).surjective y
  rw [← extUnitEquivH_smul, ← extUnitEquivH_cup, ← extUnitEquivH_cup, ← extUnitEquivH_smul,
    Ext.cup_smul]

/-- **The unit class is a left unit for the cup product.** The class in `H⁰(Λ)` of the morphism
`ℤ ⟶ Λ` given by `1 ∈ Λ` satisfies `1 ∪ y = y`, up to the isomorphism `G ≅ Λ ⊗ G`. -/
@[simp]
theorem H.mk₀_intToForgetUnit_cup
    (y : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj G) j) :
    H.cup.{t'} (𝟙_ _) G (zero_add j) (Ext.mk₀ (intToForgetUnit J Λ)) y =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (λ_ G).inv) j
        y := by
  have := HasExt.standard (Sheaf J (ModuleCat.{w} Λ))
  obtain ⟨y, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} G j).surjective y
  have h := extUnitEquivH_mk₀.{max u v (w + 1), t'} (𝟙 (𝟙_ (Sheaf J (ModuleCat.{w} Λ))))
  rw [Functor.map_id, Category.comp_id] at h
  rw [← h, ← extUnitEquivH_cup, Ext.mk₀_cup, MonoidalCategory.id_whiskerRight, Category.comp_id,
    extUnitEquivH_comp_mk₀]

/-- **The unit class is a right unit for the cup product.** The class in `H⁰(Λ)` of the morphism
`ℤ ⟶ Λ` given by `1 ∈ Λ` satisfies `x ∪ 1 = x`, up to the isomorphism `F ≅ F ⊗ Λ`. -/
@[simp]
theorem H.cup_mk₀_intToForgetUnit
    (x : H.{t'} ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) i) :
    H.cup.{t'} F (𝟙_ _) (add_zero i) x (Ext.mk₀ (intToForgetUnit J Λ)) =
      H.map ((sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map (ρ_ F).inv) i
        x := by
  have := HasExt.standard (Sheaf J (ModuleCat.{w} Λ))
  obtain ⟨x, rfl⟩ := (extUnitEquivH.{max u v (w + 1), t'} F i).surjective x
  have h := extUnitEquivH_mk₀.{max u v (w + 1), t'} (𝟙 (𝟙_ (Sheaf J (ModuleCat.{w} Λ))))
  rw [Functor.map_id, Category.comp_id] at h
  rw [← h, ← extUnitEquivH_cup, Ext.cup_mk₀, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    extUnitEquivH_comp_mk₀]

end CategoryTheory.Sheaf
