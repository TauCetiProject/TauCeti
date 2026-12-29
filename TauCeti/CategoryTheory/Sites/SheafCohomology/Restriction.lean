/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-!
# Restricting cohomology classes of a site to its objects

Let `(D, K)` be a site with a terminal object `T`, and `F` an abelian sheaf on it. The cohomology
`Hⁿ(D, F) = Extⁿ(ℤ, F)` of the site is the cohomology `Hⁿ(T, F)` of `T`
(`CategoryTheory.Limits.IsTerminal.extUliftFreeYonedaSheafEquivH`), and a class restricts to every
object `V`: `CategoryTheory.Sheaf.H.restrict hT F n V : Hⁿ(D, F) →+ Hⁿ(V, F)` is precomposition
with `ℤ_V ⟶ ℤ_T ≅ ℤ`, where the cohomology of `V` is `Extⁿ(ℤ_V, F)` for the free abelian sheaf
`ℤ_V = TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor K V`. Its values are abelian groups in
any universe `max w v` above that of the morphisms of `D`, as for the big sites of a scheme.

Restricting to `V` and then along `i : W ⟶ V` is restricting to `W`
(`CategoryTheory.Sheaf.H.mk₀_uliftFreeYonedaSheafFunctor_map_comp_restrict`). Restriction
commutes with the maps induced by morphisms of coefficient sheaves
(`CategoryTheory.Sheaf.H.restrict_map`) and with connecting homomorphisms
(`CategoryTheory.Sheaf.H.restrict_δ`); in degree zero it is restriction of sections along
`V ⟶ T` (`CategoryTheory.Sheaf.H.extZeroUliftFreeYonedaSheafEquiv_restrict`). For a short exact
sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` and a global section `y` of `Q`, the class `δ y ∈ H¹(D, F)`
vanishes on `V` exactly when `y` lifts to a section of `I` over `V`
(`CategoryTheory.Sheaf.H.restrict_δ_zero_eq_zero_iff`). These are the statements through which a
class is shown to be locally trivial, that is, to vanish on the members of a covering of `T`.

## Main declarations

* `CategoryTheory.Sheaf.H.restrict`: the restriction `Hⁿ(D, F) ⟶ Hⁿ(V, F)`.
* `CategoryTheory.Sheaf.H.restrict_δ_zero_eq_zero_iff`: `δ y` vanishes on `V` exactly when the
  section `y` lifts to the middle term over `V`.

## References

* [Stacks Project, Section 21.7](https://stacks.math.columbia.edu/tag/01FU), *Locality of
  cohomology*, and Lemma 21.7.3 (01FW) for locally trivial classes.
-/

public section

open CategoryTheory Abelian Limits Opposite TauCeti.CategoryTheory

universe w' w v u₂

namespace CategoryTheory.Sheaf.H

variable {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{max w v}] [HasExt.{w'} (Sheaf K AddCommGrpCat.{max w v})]
  {T : D} (hT : IsTerminal T)

/-- **The restriction of a cohomology class to an object.** For a terminal object `T` of the site
`D` and an object `V`, the map `Hⁿ(D, F) ⟶ Hⁿ(V, F) = Extⁿ(ℤ_V, F)` given by precomposition with
`ℤ_V ⟶ ℤ_T ≅ ℤ`, where `ℤ_V` is the free abelian sheaf
`TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor K V`. Through the identification
`Hⁿ(T, F) ≅ Hⁿ(D, F)` (`CategoryTheory.Limits.IsTerminal.extUliftFreeYonedaSheafEquivH`) it is
restriction along `V ⟶ T`. -/
noncomputable def restrict (F : Sheaf K AddCommGrpCat.{max w v}) (n : ℕ) (V : D) :
    H.{w'} F n →+ Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} K).obj V) F n :=
  (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} K).map (hT.from V) ≫
    hT.uliftFreeYonedaSheafIsoConstant.hom)).precomp F (zero_add n)

lemma restrict_apply {F : Sheaf K AddCommGrpCat.{max w v}} {n : ℕ} (V : D) (x : H.{w'} F n) :
    restrict hT F n V x = (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} K).map (hT.from V) ≫
      hT.uliftFreeYonedaSheafIsoConstant.hom)).comp x (zero_add n) :=
  (rfl)

/-- Restriction to `V` is the restriction from `Hⁿ(T, F)` along `V ⟶ T`, through the
identification `Hⁿ(T, F) ≅ Hⁿ(D, F)`. -/
lemma restrict_extUliftFreeYonedaSheafEquivH {F : Sheaf K AddCommGrpCat.{max w v}} {n : ℕ}
    (V : D) (x : Ext.{w'} ((uliftFreeYonedaSheafFunctor.{w} K).obj T) F n) :
    restrict hT F n V (hT.extUliftFreeYonedaSheafEquivH F n x) =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} K).map (hT.from V))).comp x (zero_add n) := by
  rw [restrict_apply, IsTerminal.extUliftFreeYonedaSheafEquivH_apply, Ext.mk₀_comp_mk₀_assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Restricting to `V` and then along `i : W ⟶ V` is restricting to `W`. -/
@[simp]
lemma mk₀_uliftFreeYonedaSheafFunctor_map_comp_restrict {F : Sheaf K AddCommGrpCat.{max w v}}
    {n : ℕ} {V W : D} (i : W ⟶ V) (x : H.{w'} F n) :
    (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} K).map i)).comp (restrict hT F n V x)
      (zero_add n) = restrict hT F n W x := by
  rw [restrict_apply, restrict_apply, Ext.mk₀_comp_mk₀_assoc, ← Category.assoc, ← Functor.map_comp,
    hT.hom_ext (i ≫ hT.from V) (hT.from W)]

/-- Restriction commutes with the maps induced by morphisms of coefficient sheaves. -/
lemma restrict_map {F G : Sheaf K AddCommGrpCat.{max w v}} (g : F ⟶ G) {n : ℕ} (V : D)
    (x : H.{w'} F n) :
    restrict hT G n V (H.map g n x) = (restrict hT F n V x).comp (Ext.mk₀ g) (add_zero n) := by
  rw [restrict_apply, restrict_apply, H.map_apply, Ext.comp_assoc_of_third_deg_zero]

/-- Restriction commutes with the connecting homomorphisms of a short exact sequence. -/
lemma restrict_δ {S : ShortComplex (Sheaf K AddCommGrpCat.{max w v})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (V : D) (x : H.{w'} S.X₃ n₀) :
    restrict hT S.X₁ n₁ V (H.δ hS n₀ n₁ h x) = (restrict hT S.X₃ n₀ V x).comp hS.extClass h := by
  rw [restrict_apply, restrict_apply, δ_apply, Ext.comp_assoc _ _ _ (zero_add n₀) h (by lia)]

/-- In degree zero, restriction to `V` is the restriction of sections along `V ⟶ T`. -/
@[simp]
lemma extZeroUliftFreeYonedaSheafEquiv_restrict (F : Sheaf K AddCommGrpCat.{max w v}) (V : D)
    (x : H.{w'} F 0) :
    extZeroUliftFreeYonedaSheafEquiv F V (restrict hT F 0 V x) =
      F.obj.map (hT.from V).op (H.equiv₀ F hT x) := by
  obtain ⟨y, rfl⟩ := (hT.extUliftFreeYonedaSheafEquivH F 0).surjective x
  rw [restrict_extUliftFreeYonedaSheafEquivH, extZeroUliftFreeYonedaSheafEquiv_naturality_left,
    IsTerminal.equiv₀_extUliftFreeYonedaSheafEquivH]

/-- **`δ y` vanishes on `V` exactly when `y` lifts over `V`.** For a short exact sequence
`0 ⟶ F ⟶ I ⟶ Q ⟶ 0` and a global section `y` of `Q`, the restriction to `V` of
`δ y ∈ H¹(D, F)` vanishes if and only if the restriction of `y` to `V` is the image of a section
of `I` over `V`. -/
lemma restrict_δ_zero_eq_zero_iff {S : ShortComplex (Sheaf K AddCommGrpCat.{max w v})}
    (hS : S.ShortExact) (V : D) (y : H.{w'} S.X₃ 0) :
    restrict hT S.X₁ 1 V (H.δ hS 0 1 rfl y) = 0 ↔
      ∃ t, S.g.hom.app (op V) t = S.X₃.obj.map (hT.from V).op (H.equiv₀ S.X₃ hT y) := by
  obtain ⟨a, ha⟩ := (Ext.mk₀_bijective _ _).2 (restrict hT S.X₃ 0 V y)
  -- the section of `S.X₃` over `V` given by `a` is the restriction of `y`
  have hay : uliftFreeYonedaSheafSectionsEquiv K V S.X₃ a =
      S.X₃.obj.map (hT.from V).op (H.equiv₀ S.X₃ hT y) := by
    rw [← extZeroUliftFreeYonedaSheafEquiv_restrict, ← ha, extZeroUliftFreeYonedaSheafEquiv_apply,
      Ext.addEquiv₀_mk₀]
  rw [restrict_δ, ← ha, hS.mk₀_comp_extClass_eq_zero_iff, ← hay]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨uliftFreeYonedaSheafSectionsEquiv K V S.X₂ b,
      (uliftFreeYonedaSheafSectionsEquiv_naturality_right K b S.g).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨(uliftFreeYonedaSheafSectionsEquiv K V S.X₂).symm t,
      (uliftFreeYonedaSheafSectionsEquiv K V S.X₃).injective ?_⟩
    rw [uliftFreeYonedaSheafSectionsEquiv_naturality_right, AddEquiv.apply_symm_apply, ht]

end CategoryTheory.Sheaf.H
