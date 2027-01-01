/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Endomorphism.SubOneComplex
public import TauCeti.CategoryTheory.Sites.SheafCohomology.CohomologyPresheafSequence.Linear

/-!
# The cohomology of the fixed subsheaf of an endomorphism

Let `F` be a sheaf of modules over a commutative ring `R` on a site, let `ψ` be an endomorphism of
`F` such that `ψ - 1` is an epimorphism, and let `V` be its kernel, so that there is a short exact
sequence

```text
0 ⟶ V ⟶ F ⟶ F ⟶ 0
```

with second map `ψ - 1`. Over an object `X` with `Hⁿ(X, F) = 0` for all `n > 0`, the cohomology of
`V` is that of the two-term complex of `R`-modules

```text
F(X) --(ψ - 1)--> F(X)
```

in degrees `0` and `1`, the complex `Module.End.subOneComplex` of the endomorphism `ψ` of `F(X)`: so
`H⁰(X, V) = ker (ψ - 1)`, `H¹(X, V) = coker (ψ - 1)` and the cohomology in degrees `≥ 2` vanishes.

The identification in degree `0` needs no hypothesis on `F`, and the one in degree `1` only that
`H¹(X, F) = 0`. Without this hypothesis the cokernel of `ψ - 1` still embeds in `H¹(X, V)`, by
`CategoryTheory.ShortComplex.ShortExact.ker_sectionClass`.

## Main definitions

* `CategoryTheory.Sheaf.sectionsEnd`: the endomorphism of `F(X)` given by `ψ`.
* `CategoryTheory.Sheaf.subOneComplexHomologyZeroIso`,
  `CategoryTheory.Sheaf.subOneComplexHomologyOneIso`: the identifications in degrees `0` and `1`.
* `CategoryTheory.Sheaf.subOneComplexHomologyIso`: the identification in every degree.

## Main results

* `CategoryTheory.Sheaf.subsingleton_H'_add_two`: the cohomology of `V` vanishes in degrees `≥ 2`.
* `CategoryTheory.Sheaf.subOneComplexHomologyIso_hom_naturality`: the identification is natural in
  morphisms that intertwine the endomorphisms.
-/

public section

open CategoryTheory Opposite

universe v

noncomputable section

namespace CategoryTheory.Sheaf

variable {C : Type v} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v}

section Ring

variable [Ring R]

/-- The endomorphism of the module of sections of `F` over `X` given by an endomorphism of `F`. -/
abbrev sectionsEnd {F : Sheaf J (ModuleCat.{v} R)} (ψ : F ⟶ F) (X : C) :
    Module.End R (F.obj.obj (op X)) :=
  (ψ.hom.app (op X)).hom

/-- On sections over `X`, the endomorphism `ψ - 𝟙 F` of sheaves is the endomorphism `ψ - 1`. -/
theorem sub_id_hom_app_hom {F : Sheaf J (ModuleCat.{v} R)} (ψ : F ⟶ F) (X : C) :
    ((ψ - 𝟙 F).hom.app (op X)).hom = sectionsEnd ψ X - 1 :=
  (rfl)

/-- A morphism of sheaves that intertwines two endomorphisms does so on sections. -/
theorem comp_sectionsEnd_eq {F G : Sheaf J (ModuleCat.{v} R)} {ψ : F ⟶ F} {ψ' : G ⟶ G}
    {f : F ⟶ G} (hf : ψ ≫ f = f ≫ ψ') (X : C) :
    (f.hom.app (op X)).hom ∘ₗ sectionsEnd ψ X = sectionsEnd ψ' X ∘ₗ (f.hom.app (op X)).hom :=
  congr(($(hf).hom.app (op X)).hom)

/-- A morphism `f : F ⟶ F'` that intertwines `ψ` with `ψ'`, and a morphism `g` compatible with it on
the kernels, as a morphism between the sequences `V ⟶ F ⟶ F` and `V' ⟶ F' ⟶ F'`. -/
abbrev subIdShortComplexHom {V F V' F' : Sheaf J (ModuleCat.{v} R)} {i : V ⟶ F} {ψ : F ⟶ F}
    {hi : i ≫ (ψ - 𝟙 F) = 0} {i' : V' ⟶ F'} {ψ' : F' ⟶ F'} {hi' : i' ≫ (ψ' - 𝟙 F') = 0}
    {f : F ⟶ F'} {g : V ⟶ V'} (hf : ψ ≫ f = f ≫ ψ') (hg : g ≫ i' = i ≫ f) :
    ShortComplex.mk i (ψ - 𝟙 F) hi ⟶ ShortComplex.mk i' (ψ' - 𝟙 F') hi' where
  τ₁ := g
  τ₂ := f
  τ₃ := f
  comm₁₂ := hg
  comm₂₃ := by simp [hf]

end Ring

variable [CommRing R] [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
  {V F : Sheaf J (ModuleCat.{v} R)} {i : V ⟶ F} {ψ : F ⟶ F} {hi : i ≫ (ψ - 𝟙 F) = 0}
  (hS : (ShortComplex.mk i (ψ - 𝟙 F) hi).ShortExact) (X : C)

/-- **Degree zero**: `H⁰(X, V)` is the cohomology in degree `0` of `F(X) --(ψ - 1)--> F(X)`. -/
-- Here and in degree one, the last map of the sequence is `ψ - 1` on sections by
-- `sub_id_hom_app_hom`, which holds by definition.
def subOneComplexHomologyZeroIso :
    ((sectionsEnd ψ X).subOneComplex (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology 0 ≅
      ModuleCat.of R
        (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} 0 X) :=
  (sectionsEnd ψ X).subOneComplexHomologyIso₀ _ ≪≫
    (hS.cohomologyZeroLinearEquivKer X).symm.toModuleIso

/-- **Degree one**: if `H¹(X, F) = 0`, then `H¹(X, V)` is the cohomology in degree `1` of
`F(X) --(ψ - 1)--> F(X)`. -/
def subOneComplexHomologyOneIso
    (h : Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} 1 X)) :
    ((sectionsEnd ψ X).subOneComplex (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology 1 ≅
      ModuleCat.of R
        (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} 1 X) :=
  (sectionsEnd ψ X).subOneComplexHomologyIso₁ _ ≪≫
    (hS.quotRangeLinearEquivCohomologyOne X h).toModuleIso

include hS in
/-- If `F` has no cohomology over `X` in positive degrees, then `V` has none in degrees `≥ 2`. -/
theorem subsingleton_H'_add_two
    (h : ∀ n : ℕ, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (n + 1) X))
    (n : ℕ) : Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} (n + 2) X) :=
  H'.subsingleton_X₁ (shortExact_map_sheafCompose_forget₂_moduleCat hS) X (n + 1) (h n) (h (n + 1))

/-- **The cohomology of the fixed subsheaf.** If `F` has no cohomology over `X` in positive degrees,
then `Hⁿ(X, V)` is the cohomology in degree `n` of the complex `F(X) --(ψ - 1)--> F(X)` in degrees
`0` and `1`. -/
def subOneComplexHomologyIso
    (h : ∀ n : ℕ, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (n + 1) X)) :
    ∀ n : ℕ, ((sectionsEnd ψ X).subOneComplex (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology n ≅
      ModuleCat.of R
        (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} n X)
  | 0 => subOneComplexHomologyZeroIso hS X
  | 1 => subOneComplexHomologyOneIso hS X (h 0)
  | n + 2 =>
    have := subsingleton_H'_add_two hS X h n
    ((sectionsEnd ψ X).isZero_subOneComplex_homology _ _ (by lia) (by lia)).iso
      (ModuleCat.isZero_of_subsingleton _)

/-- In degree `0`, `subOneComplexHomologyIso` is `subOneComplexHomologyZeroIso`. -/
theorem subOneComplexHomologyIso_zero
    (h : ∀ n : ℕ, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (n + 1) X)) :
    subOneComplexHomologyIso hS X h 0 = subOneComplexHomologyZeroIso hS X :=
  (rfl)

/-- In degree `1`, `subOneComplexHomologyIso` is `subOneComplexHomologyOneIso`. -/
theorem subOneComplexHomologyIso_one
    (h : ∀ n : ℕ, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (n + 1) X)) :
    subOneComplexHomologyIso hS X h 1 = subOneComplexHomologyOneIso hS X (h 0) :=
  (rfl)

/-- **Naturality.** Let `f : F ⟶ F'` intertwine `ψ` with `ψ'`, and let `g : V ⟶ V'` be the induced
morphism of kernels. Under `subOneComplexHomologyIso`, the map induced by `g` on cohomology is the
one induced by `f` on the cohomology of the two-term complexes. -/
theorem subOneComplexHomologyIso_hom_naturality {V' F' : Sheaf J (ModuleCat.{v} R)} {i' : V' ⟶ F'}
    {ψ' : F' ⟶ F'} {hi' : i' ≫ (ψ' - 𝟙 F') = 0}
    (hS' : (ShortComplex.mk i' (ψ' - 𝟙 F') hi').ShortExact) (f : F ⟶ F') (g : V ⟶ V')
    (hf : ψ ≫ f = f ≫ ψ') (hg : g ≫ i' = i ≫ f)
    (h : ∀ n : ℕ, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (n + 1) X))
    (h' : ∀ n : ℕ, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F').H'.{v} (n + 1) X)) :
    ∀ n : ℕ, HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (f.hom.app (op X)).hom (comp_sectionsEnd_eq hf X)) n ≫
        (subOneComplexHomologyIso hS' X h' n).hom =
      (subOneComplexHomologyIso hS X h n).hom ≫ ModuleCat.ofHom (cohomologyMapLinear g n X)
  | 0 => by
    have h₀ := Module.End.subOneComplexHomologyIso₀_hom_naturality
      (ComplexShape.up_mk (0 : ℤ) 1 rfl) _ (comp_sectionsEnd_eq hf X)
    have key : ModuleCat.ofHom ((f.hom.app (op X)).hom.restrict
          (Module.End.ker_sub_one_le_comap_of_comp_eq_comp (comp_sectionsEnd_eq hf X))) ≫
        (hS'.cohomologyZeroLinearEquivKer X).symm.toModuleIso.hom =
      (hS.cohomologyZeroLinearEquivKer X).symm.toModuleIso.hom ≫
        ModuleCat.ofHom (cohomologyMapLinear g 0 X) := by
      ext x
      refine (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext ?_)
      refine .trans ?_ (hS.coe_cohomologyZeroLinearEquivKer_cohomologyMapLinear hS'
        (subIdShortComplexHom hf hg) X _).symm
      exact congrArg _ (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ x).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (Category.assoc _ _ _).symm)))
  | 1 => by
    have h₁ := Module.End.subOneComplexHomologyIso₁_inv_naturality
      (ComplexShape.up_mk (0 : ℤ) 1 rfl) _ (comp_sectionsEnd_eq hf X)
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv] at h₁
    have key : ModuleCat.ofHom ((LinearMap.range (sectionsEnd ψ X - 1)).mapQ _
          (f.hom.app (op X)).hom
          (Module.End.range_sub_one_le_comap_of_comp_eq_comp (comp_sectionsEnd_eq hf X))) ≫
        (hS'.quotRangeLinearEquivCohomologyOne X (h' 0)).toModuleIso.hom =
      (hS.quotRangeLinearEquivCohomologyOne X (h 0)).toModuleIso.hom ≫
        ModuleCat.ofHom (cohomologyMapLinear g 1 X) :=
      ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun s ↦
        (hS'.quotRangeLinearEquivCohomologyOne_mk X (h' 0) _).trans
          ((LinearMap.congr_fun (hS.sectionClass_comp hS' (subIdShortComplexHom hf hg) X) s).trans
            (congrArg _ (hS.quotRangeLinearEquivCohomologyOne_mk X (h 0) s).symm))))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (Category.assoc _ _ _).symm)))
  | n + 2 =>
    (Module.End.isZero_subOneComplex_homology _ _ _ (by lia) (by lia)).eq_of_src _ _

end CategoryTheory.Sheaf
