/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.KoszulComplex.Basic
public import TauCeti.Algebra.Homology.ChainComplex.Exact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Augmentations of the Koszul complex

Let `R` be a sheaf of commutative rings on a site, `φ : M ⟶ R` a morphism of sheaves of modules and
`ε : R ⟶ N` a morphism with `φ ≫ ε = 0`. Since `⋀⁰ M ≅ R` and the first Koszul differential is `φ`,
the morphism `ε` augments the Koszul complex:

`⋯ ⟶ ⋀² M ⟶ ⋀¹ M ⟶ ⋀⁰ M ⟶ N`.

This augmented complex is exact, that is, the Koszul complex of `φ` is a resolution of `N`, if the
Koszul complex is exact in positive degrees and `M ⟶ R ⟶ N ⟶ 0` is exact. On a scheme the main
example is the restriction `ε : 𝒪_X ⟶ i_* 𝒪_Z` to a closed subscheme on which `φ` vanishes.

## Main declarations

* `SheafOfModules.koszulComplex.augmentation`: the chain map from the Koszul complex of `φ` to `N`
  in degree zero.
* `SheafOfModules.koszulComplex.map_comp_augmentation` and
  `SheafOfModules.koszulComplex.augmentation_comp_single₀_map`: it is natural in `M` and in `N`.
* `SheafOfModules.koszulComplex.quasiIso_augmentation`: it is a quasi-isomorphism if the Koszul
  complex is exact in positive degrees and `M ⟶ R ⟶ N ⟶ 0` is exact.
-/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v₁ u₁

noncomputable section

namespace SheafOfModules.koszulComplex

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {R : Sheaf J CommRingCat.{u}} {M M' N N' : SheafOfModules.{u} (ringCatSheaf R)}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (φ : M ⟶ unit (ringCatSheaf R)) (ε : unit (ringCatSheaf R) ⟶ N)

private theorem koszulDifferential_zero_comp_eq_zero (hε : φ ≫ ε = 0) :
    koszulDifferential φ 0 ≫ (exteriorPowerZeroIso R).hom.app M ≫ ε = 0 := by
  rw [koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app_assoc, hε, Limits.comp_zero]

/-- The augmentation of the Koszul complex of `φ : M ⟶ R` given by a morphism `ε : R ⟶ N` with
`φ ≫ ε = 0`: the chain map to `N` in degree zero which is `⋀⁰ M ≅ R ⟶ N` there. -/
def augmentation (hε : φ ≫ ε = 0) :
    koszulComplex φ ⟶ (ChainComplex.single₀ (SheafOfModules.{u} (ringCatSheaf R))).obj N :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨(exteriorPowerZeroIso R).hom.app M ≫ ε, by
      rw [koszulComplex_d]
      -- The terms of the Koszul complex are the exterior powers by definition.
      exact koszulDifferential_zero_comp_eq_zero φ ε hε⟩

/-- In degree zero the augmentation is `⋀⁰ M ≅ R ⟶ N`. -/
@[simp]
theorem augmentation_f_zero (hε : φ ≫ ε = 0) :
    (augmentation φ ε hε).f 0 = (exteriorPowerZeroIso R).hom.app M ≫ ε :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- In positive degrees the augmentation is zero. It is not a `simp` lemma, since
`HomologicalComplex.Hom.to_single_f_eq_zero` already proves it. -/
theorem augmentation_f_succ (hε : φ ≫ ε = 0) (n : ℕ) : (augmentation φ ε hε).f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ _ _ _ n.succ_ne_zero).eq_of_tgt _ _

/-- The augmentation is natural in `M`. -/
@[reassoc (attr := simp)]
theorem map_comp_augmentation {φ : M ⟶ unit (ringCatSheaf R)} {ψ : M' ⟶ unit (ringCatSheaf R)}
    (g : M ⟶ M') (h : g ≫ ψ = φ) (hε : ψ ≫ ε = 0) :
    map g h ≫ augmentation ψ ε hε =
      augmentation φ ε (by rw [← h, Category.assoc, hε, Limits.comp_zero]) := by
  refine HomologicalComplex.to_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, map_f, augmentation_f_zero, augmentation_f_zero]
  have h₀ := (exteriorPowerZeroIso R).hom.naturality_assoc g ε
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at h₀
  -- The terms of the Koszul complexes are the exterior powers by definition.
  exact h₀

/-- The augmentation is natural in `N`. -/
@[reassoc (attr := simp)]
theorem augmentation_comp_single₀_map (hε : φ ≫ ε = 0) (g : N ⟶ N') :
    augmentation φ ε hε ≫ (ChainComplex.single₀ _).map g =
      augmentation φ (ε ≫ g) (by rw [← Category.assoc, hε, Limits.zero_comp]) := by
  refine HomologicalComplex.to_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, augmentation_f_zero, augmentation_f_zero,
    ChainComplex.single₀_map_f_zero]
  -- The terms of the two complexes in degree zero are `⋀⁰ M` and `N` by definition.
  exact Category.assoc _ _ _

/-- **Koszul resolutions.** If the Koszul complex of `φ : M ⟶ R` is exact in positive degrees and
`M ⟶ R ⟶ N ⟶ 0` is exact, then the Koszul complex is a resolution of `N`. -/
theorem quasiIso_augmentation [Epi ε] (hε : φ ≫ ε = 0) (h₀ : (ShortComplex.mk φ ε hε).Exact)
    (h : ∀ n, (koszulComplex φ).ExactAt (n + 1)) : QuasiIso (augmentation φ ε hε) := by
  -- Under `⋀¹ M ≅ M` and `⋀⁰ M ≅ R` the first differential is `φ`.
  have h₁ : (ShortComplex.mk _ _ (koszulDifferential_zero_comp_eq_zero φ ε hε)).Exact :=
    (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₂ := ShortComplex.mk φ ε hε)
      ((exteriorPowerOneIso R).app M) ((exteriorPowerZeroIso R).app M) (Iso.refl N)
      (koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app φ).symm
      (Category.comp_id _).symm)).2 h₀
  -- The terms of the Koszul complex are the exterior powers by definition.
  have : Epi (X := (koszulComplex φ).X 0) ((exteriorPowerZeroIso R).hom.app M ≫ ε) :=
    epi_comp ((exteriorPowerZeroIso R).hom.app M) ε
  exact ChainComplex.quasiIso_toSingle₀Equiv_symm (koszulComplex φ) _ _
    (ChainComplex.of_exact_d_one_zero _ _ (koszulDifferential_comp_koszulDifferential φ) _ _ h₁) h

end SheafOfModules.koszulComplex
