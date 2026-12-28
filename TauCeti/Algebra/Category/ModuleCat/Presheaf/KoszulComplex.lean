/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.SectionsFunctional
public import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# The Koszul complex of a morphism from a presheaf of modules to the unit

Let `R` be a presheaf of commutative rings on a category and `M` a presheaf of `R`-modules. A
morphism `φ : M ⟶ R` gives a linear functional `sectionsFunctional φ X` on the sections of `M` over
each object `X`, and these functionals commute with restriction. Their Koszul complexes
`TauCeti.koszulComplex` are therefore the sections of a complex of presheaves of modules

`⋯ ⟶ ⋀² M ⟶ ⋀¹ M ⟶ ⋀⁰ M`,

the Koszul complex of `φ`. For a morphism from a sheaf of modules to the structure sheaf,
`SheafOfModules.koszulComplex` is built by sheafifying the differential constructed here for the
underlying presheaves.

## Main declarations

* `PresheafOfModulesOfCommRing.koszulDifferential φ n`: the differential `⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M`, which is
  `TauCeti.koszulDifferential` on sections and is computed on wedges by
  `koszulDifferential_app_mk`. The first differential is `φ`
  (`koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app`), and the differentials are natural
  in `M` and `φ` (`exteriorPower_map_comp_koszulDifferential`).
* `PresheafOfModulesOfCommRing.koszulComplex φ`: the Koszul complex, as an `ℕ`-indexed chain
  complex, functorial through `koszulComplex.map` and `koszulComplex.mapIso`.

## References

* [The Stacks Project, Lemma 15.29.3](https://stacks.math.columbia.edu/tag/0624), for functoriality
  over a ring.

The interface follows `TauCeti.koszulComplex`. Adapted from Richard Eager's unpublished Lean
formalization of Grassmannians (`Grassmannians.GeometricTechnique.SheafKoszul`, and `SheafExact` for
the first differential), where the complex is constructed for sheaves of modules on a scheme.
-/

public section

open CategoryTheory

universe u v w

noncomputable section

namespace PresheafOfModulesOfCommRing

variable {C : Type v} [Category.{w} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {M N P : PresheafOfModulesOfCommRing.{u} R}

section Differential

variable (φ : M ⟶ unit R)

/-- The Koszul differential `⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M` of a morphism `φ` from `M` to the unit presheaf of
modules: on sections over `X` it is the Koszul differential of `sectionsFunctional φ X`. -/
def koszulDifferential (n : ℕ) : (exteriorPower (n + 1)).obj M ⟶ (exteriorPower n).obj M :=
  homMk (fun X ↦ ModuleCat.ofHom (TauCeti.koszulDifferential (sectionsFunctional φ X) n))
    (fun {X Y} f ↦ ModuleCat.exteriorPower.hom_ext (by
      ext m
      -- Composites act on sections by definition, and `ModuleCat.exteriorPower.mk` is
      -- `exteriorPower.ιMulti` by definition, so both sides expand to sums of deletions.
      refine ((congrArg (TauCeti.koszulDifferential (sectionsFunctional φ Y) n)
        (exteriorPower_obj_map_mk (n + 1) M f m)).trans
          (TauCeti.koszulDifferential_ιMulti _ n _)).trans ?_
      refine Eq.trans ?_ ((congrArg (((exteriorPower n).obj M).map f)
        (TauCeti.koszulDifferential_ιMulti _ n m)).trans (map_sum _ _ _)).symm
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      -- Restrict the coefficient and the wedge separately.
      refine Eq.trans ?_ (PresheafOfModules.map_smul ((exteriorPower n).obj M) f _ _).symm
      refine congrArg₂ (· • ·) ?_ (exteriorPower_obj_map_mk n M f (i.removeNth m)).symm
      rw [sectionsFunctional_map]
      exact ((map_mul (R.map f).hom _ _).trans (by simp)).symm))

/-- On sections, the Koszul differential is that of the functional `sectionsFunctional φ X`. -/
-- Not `@[simp]`: it would rewrite the left-hand side of `koszulDifferential_app_mk`.
lemma koszulDifferential_app (n : ℕ) (X : Cᵒᵖ) :
    (koszulDifferential φ n).app X =
      ModuleCat.ofHom (TauCeti.koszulDifferential (sectionsFunctional φ X) n) :=
  (rfl)

/-- The Koszul differential of a wedge of sections is the alternating sum of deletions:
`d(m₀ ∧ ⋯ ∧ mₙ) = ∑ᵢ (-1) ^ i φ(mᵢ) m₀ ∧ ⋯ ∧ m̂ᵢ ∧ ⋯ ∧ mₙ`. -/
@[simp]
lemma koszulDifferential_app_mk (n : ℕ) (X : Cᵒᵖ) (m : Fin (n + 1) → M.obj X) :
    dsimp% only [Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((koszulDifferential φ n).app X (ModuleCat.exteriorPower.mk (M := M.obj X) m) =
      ∑ i : Fin (n + 1), ((-1 : R.obj X) ^ (i : ℕ) * sectionsFunctional φ X (m i)) •
        (ModuleCat.exteriorPower.mk (i.removeNth m) : (M.obj X).exteriorPower n)) := by
  rw [koszulDifferential_app]
  -- `ModuleCat.exteriorPower.mk` is `exteriorPower.ιMulti` by definition.
  exact TauCeti.koszulDifferential_ιMulti _ n m

/-- The Koszul differential squares to zero. -/
@[reassoc (attr := simp)]
lemma koszulDifferential_comp_koszulDifferential (n : ℕ) :
    koszulDifferential φ (n + 1) ≫ koszulDifferential φ n = 0 := by
  ext X : 1
  rw [PresheafOfModules.comp_app, koszulDifferential_app, koszulDifferential_app]
  -- Composition of morphisms of modules is composition of linear maps by definition.
  exact ModuleCat.hom_ext
    (TauCeti.koszulDifferential_comp_koszulDifferential (sectionsFunctional φ X) n)

/-- **The first Koszul differential is `φ`**: under the identifications `⋀⁰ M ≅ R` and
`⋀¹ M ≅ M`, the differential `⋀¹ M ⟶ ⋀⁰ M` is `φ`. -/
@[reassoc (attr := simp)]
lemma koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app :
    koszulDifferential φ 0 ≫ (exteriorPowerZeroIso R).hom.app M =
      (exteriorPowerOneIso R).hom.app M ≫ φ := by
  ext X : 1
  rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app, koszulDifferential_app,
    exteriorPowerZeroIso_hom_app_app, exteriorPowerOneIso_hom_app_app]
  -- `ModuleCat.exteriorPower.iso₀` and `iso₁` are `zeroEquiv` and `oneEquiv` by definition.
  exact ModuleCat.hom_ext
    ((TauCeti.zeroEquiv_comp_koszulDifferential_zero (sectionsFunctional φ X)).trans
      (congrArg (· ∘ₗ _) (sectionsFunctional_def φ X)))

variable {φ} in
/-- The Koszul differential is natural: if `g ≫ ψ = φ`, then the exterior powers of `g` intertwine
the Koszul differentials of `φ` and `ψ`. -/
@[reassoc]
lemma exteriorPower_map_comp_koszulDifferential {ψ : N ⟶ unit R} {g : M ⟶ N} (h : g ≫ ψ = φ)
    (n : ℕ) :
    (exteriorPower (n + 1)).map g ≫ koszulDifferential ψ n =
      koszulDifferential φ n ≫ (exteriorPower n).map g := by
  subst h
  ext X : 1
  rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app, koszulDifferential_app,
    koszulDifferential_app, exteriorPower_map_app, exteriorPower_map_app]
  -- `ModuleCat.exteriorPower.map` is `exteriorPower.map` on linear maps by definition.
  exact ModuleCat.hom_ext
    (TauCeti.koszulDifferential_comp_map _ (sectionsFunctional_comp g ψ X).symm n)

end Differential

/-- The **Koszul complex** `K(φ)` of a morphism `φ` from a presheaf of modules `M` to the unit: the
`ℕ`-indexed chain complex with `K(φ)ₙ = ⋀ⁿ M` and differential `koszulDifferential φ`.

The body is exposed so that the terms of the complex are definitionally the exterior powers, as the
types in `koszulComplex_d` and `koszulComplex.map_f` require. -/
@[expose] def koszulComplex (φ : M ⟶ unit R) :
    ChainComplex (PresheafOfModulesOfCommRing.{u} R) ℕ :=
  ChainComplex.of (fun n ↦ (exteriorPower n).obj M) (koszulDifferential φ)
    (koszulDifferential_comp_koszulDifferential φ)

/-- The terms of the Koszul complex are the exterior powers. -/
@[simp]
lemma koszulComplex_X (φ : M ⟶ unit R) (n : ℕ) :
    (koszulComplex φ).X n = (exteriorPower n).obj M :=
  (rfl)

/-- The differential of the Koszul complex is the Koszul differential. -/
-- Not `@[simp]`: it would rewrite inside composites that `HomologicalComplex.d_comp_d` simplifies.
lemma koszulComplex_d (φ : M ⟶ unit R) (n : ℕ) :
    (koszulComplex φ).d (n + 1) n = koszulDifferential φ n :=
  ChainComplex.of_d (fun n ↦ (exteriorPower n).obj M) (koszulDifferential φ) n

namespace koszulComplex

variable {φ : M ⟶ unit R} {ψ : N ⟶ unit R} {χ : P ⟶ unit R}

/-- The chain map `K(φ) ⟶ K(ψ)` induced by a morphism `g : M ⟶ N` with `g ≫ ψ = φ`: in degree `n`
it is `⋀ⁿ g`. -/
def map (g : M ⟶ N) (h : g ≫ ψ = φ) : koszulComplex φ ⟶ koszulComplex ψ :=
  ChainComplex.ofHom (fun n ↦ (exteriorPower n).map g) fun n ↦ by
    rw [koszulComplex_d, koszulComplex_d]
    exact exteriorPower_map_comp_koszulDifferential h n

/-- In degree `n`, the chain map induced by `g` is `⋀ⁿ g`. -/
@[simp]
lemma map_f (g : M ⟶ N) (h : g ≫ ψ = φ) (n : ℕ) : (map g h).f n = (exteriorPower n).map g :=
  (rfl)

/-- The identity of `M` induces the identity of `K(φ)`. -/
@[simp]
lemma map_id : map (𝟙 M) (Category.id_comp φ) = 𝟙 (koszulComplex φ) := by
  ext n : 1
  rw [map_f, HomologicalComplex.id_f]
  -- The terms of `koszulComplex φ` are the exterior powers by definition.
  exact (exteriorPower n).map_id M

/-- The chain map induced by a composite is the composite of the induced chain maps. -/
@[reassoc]
lemma map_comp (g : M ⟶ N) (h : g ≫ ψ = φ) (g' : N ⟶ P) (h' : g' ≫ χ = ψ) :
    map (g ≫ g') (by rw [Category.assoc, h', h]) = map g h ≫ map g' h' := by
  ext n : 1
  rw [map_f, HomologicalComplex.comp_f, map_f, map_f]
  -- The terms of the complexes are the exterior powers by definition.
  exact (exteriorPower n).map_comp g g'

/-- The isomorphism `K(φ) ≅ K(ψ)` induced by an isomorphism `e : M ≅ N` with `e.hom ≫ ψ = φ`; in
degree `n` it is `⋀ⁿ e`. -/
def mapIso (e : M ≅ N) (h : e.hom ≫ ψ = φ) : koszulComplex φ ≅ koszulComplex ψ where
  hom := map e.hom h
  inv := map e.inv (e.inv_comp_eq.mpr h.symm)
  hom_inv_id := by simp [← map_comp]
  inv_hom_id := by simp [← map_comp]

/-- The isomorphism induced by `e` is the chain map induced by `e.hom`. -/
@[simp]
lemma mapIso_hom (e : M ≅ N) (h : e.hom ≫ ψ = φ) : (mapIso e h).hom = map e.hom h :=
  (rfl)

/-- The inverse of the isomorphism induced by `e` is the chain map induced by `e.inv`. -/
@[simp]
lemma mapIso_inv (e : M ≅ N) (h : e.hom ≫ ψ = φ) :
    (mapIso e h).inv = map e.inv (e.inv_comp_eq.mpr h.symm) :=
  (rfl)

end koszulComplex

end PresheafOfModulesOfCommRing
