/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology.DerivedSections
import TauCeti.Algebra.Homology.DerivedCategory.Refinements
import TauCeti.Algebra.Homology.DerivedCategory.SingleHomology

/-!
# Derived sections and sections of the cohomology sheaves

For `K` in `D(O)` on a ringed site, `Hᵐ(K)` is the cohomology sheaf and `Hᵐ(W, K)` the derived
sections over `W`.

* `CategoryTheory.Sheaf.exists_mem_comp_eq_homologyFunctor_map`: a section of `Hⁿ(K)` over `V` is
  given by morphisms of the derived category on the members of a cover of `V`.
* `CategoryTheory.Sheaf.exists_mem_singleFunctor_map_comp_eq_zero`: such a morphism which is zero on
  `Hⁿ` vanishes on the members of a cover.
* `CategoryTheory.Sheaf.injective_homologyFunctor_map_app`: a morphism of `D(O)` which is injective
  on `Hᵐ(W, -)` for the members `W` of cofinal covers of `V` is injective on sections of `Hᵐ` over
  `V`.

## References

* The Stacks Project, *Cohomology on Sites*, proof of Lemma 21.23.6 (Tag 0D6L).
-/

public section

open CategoryTheory Limits Opposite DerivedCategory SheafOfModules

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{v}) [HasSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

local notation "P" => freeYonedaFunctor R

variable [HasDerivedCategory.{w} (SheafOfModules.{v} R)]

local notation "S" => DerivedCategory.singleFunctor (SheafOfModules R) 0
local notation "H₀" => DerivedCategory.homologyFunctor (SheafOfModules R) 0
local notation "ι" => Iso.inv (singleFunctorCompHomologyFunctorIso (SheafOfModules R) 0)

/-- A section over `V` of the cohomology sheaf `Hⁿ(K)`, written as a morphism from the free sheaf on
`V`, is given on the members of a cover of `V` by morphisms of the derived category to `K` from the
free sheaves placed in degree `n`. -/
theorem exists_mem_comp_eq_homologyFunctor_map {K : DerivedCategory (SheafOfModules.{v} R)} {n : ℤ}
    {V : C} (σ : (P).obj V ⟶ (homologyFunctor (SheafOfModules.{v} R) n).obj K) :
    ∃ T ∈ J V, ∀ ⦃W : C⦄ (f : W ⟶ V), T f →
      ∃ x : (singleFunctor (SheafOfModules.{v} R) n).obj ((P).obj W) ⟶ K,
        (P).map f ≫ σ = (singleFunctorCompHomologyFunctorIso (SheafOfModules.{v} R) n).inv.app _ ≫
          (homologyFunctor (SheafOfModules.{v} R) n).map x := by
  obtain ⟨B, π, _, y, hy⟩ := exists_epi_comp_eq_homologyFunctor_map σ
  obtain ⟨T, hT, h⟩ := exists_mem_comp_eq_freeYonedaFunctor_map_comp R π (𝟙 _)
  refine ⟨T, hT, fun W f hf ↦ ?_⟩
  obtain ⟨g, hg⟩ := h f hf
  rw [Category.comp_id] at hg
  exact ⟨(singleFunctor (SheafOfModules.{v} R) n).map g ≫ y, by
    rw [singleFunctorCompHomologyFunctorIso_inv_app_comp_map_singleFunctor_map_comp, ← hy, ← hg,
      Category.assoc]⟩

/-- A morphism to `K` from the free sheaf on `V` placed in degree `n` which is zero on `Hⁿ` vanishes
on the members of a cover of `V`. -/
theorem exists_mem_singleFunctor_map_comp_eq_zero {K : DerivedCategory (SheafOfModules.{v} R)}
    {n : ℤ} {V : C} (x : (singleFunctor (SheafOfModules.{v} R) n).obj ((P).obj V) ⟶ K)
    (hx : (homologyFunctor (SheafOfModules.{v} R) n).map x = 0) :
    ∃ T ∈ J V, ∀ ⦃W : C⦄ (f : W ⟶ V), T f →
      (singleFunctor (SheafOfModules.{v} R) n).map ((P).map f) ≫ x = 0 := by
  obtain ⟨B, π, _, h⟩ := exists_epi_singleFunctor_map_comp_eq_zero x hx
  obtain ⟨T, hT, h'⟩ := exists_mem_comp_eq_freeYonedaFunctor_map_comp R π (𝟙 _)
  refine ⟨T, hT, fun W f hf ↦ ?_⟩
  obtain ⟨g, hg⟩ := h' f hf
  rw [Category.comp_id] at hg
  rw [← hg, Functor.map_comp, Category.assoc, h, comp_zero]

/-- The case of degree zero, with a section of the cohomology sheaf written as a morphism. -/
private lemma eq_zero_of_comp_homologyFunctor_map_eq_zero
    {L M : DerivedCategory (SheafOfModules.{v} R)} (φ : L ⟶ M) {V : C}
    (hV : ∀ T ∈ J V, ∃ G : Presieve V, Sieve.generate G ∈ J V ∧ G ≤ T.arrows ∧
      ∀ ⦃W : C⦄ (f : W ⟶ V), G f → ∀ x : (S).obj ((P).obj W) ⟶ L, x ≫ φ = 0 → x = 0)
    (σ : (P).obj V ⟶ (H₀).obj L) (hσ : σ ≫ (H₀).map φ = 0) : σ = 0 := by
  have hι {A B : SheafOfModules.{v} R} (g : A ⟶ B) (x : (S).obj B ⟶ L) :=
    singleFunctorCompHomologyFunctorIso_inv_app_comp_map_singleFunctor_map_comp 0 g x
  -- The sieve of maps along which `σ` lifts to a derived section that `φ` kills.
  let T : Sieve V :=
    { arrows W f := ∃ x : (S).obj ((P).obj W) ⟶ L, (P).map f ≫ σ = (ι).app _ ≫ (H₀).map x ∧
        x ≫ φ = 0
      downward_closed := by
        rintro W W' f ⟨x, hx, hxφ⟩ g
        exact ⟨(S).map ((P).map g) ≫ x, by rw [hι, Functor.map_comp, Category.assoc, hx],
          by rw [Category.assoc, hxφ, comp_zero]⟩ }
  have hT : T ∈ J V := by
    obtain ⟨T₁, hT₁, h₁⟩ := exists_mem_comp_eq_homologyFunctor_map R σ
    refine J.transitive hT₁ T fun W f hf ↦ ?_
    obtain ⟨y, hy⟩ := h₁ f hf
    -- The image under `φ` has zero cohomology class, so it vanishes on a second cover.
    obtain ⟨T₂, hT₂, h₂⟩ := exists_mem_singleFunctor_map_comp_eq_zero R (y ≫ φ) (by
      rw [← cancel_epi ((ι).app _), Functor.map_comp, ← reassoc_of% hy, hσ, comp_zero, comp_zero])
    exact J.superset_covering (fun W' k hk ↦ ⟨(S).map ((P).map k) ≫ y,
      by rw [hι, Functor.map_comp, Category.assoc, hy], by rw [Category.assoc, h₂ k hk]⟩) hT₂
  obtain ⟨G, hG, hGT, hinj⟩ := hV T hT
  refine freeYonedaFunctor_hom_ext R hG fun W f hf ↦ ?_
  obtain ⟨x, hx, hxφ⟩ := hGT _ _ hf
  rw [hx, hinj f hf x hxφ, Functor.map_zero, comp_zero, comp_zero]

/-- A morphism of `D(O)` is injective on sections over `V` of the `m`-th cohomology sheaves if it
is injective on derived sections of degree `m` over the members of cofinal covers of `V`. -/
theorem injective_homologyFunctor_map_app {L M : DerivedCategory (SheafOfModules.{v} R)}
    (φ : L ⟶ M) (m : ℤ) {V : C}
    (hV : ∀ T ∈ J V, ∃ G : Presieve V, Sieve.generate G ∈ J V ∧ G ≤ T.arrows ∧
      ∀ ⦃W : C⦄ (f : W ⟶ V), G f →
        Function.Injective (((derivedSectionsFunctor R W).shift m).map φ)) :
    Function.Injective (((homologyFunctor (SheafOfModules.{v} R) m).map φ).val.app (op V)) := by
  -- By `DerivedCategory.shift_homologyFunctor`, the shift by `n` in the shift sequence of `H⁰` is
  -- `Hⁿ` by definition. The types of `ε` and `hε` use this for `n = m` and `n = 0`.
  let ε : shiftFunctor _ m ⋙ H₀ ≅ homologyFunctor (SheafOfModules.{v} R) m :=
    (H₀).shiftIso m 0 m (add_zero m)
  have hε : (homologyFunctor (SheafOfModules.{v} R) m).map φ ≫ ε.inv.app M =
      ε.inv.app L ≫ (H₀).map (φ⟦m⟧') :=
    (H₀).shiftIso_inv_naturality m 0 m (add_zero m) φ
  refine (injective_iff_map_eq_zero _).2 fun s hs ↦ ?_
  obtain ⟨σ, rfl⟩ := (freeYonedaEquiv R V _).surjective s
  have hσ : σ ≫ (homologyFunctor (SheafOfModules.{v} R) m).map φ = 0 := by
    apply (freeYonedaEquiv R V _).injective
    rw [freeYonedaEquiv_comp, hs, freeYonedaEquiv_zero]
  have h := eq_zero_of_comp_homologyFunctor_map_eq_zero R (φ⟦m⟧') (V := V) (fun T hT ↦ ?_)
    (σ ≫ ε.inv.app L) (by rw [Category.assoc, ← hε, reassoc_of% hσ, zero_comp])
  · rw [(cancel_mono (ε.inv.app L)).1 (h.trans zero_comp.symm), freeYonedaEquiv_zero]
  · obtain ⟨G, hG, hGT, hinj⟩ := hV T hT
    refine ⟨G, hG, hGT, fun W f hf x hx ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (derivedSectionsShiftAddEquiv R W m L).surjective x
    rw [← derivedSectionsShiftAddEquiv_map, EmbeddingLike.map_eq_zero_iff] at hx
    rw [(injective_iff_map_eq_zero _).1 (hinj f hf) y hx, map_zero]

end CategoryTheory.Sheaf
