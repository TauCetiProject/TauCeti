/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology.Milnor
import TauCeti.Algebra.Homology.DerivedCategory.Refinements

/-!
# Local injectivity for derived limits on a ringed site

For `K` in `D(O)`, `Hᵐ(K)` is the cohomology sheaf and `Hᵐ(W, K)` the derived sections over `W`.

* `CategoryTheory.Sheaf.injective_homologyFunctor_map_app`: a morphism injective on `Hᵐ(W, -)`
  for the members `W` of cofinal covers of `V` is injective on sections of `Hᵐ` over `V`.
* `CategoryTheory.Sheaf.rlim_cohomology_injective`: for a tower `Kₙ` in `D(O)`, a criterion on
  the members of cofinal covers of `V` for `Hᵐ(Rlim Kₙ)(V) ⟶ Hᵐ(K_N)(V)` to be injective. This is
  Lemma 21.23.6 of the Stacks Project, *Cohomology on Sites*, Tag 0D6L.
-/

public section

open CategoryTheory Limits Opposite Pretriangulated DerivedCategory SheafOfModules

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

/-- The case of degree zero, with a section of the cohomology sheaf written as a morphism. -/
private lemma eq_zero_of_comp_homologyFunctor_map_eq_zero
    {L M : DerivedCategory (SheafOfModules.{v} R)} (φ : L ⟶ M) {V : C}
    (hV : ∀ T ∈ J V, ∃ G : Presieve V, Sieve.generate G ∈ J V ∧ G ≤ T.arrows ∧
      ∀ ⦃W : C⦄ (f : W ⟶ V), G f → ∀ x : (S).obj ((P).obj W) ⟶ L, x ≫ φ = 0 → x = 0)
    (σ : (P).obj V ⟶ (H₀).obj L) (hσ : σ ≫ (H₀).map φ = 0) : σ = 0 := by
  have hι {A B : SheafOfModules.{v} R} (g : A ⟶ B) (x : (S).obj B ⟶ L) :
      (ι).app A ≫ (H₀).map ((S).map g ≫ x) = g ≫ (ι).app B ≫ (H₀).map x := by
    rw [Functor.map_comp]
    exact ((ι).naturality_assoc g _).symm
  -- The sieve of maps along which `σ` lifts to a derived section that `φ` kills.
  let T : Sieve V :=
    { arrows W f := ∃ x : (S).obj ((P).obj W) ⟶ L, (P).map f ≫ σ = (ι).app _ ≫ (H₀).map x ∧
        x ≫ φ = 0
      downward_closed := by
        rintro W W' f ⟨x, hx, hxφ⟩ g
        exact ⟨(S).map ((P).map g) ≫ x, by rw [hι, Functor.map_comp, Category.assoc, hx],
          by rw [Category.assoc, hxφ, comp_zero]⟩ }
  have hT : T ∈ J V := by
    obtain ⟨B, π, _, y, hy⟩ := exists_epi_comp_eq_homologyFunctor_map σ
    obtain ⟨T₁, hT₁, h₁⟩ := exists_mem_comp_eq_freeYonedaFunctor_map_comp R π (𝟙 _)
    refine J.transitive hT₁ T fun W f hf ↦ ?_
    obtain ⟨g, hg⟩ := h₁ f hf
    have hx : (P).map f ≫ σ = (ι).app _ ≫ (H₀).map ((S).map g ≫ y) := by
      rw [Category.comp_id] at hg
      rw [← hg, Category.assoc, hy, hι]
    -- The image under `φ` has zero cohomology class, so it vanishes on a second cover.
    obtain ⟨B', π', _, h'⟩ := exists_epi_singleFunctor_map_comp_eq_zero (((S).map g ≫ y) ≫ φ) (by
      rw [← cancel_epi ((ι).app _), Functor.map_comp, ← reassoc_of% hx, hσ, comp_zero, comp_zero])
    obtain ⟨T₂, hT₂, h₂⟩ := exists_mem_comp_eq_freeYonedaFunctor_map_comp R π' (𝟙 _)
    refine J.superset_covering (fun W' k hk ↦ ?_) hT₂
    obtain ⟨g', hg'⟩ := h₂ k hk
    rw [Category.comp_id] at hg'
    refine ⟨(S).map ((P).map k) ≫ _, by rw [hι, Functor.map_comp, Category.assoc, hx], ?_⟩
    rw [← hg', Functor.map_comp, Category.assoc, Category.assoc, h', comp_zero]
  obtain ⟨G, hG, hGT, hinj⟩ := hV T hT
  refine (freeYonedaEquiv R V _).injective (((H₀).obj L).isSheaf.isSeparated _ _ hG _ _ ?_)
  rintro W _ ⟨W', h, f, hf, rfl⟩
  obtain ⟨x, hx, hxφ⟩ := hGT _ _ hf
  have h₀ : (P).map (h ≫ f) ≫ σ = (P).map (h ≫ f) ≫ 0 := by
    rw [Functor.map_comp, Category.assoc, hx, hinj f hf x hxφ, Functor.map_zero]
    simp only [comp_zero]
  exact (freeYonedaEquiv_naturality R (h ≫ f) _ σ).symm.trans
    ((congrArg _ h₀).trans (freeYonedaEquiv_naturality R (h ≫ f) _ 0))

/-- A morphism of `D(O)` is injective on sections over `V` of the `m`-th cohomology sheaves if it
is injective on derived sections of degree `m` over the members of cofinal covers of `V`. -/
theorem injective_homologyFunctor_map_app {L M : DerivedCategory (SheafOfModules.{v} R)}
    (φ : L ⟶ M) (m : ℤ) {V : C}
    (hV : ∀ T ∈ J V, ∃ G : Presieve V, Sieve.generate G ∈ J V ∧ G ≤ T.arrows ∧
      ∀ ⦃W : C⦄ (f : W ⟶ V), G f →
        Function.Injective (((derivedSectionsFunctor R W).shift m).map φ)) :
    Function.Injective (((homologyFunctor (SheafOfModules.{v} R) m).map φ).val.app (op V)) := by
  let ε : shiftFunctor _ m ⋙ H₀ ≅ homologyFunctor (SheafOfModules.{v} R) m :=
    (H₀).shiftIso m 0 m (add_zero m)
  refine (injective_iff_map_eq_zero _).2 fun s hs ↦ ?_
  obtain ⟨σ, rfl⟩ := (freeYonedaEquiv R V _).surjective s
  have hσ : σ ≫ (homologyFunctor (SheafOfModules.{v} R) m).map φ = 0 :=
    (freeYonedaEquiv R V _).injective ((freeYonedaEquiv_comp R σ _).trans
      (hs.trans (freeYonedaEquiv_zero R V _).symm))
  have h := eq_zero_of_comp_homologyFunctor_map_eq_zero R (φ⟦m⟧') (V := V) (fun T hT ↦ ?_)
    (σ ≫ ε.inv.app L) ?_
  · rw [(cancel_mono (ε.inv.app L)).1 (h.trans zero_comp.symm), freeYonedaEquiv_zero]
  · obtain ⟨G, hG, hGT, hinj⟩ := hV T hT
    refine ⟨G, hG, hGT, fun W f hf x hx ↦ ?_⟩
    have := hinj f hf
    rw [derivedSectionsFunctor_shift] at this
    exact this (a₁ := x) (a₂ := 0) (hx.trans zero_comp.symm)
  · have := ε.inv.naturality φ
    rw [Category.assoc]
    exact (congrArg (σ ≫ ·) this.symm).trans (by rw [reassoc_of% hσ, zero_comp])

variable (K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{v} R))
  [HasProduct fun n : ℕ ↦ K.obj (op n)] {L : DerivedCategory (SheafOfModules.{v} R)}
  (i : L ⟶ ∏ᶜ fun n : ℕ ↦ K.obj (op n))
  (p : (∏ᶜ fun n : ℕ ↦ K.obj (op n)) ⟶ L⟦(1 : ℤ)⟧)
  (hT : Triangle.mk i K.towerDifference p ∈ distTriang _) (m : ℤ)

include hT in
/-- **Local injectivity for derived limits.** Let `L = Rlim Kₙ` be the derived limit of a tower in
`D(O)`, given by its defining triangle `L ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ L⟦1⟧`. Suppose every cover of `V` is
refined by a cover whose members `W` satisfy `lim¹ Hᵐ⁻¹(W, Kₙ) = 0` and have injective transitions
`Hᵐ(W, Kₙ) ⟶ Hᵐ(W, K_N)` for `n ≥ N`. Then `Hᵐ(L)(V) ⟶ Hᵐ(K_N)(V)` is injective. -/
@[stacks 0D6L]
theorem rlim_cohomology_injective (N : ℕ) {V : C}
    (hV : ∀ T ∈ J V, ∃ G : Presieve V, Sieve.generate G ∈ J V ∧ G ≤ T.arrows ∧
      ∀ ⦃W : C⦄ (f : W ⟶ V), G f →
        IsZero (K ⋙ (derivedSectionsFunctor R W).shift (m - 1)).towerLimOne ∧
        ∀ n : ℕ, ∀ h : N ≤ n, Function.Injective
          ((K ⋙ (derivedSectionsFunctor R W).shift m).map (homOfLE h).op)) :
    Function.Injective
      (((homologyFunctor (SheafOfModules.{v} R) m).map (i ≫ Pi.π _ N)).val.app (op V)) :=
  injective_homologyFunctor_map_app R _ m fun T hT' ↦
    let ⟨G, hG, hGT, h⟩ := hV T hT'
    ⟨G, hG, hGT, fun W f hf ↦
      injective_map_projection_of_isZero_towerLimOne R W K i p hT m N (h f hf).1 (h f hf).2⟩

end CategoryTheory.Sheaf
