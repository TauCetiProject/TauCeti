/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Space
import Mathlib.AlgebraicGeometry.Sites.Representability
import TauCeti.AlgebraicGeometry.Descent.Immersion
import TauCeti.AlgebraicGeometry.Descent.QuasiFinite.Representable
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.MorphismProperty

/-!
# Quotients of schemes covered by open slices

Let `s, t : R ⟶ U` be an equivalence relation of schemes, and `U/R` its fppf quotient
`TauCeti.AlgebraicGeometry.Spaces.quotientSpace s t`. A *slice* is a morphism `σ : V ⟶ U`. The
points of `U` equivalent to a point of the slice are the image of the map `V ×_U R ⟶ U`,
`(v, r) ↦ s r`, where `σ v = t r`. This map is the base change of `h_V ⟶ U/R` along the projection
`h_U ⟶ U/R`, where `h_U` is `yoneda.obj U`. So if it is an open immersion, then `h_V ⟶ U/R` is
representable by open immersions, by fppf descent. If `σ i : V i ⟶ U` are such open slices and the
images of the maps `V i ×_U R ⟶ U` cover `U`, then `U/R` is a scheme, glued from the `V i`. No
flatness or finiteness of `R` is assumed.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.presheaf_isOpenImmersion_yoneda_map_comp_π`: for
  an open slice `V ⟶ U`, the morphism `h_V ⟶ U/R` is representable by open immersions.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.isOpenImmersion_comp_of_iso`: if `U/R` is a scheme
  `X`, then the composite `V ⟶ U ⟶ X` is an open immersion for every open slice `V ⟶ U`.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.exists_iso_yoneda_of_isOpenImmersion_slice`: the
  fppf quotient of a scheme by an equivalence relation is a scheme if open slices cover it.

## References

* [Stacks Project, Lemma 26.15.4](https://stacks.math.columbia.edu/tag/01JJ), the gluing of
  representable open subfunctors
* [Stacks Project, Lemma 80.5.2](https://stacks.math.columbia.edu/tag/046J), fppf descent of
  representability
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry TauCeti.CategoryTheory

universe u

variable {R U : Scheme.{u}} {s t : R ⟶ U}

/-- **Open slices give open subfunctors of the quotient.** Let `s, t : R ⟶ U` be an equivalence
relation of schemes and `σ : V ⟶ U` a morphism. If the map `V ×_U R ⟶ U`, `(v, r) ↦ s r` with
`σ v = t r`, is an open immersion, then `h_V ⟶ U/R` is representable by open immersions. -/
theorem quotientSpace.presheaf_isOpenImmersion_yoneda_map_comp_π (h : IsEquivalenceRelation t s)
    {V : Scheme.{u}} (σ : V ⟶ U) [hσ : IsOpenImmersion (pullback.snd σ t ≫ s)] :
    IsOpenImmersion.presheaf (yoneda.map σ ≫ quotientSpace.π s t) :=
  presheaf_of_isPullback_of_isLocallySurjective
    -- Open immersions are locally of finite type, locally quasi-finite and separated.
    (fun _ _ g (_ : IsOpenImmersion g) ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
    (Scheme.fppfTopology.yoneda.obj V).property (quotientSheaf s t).property
    (quotientSheaf.isPullback_yoneda_map_comp_yonedaπ h σ) (MorphismProperty.relative_map hσ)

/-- **Open slices are open in the quotient.** Let `s, t : R ⟶ U` be an equivalence relation of
schemes whose fppf quotient `U/R` is represented by a scheme `X`, and let `q : U ⟶ X` be the
morphism given by the projection. If the map `V ×_U R ⟶ U`, `(v, r) ↦ s r` with `σ v = t r`, is an
open immersion for a morphism `σ : V ⟶ U`, then `σ ≫ q` is an open immersion. -/
theorem quotientSpace.isOpenImmersion_comp_of_iso (h : IsEquivalenceRelation t s)
    {V : Scheme.{u}} (σ : V ⟶ U) [IsOpenImmersion (pullback.snd σ t ≫ s)] {X : Scheme.{u}}
    {q : U ⟶ X} (e : quotientSpace s t ≅ yoneda.obj X)
    (hq : quotientSpace.π s t ≫ e.hom = yoneda.map q) : IsOpenImmersion (σ ≫ q) := by
  refine MorphismProperty.of_relative_map (F := yoneda) ?_
  rw [Functor.map_comp, ← hq, ← Category.assoc]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2
    (quotientSpace.presheaf_isOpenImmersion_yoneda_map_comp_π h σ)

/-- **Quotients covered by open slices.** Let `s, t : R ⟶ U` be an equivalence relation of schemes
and `σ i : V i ⟶ U` a family of morphisms. Suppose that the maps `V i ×_U R ⟶ U`, `(v, r) ↦ s r`
with `σ i v = t r`, are open immersions and that their images cover `U`. Then the fppf quotient
`U/R` is represented by a scheme `X`. The morphism `q : U ⟶ X` given by the projection has kernel
pair `R`, and the composites `σ i ≫ q` are open immersions that cover `X`. -/
theorem quotientSpace.exists_iso_yoneda_of_isOpenImmersion_slice (h : IsEquivalenceRelation t s)
    {ι : Type*} {V : ι → Scheme.{u}} (σ : ∀ i, V i ⟶ U)
    (hσ : ∀ i, IsOpenImmersion (pullback.snd (σ i) t ≫ s))
    (hcover : ∀ x : U, ∃ i, x ∈ Set.range (pullback.snd (σ i) t ≫ s)) :
    ∃ (X : Scheme.{u}) (q : U ⟶ X) (e : quotientSpace s t ≅ yoneda.obj X),
      quotientSpace.π s t ≫ e.hom = yoneda.map q ∧ IsKernelPair q t s ∧
        (∀ i, IsOpenImmersion (σ i ≫ q)) ∧ ∀ x : X, ∃ i, x ∈ Set.range (σ i ≫ q) := by
  have hf i := quotientSpace.presheaf_isOpenImmersion_yoneda_map_comp_π h (σ i)
  -- One slice for each point of `U` is enough, and makes the index type small.
  choose j z hz using hcover
  have hs ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ quotientSpace s t) (x : T) :
      ∃ y : U, x ∈ Set.range ((hf (j y)).rep.snd g) :=
    Scheme.exists_mem_range_snd_of_isLocallySurjective (fun y ↦ (hf (j y)).rep)
      (quotientSpace.π s t) (fun y ↦ ⟨y, (hf (j y)).rep.lift' _ _
        (quotientSheaf.isPullback_yoneda_map_comp_yonedaπ h (σ (j y))).w (z y), by
          rw [← Scheme.Hom.comp_apply, (hf (j y)).rep.lift'_snd, hz]⟩) g x
  have := Scheme.isLocallySurjective_sigmaDesc (fun y ↦ hf (j y)) hs
  have : (quotientSpace s t).IsRepresentable := Scheme.LocalRepresentability.isRepresentable
    (F := ⟨_, (quotientSheaf s t).property.of_le Scheme.zariskiTopology_le_fppfTopology⟩)
    fun y ↦ hf (j y)
  let e := (quotientSpace s t).reprW.symm
  obtain ⟨q, hq⟩ := yoneda.map_surjective (quotientSpace.π s t ≫ e.hom)
  refine ⟨_, q, e, hq.symm, quotientSheaf.isKernelPair_of_yonedaπ_comp_eq h e.hom hq.symm,
    fun i ↦ quotientSpace.isOpenImmersion_comp_of_iso h (σ i) e hq.symm, fun x ↦ ?_⟩
  obtain ⟨y, w, hw⟩ := hs e.inv x
  have hσq : yoneda.map (σ (j y)) ≫ quotientSpace.π s t =
      yoneda.map (σ (j y) ≫ q) ≫ e.inv := by
    rw [Iso.eq_comp_inv, Functor.map_comp, hq, Category.assoc]
  have hy : (hf (j y)).rep.fst' e.inv ≫ σ (j y) ≫ q = (hf (j y)).rep.snd e.inv := by
    refine yoneda.map_injective ((cancel_mono e.inv).1 ?_)
    rw [Functor.map_comp, Category.assoc, ← hσq]
    exact ((hf (j y)).rep.isPullback' e.inv).w
  exact ⟨j y, (hf (j y)).rep.fst' e.inv w, by rw [← Scheme.Hom.comp_apply, hy, hw]⟩

end TauCeti.AlgebraicGeometry.Spaces
