/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Subsheaf
public import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Sections with image in a subset

For a presheaf with natural evaluations on points, `CategoryTheory.Subfunctor.sectionsInSubset`
restricts to sections whose evaluations land in a fixed subset. If the presheaf is a sheaf and
covering sieves are jointly surjective on points,
`CategoryTheory.Subfunctor.isSheaf_sectionsInSubset`
shows that this restriction is a sheaf. The equivalence
`CategoryTheory.Subfunctor.sectionsInSubsetHomEquiv` describes maps into the restriction
without any sheaf hypothesis. The membership test is
`CategoryTheory.Subfunctor.mem_sectionsInSubset_iff`. The two directions are described by
`CategoryTheory.Subfunctor.sectionsInSubsetHomEquiv_apply_coe` and
`CategoryTheory.Subfunctor.sectionsInSubsetHomEquiv_symm_apply`.

## References

* Howe and Klevdal, *Admissible pairs and p-adic Hodge structures II: the bi-analytic
  Ax-Lindemann theorem*, §2.1, for the image condition on maps to a diamond.
* Scholze, *Étale cohomology of diamonds*, Proposition 11.20, for the geometric setting.
-/

public section

open Opposite

namespace CategoryTheory.Subfunctor

universe u v w t z

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} {S : C ⥤ Type t} {Z : Type z}
  (e : ∀ T : Cᵒᵖ, F.obj T → S.obj (unop T) → Z)
  (he : ∀ {T T' : Cᵒᵖ} (f : T ⟶ T') (x : F.obj T),
    e T' (F.map f x) = e T x ∘ S.map f.unop)
  (D : Set Z)

/-- For evaluations `e` compatible with restriction by `he`, the subfunctor of sections
whose image lies in `D`. -/
def sectionsInSubset : Subfunctor F :=
  ofEqUniv (fun T x ↦ e T x ⁻¹' D) fun f x ↦ by
    rw [he f x, Set.preimage_comp]

/-- For evaluations compatible with restriction, a section belongs to the subfunctor
exactly when its image lies in `D`. -/
@[simp]
theorem mem_sectionsInSubset_iff {T : Cᵒᵖ} {x : F.obj T} :
    x ∈ (sectionsInSubset e he D).obj T ↔ Set.range (e T x) ⊆ D := by
  unfold sectionsInSubset
  rw [← Set.preimage_eq_univ_iff]
  apply mem_ofEqUniv_iff
  intro T₁ T₂ f y
  rw [he f y, Set.preimage_comp]

/-- For evaluations compatible with restriction, if `F` is a sheaf and covering sieves
are jointly surjective under `S`, sections with image in `D` form a sheaf. -/
theorem isSheaf_sectionsInSubset {J : GrothendieckTopology C} (hF : Presieve.IsSheaf J F)
    (hS : ∀ {T : C} {R : Sieve T}, R ∈ J T →
      R.arrows ∈ Types.jointlySurjectivePrecoverage.comap S T) :
    Presieve.IsSheaf J (sectionsInSubset e he D).toFunctor := by
  unfold sectionsInSubset
  apply isSheaf_ofEqUniv
  · intro T T' f x
    rw [he f x, Set.preimage_comp]
  · exact hF
  · exact hS

/-- For evaluations compatible with restriction, maps to the subfunctor correspond to maps
to `F` whose values all have image in `D`. -/
def sectionsInSubsetHomEquiv (X : Cᵒᵖ ⥤ Type w) :
    (X ⟶ (sectionsInSubset e he D).toFunctor) ≃
      {g : X ⟶ F // ∀ T (x : X.obj T), Set.range (e T (g.app T x)) ⊆ D} :=
  (homEquiv X (sectionsInSubset e he D)).trans (Equiv.subtypeEquivRight fun g ↦ by
    rw [le_def]
    constructor
    · intro hg T x
      exact (mem_sectionsInSubset_iff e he D).mp (hg T ⟨x, rfl⟩)
    · rintro hg T y ⟨x, rfl⟩
      exact (mem_sectionsInSubset_iff e he D).mpr (hg T x))

/-- For evaluations compatible with restriction, the forward map is composition with
the inclusion. -/
@[simp]
theorem sectionsInSubsetHomEquiv_apply_coe {X : Cᵒᵖ ⥤ Type w}
    (g : X ⟶ (sectionsInSubset e he D).toFunctor) :
    (sectionsInSubsetHomEquiv e he D X g).val = g ≫ (sectionsInSubset e he D).ι :=
  homEquiv_apply_coe g

/-- For evaluations compatible with restriction, the inverse gives the unique map whose
composite with the inclusion is the given map. -/
@[reassoc (attr := simp)]
theorem sectionsInSubsetHomEquiv_symm_apply {X : Cᵒᵖ ⥤ Type w}
    (g : {g : X ⟶ F // ∀ T (x : X.obj T), Set.range (e T (g.app T x)) ⊆ D}) :
    (sectionsInSubsetHomEquiv e he D X).symm g ≫ (sectionsInSubset e he D).ι = g.val := by
  rw [← sectionsInSubsetHomEquiv_apply_coe, Equiv.apply_symm_apply]

end CategoryTheory.Subfunctor
