/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.CylinderColimit
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Testing subdivision comparisons on standard simplices

We prove the intrinsic weak equivalence criterion without any geometric
realization. The restriction from maps on the mapping cylinder to maps on
the subdivided domain is represented by a trivial fibration, since the
relative extension property for the boundaries suffices. A section gives
extensions over arbitrary domains and the homotopy between two lifts
gives injectivity on homotopy classes.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  MorphismProperty

namespace SSet

open mappingCylinder

variable {F G D : SSet.{u} ⥤ SSet.{u}} (q : F ⟶ 𝟭 _)
  (e : F ⊣ G) (d : subdivisionCylinder q ⊣ D)
  (hq : ∀ n : ℕ, IsWeakHomotopyEquivalence (q.app Δ[n]))
  (Z : SSet.{u})

private noncomputable def initialRestriction : D.obj Z ⟶ G.obj Z :=
  e.homEquiv _ _ (source (q.app _) ≫ (d.homEquiv _ _).symm (𝟙 _))

private lemma initialRestriction_comp {X : SSet.{u}} (f : mappingCylinder (q.app X) ⟶ Z) :
    d.homEquiv X Z f ≫ initialRestriction q e d Z = e.homEquiv X Z (source (q.app X) ≫ f) := by
  unfold initialRestriction
  erw [← e.homEquiv_naturality_left, ← source_map_assoc (q.app X)
    (F.map (d.homEquiv X Z f)) _ (q.naturality (d.homEquiv X Z f)).symm]
  apply congrArg (e.homEquiv X Z)
  apply congrArg (source (q.app X) ≫ ·)
  change (subdivisionCylinder q).map _ ≫ _ = _
  erw [← d.homEquiv_naturality_left_symm, Category.comp_id, Equiv.symm_apply_apply]

include hq in
private lemma initialRestriction_rlp [KanComplex Z] [F.PreservesMonomorphisms]
    [PreservesColimitsOfShape WalkingSpan F] :
    (monomorphisms SSet.{u}).rlp (initialRestriction q e d Z) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (d.homEquiv _ _).surjective a
  obtain ⟨b, rfl⟩ := (e.homEquiv _ _).surjective b
  have w := sq.w
  erw [initialRestriction_comp, ← e.homEquiv_naturality_left,
    EmbeddingLike.apply_eq_iff_eq] at w
  obtain ⟨l, hl, hl'⟩ := exists_extension_subdivisionCylinder q hq ∂Δ[n].ι a b w
  refine ⟨⟨⟨d.homEquiv _ _ l, ?_, ?_⟩⟩⟩
  · erw [← d.homEquiv_naturality_left, hl]
  · erw [initialRestriction_comp, hl']

private lemma nonempty_homotopy_of_restriction {U V X W : SSet.{u}} [KanComplex W]
    {p : U ⟶ V} (hp : (monomorphisms SSet.{u}).rlp p) (r : U ⟶ W)
    {a b : X ⟶ U} (H : Homotopy (a ≫ p) (b ≫ p)) :
    Nonempty (Homotopy (a ≫ r) (b ≫ r)) := by
  obtain ⟨s, ⟨S⟩, -⟩ := exists_homotopy_inverse_of_rlp_monomorphisms hp
  have t (f : X ⟶ U) : Homotopy (((f ≫ p) ≫ s) ≫ r) (f ≫ r) := by
    have T := (S.precomp f).postcomp r
    rw [Category.comp_id, ← Category.assoc f p] at T
    exact T
  obtain ⟨T⟩ := (t a).nonempty_symm
  obtain ⟨T⟩ := T.nonempty_trans ((H.postcomp s).postcomp r)
  exact T.nonempty_trans (t b)

private lemma homotopy_adjunct {X : SSet.{u}} {g h : X ⟶ Z}
    (H : Homotopy (q.app X ≫ g) (q.app X ≫ h)) :
    Nonempty (Homotopy (e.homEquiv X Z (q.app X ≫ g)) (e.homEquiv X Z (q.app X ≫ h))) := by
  let a : F.obj (X ⊗ Δ[1]) ⟶ F.obj X ⊗ Δ[1] :=
    lift (F.map (fst X Δ[1])) (q.app _ ≫ snd X Δ[1])
  refine ⟨Homotopy.mk' (e.homEquiv _ _ (a ≫ H.h)) ?_ ?_⟩
  · unfold a
    erw [← e.homEquiv_naturality_left, comp_lift_assoc, ← F.map_comp, ι₀_fst, F.map_id,
      q.naturality_assoc, Functor.id_map, ι₀_snd,
      lift_const_zero_eq_comp_ι₀, Category.id_comp, H.h₀]
  · unfold a
    erw [← e.homEquiv_naturality_left, comp_lift_assoc, ← F.map_comp, ι₁_fst, F.map_id,
      q.naturality_assoc, Functor.id_map, ι₁_snd,
      lift_const_one_eq_comp_ι₁, Category.id_comp, H.h₁]

include e d hq in
private theorem app_of_adjunction [F.PreservesMonomorphisms]
    [PreservesColimitsOfShape WalkingSpan F] (X : SSet.{u}) :
    IsWeakHomotopyEquivalence (q.app X) := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  intro W _
  let p := initialRestriction q e d W
  have hp := initialRestriction_rlp q e d hq W
  have : IsSplitEpi p := isSplitEpi_of_rlp_monomorphisms hp
  constructor
  · intro f
    let l := (d.homEquiv X W).symm (e.homEquiv X W f ≫ section_ p)
    have h : source (q.app X) ≫ l = f := by
      apply (e.homEquiv _ _).injective
      erw [← initialRestriction_comp q e d, show d.homEquiv X W l = _
        from Equiv.apply_symm_apply _ _, Category.assoc, IsSplitEpi.id p, Category.comp_id]
    refine ⟨target (q.app X) ≫ l, ?_⟩
    erw [source_eq, Category.assoc] at h
    have H := Homotopy.mk' (pushout.inl ι₁ (q.app X) ≫ l) h
      (show ι₁ ≫ _ = q.app X ≫ target (q.app X) ≫ l from pushout.condition_assoc _)
    exact H.nonempty_symm
  · rintro g h ⟨H⟩
    let r : D.obj W ⟶ W := target (q.app _) ≫ (d.homEquiv _ _).symm (𝟙 _)
    let a (k : X ⟶ W) := d.homEquiv X W (retraction (q.app X) ≫ k)
    have ha (k : X ⟶ W) : a k ≫ p = e.homEquiv X W (q.app X ≫ k) := by
      unfold p a
      erw [initialRestriction_comp, source_retraction_assoc]
    have hr (k : X ⟶ W) : a k ≫ r = k := by
      unfold r
      erw [← target_map_assoc (q.app X) (F.map (a k)) (a k) (q.naturality _).symm]
      change target _ ≫ (subdivisionCylinder q).map _ ≫ _ = _
      unfold a
      erw [← d.homEquiv_naturality_left_symm, Category.comp_id, Equiv.symm_apply_apply,
        target_retraction_assoc]
    obtain ⟨T⟩ := homotopy_adjunct q e W H
    rw [← ha, ← ha] at T
    have U := nonempty_homotopy_of_restriction hp r T
    rwa [hr, hr] at U

/-- A colimit-preserving simplicial endofunctor preserving monomorphisms admits a
weak equivalence to the identity as soon as the given comparison is a weak
equivalence on each standard simplex. -/
theorem isWeakHomotopyEquivalence_app_of_stdSimplex
    [PreservesColimitsOfSize.{0, u} F] [F.PreservesMonomorphisms]
    (h : ∀ n : ℕ, IsWeakHomotopyEquivalence (q.app Δ[n])) (X : SSet.{u}) :
    IsWeakHomotopyEquivalence (q.app X) := by
  have := Presheaf.isLeftAdjoint_of_preservesColimits F
  have := Presheaf.isLeftAdjoint_of_preservesColimits (subdivisionCylinder q)
  exact app_of_adjunction q (.ofIsLeftAdjoint _) (.ofIsLeftAdjoint _) h X

end SSet
