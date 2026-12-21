/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.ConeSpaces
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex

/-!
# Adjoints preserve limits and colimits of quasicategories

Restricting cones over the entire limit cone to cones over its base diagram is a trivial
fibration. The adjunction comparisons on the spaces of cones with specified apex
intertwine this restriction. Thus the corresponding restriction for the image cone under
the right adjoint is fibrewise a weak homotopy equivalence, and it is a trivial fibration.
The dual assertion for left adjoints follows by passing to opposite quasicategories.

## References

* J. Lurie, *Higher Topos Theory*, §5.2.2.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  SSet SSet.QCat

namespace CategoryTheory.Bicategory.Adjunction

open SSet.slice

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

include adj in
/-- A right adjoint preserves terminal vertices, by the mapping-space adjunction. -/
theorem isTerminalVertex_map {d : D.obj _⦋0⦌} (hd : D.obj.IsTerminalVertex d) :
    C.obj.IsTerminalVertex (G.hom.app _ d) := by
  rw [isTerminalVertex_iff_forall_isWeaklyContractible_rightMappingSpace] at hd ⊢
  intro c
  obtain ⟨_, h⟩ := adj.exists_homotopy_unit
  obtain ⟨e, _, he⟩ := h c
  have := adj.isWeakHomotopyEquivalence_map_comp_precomp c d e he
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (rightMappingSpace.map (F.hom.app _ c) d G.hom ≫ rightMappingSpace.precomp (G.hom.app _ d) e)).1
      (hd (F.hom.app _ c))

section coneComparison

variable {C' D' : SSet.{u}} [C'.Quasicategory] [D'.Quasicategory]
  {F' : C' ⟶ D'} {G' : D' ⟶ C'} (H : Homotopy (𝟙 C') (F' ≫ G'))

private lemma isIso_restrictionClass_image {K L : SSet.{u}} {p : K ⟶ D'} {q : L ⟶ D'}
    (i : L ⟶ K) (hi : i ≫ p = q) (x : C' _⦋0⦌)
    (hp : IsIso (pushforwardClass (p := p) G' rfl (F'.app _ x) ≫
      RightFibration.transportClass (π (p ≫ G')) (H.component x)))
    (hq : IsIso (pushforwardClass (p := q) G' rfl (F'.app _ x) ≫
      RightFibration.transportClass (π (q ≫ G')) (H.component x)))
    (h : IsIso (restrictionClass i hi (F'.app _ x))) :
    IsIso (restrictionClass (p := p ≫ G') (q := q ≫ G') i
      (by rw [← Category.assoc, hi]) x) := by
  let e : Edge x (G'.app _ (F'.app _ x)) := H.component x
  let a := pushforwardClass (p := p) G' rfl (F'.app _ x) ≫
    RightFibration.transportClass (π (p ≫ G')) e
  let b := pushforwardClass (p := q) G' rfl (F'.app _ x) ≫
    RightFibration.transportClass (π (q ≫ G')) e
  have hs : a ≫ restrictionClass (p := p ≫ G') i (by rw [← Category.assoc, hi]) x =
      restrictionClass i hi (F'.app _ x) ≫ b := by
    dsimp only [a, b]
    rw [Category.assoc]
    erw [transportClass_comp_restrictionClass (p := p ≫ G') (q := q ≫ G') i
      (by rw [← Category.assoc, hi]) e]
    erw [← restrictionClass_comp_pushforwardClass_assoc i hi G' rfl rfl (F'.app _ x)]
  have : IsIso a := hp
  have : IsIso b := hq
  apply (isIso_comp_left_iff a _).1
  rw [hs]
  infer_instance

private lemma isLimit_map_of_comparison {K : SSet.{u}} {p : K ⟶ D'} {c : (slice p) _⦋0⦌}
    (hc : IsLimit p c)
    (hbase : ∀ x : C' _⦋0⦌, IsIso (pushforwardClass (p := p) G' rfl (F'.app _ x) ≫
      RightFibration.transportClass (π (p ≫ G')) (H.component x)))
    (hcone : ∀ x : C' _⦋0⦌, IsIso (pushforwardClass (p := (objEquiv c).val) G' rfl (F'.app _ x) ≫
      RightFibration.transportClass (π ((objEquiv c).val ≫ G')) (H.component x))) :
    IsLimit (p ≫ G') ((map (𝟙 K) G' (by simp)).app _ c) := by
  rw [isLimit_iff_forall_isIso_restrictionClass] at hc ⊢
  intro x
  let i := join.inr Δ[0] K
  let p' := (objEquiv c).val
  have hp' : i ≫ p' = p := (objEquiv c).property
  have h := isIso_restrictionClass_image H i hp' x (hcone x) (hbase x) (hc (F'.app _ x))
  have he : (objEquiv ((map (p := p) (q := p ≫ G') (𝟙 K) G' (by simp)).app _ c)).val =
      p' ≫ G' := by
    rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]
  -- Identify the diagram of the mapped cone using the formula for `slice.map`.
  let s : { s : Δ[0].join K ⟶ C' // i ≫ s = p ≫ G' } :=
    ⟨p' ≫ G', by rw [← Category.assoc, hp']⟩
  have hs : objEquiv ((map (p := p) (q := p ≫ G') (𝟙 K) G' (by simp)).app _ c) = s :=
    Subtype.ext he
  have hh : IsIso (restrictionClass i s.property x) := h
  exact (congrArg (fun s : { s : Δ[0].join K ⟶ C' // i ≫ s = p ≫ G' } ↦
    IsIso (restrictionClass i s.property x)) hs).mpr hh

end coneComparison

include adj in
/-- **Right adjoints of quasicategories preserve limits.** The image of a limit cone of
any simplicial diagram under the right adjoint is a limit cone of the image diagram. -/
theorem isLimit_map {K : SSet.{u}} {p : K ⟶ D.obj} {c : (slice p) _⦋0⦌} (hc : IsLimit p c) :
    IsLimit (p ≫ G.hom) ((map (𝟙 K) G.hom (by simp)).app _ c) := by
  obtain ⟨H, hH⟩ := homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  exact isLimit_map_of_comparison H hc (adj.isIso_coneComparison H hH p)
    (adj.isIso_coneComparison H hH (objEquiv c).val)

include adj in
/-- **Left adjoints of quasicategories preserve colimits.** The image of a colimit cocone
of any simplicial diagram under the left adjoint is a colimit cocone of the image diagram. -/
theorem isColimit_map {K : SSet.{u}} {p : K ⟶ C.obj} {c : (coslice p) _⦋0⦌}
    (hc : coslice.IsColimit p c) :
    coslice.IsColimit (p ≫ F.hom) ((coslice.map (𝟙 K) F.hom (by simp)).app _ c) := by
  rw [coslice.isColimit_map_iff_isLimit_op (𝟙 K) F.hom (by simp) (opFunctor.map_id K) rfl]
  obtain ⟨J, hJ⟩ := homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
  exact isLimit_map_of_comparison (F' := opFunctor.map G.hom) (G' := opFunctor.map F.hom)
    J.op ((coslice.isColimit_iff_isLimit_op c).1 hc)
    (adj.isIso_coneComparison_op J hJ _) (adj.isIso_coneComparison_op J hJ _)

/-- A right adjoint preserves limits of every supported indexing size. -/
theorem preservesLimitsOfSize {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) : PreservesLimitsOfSize.{w, u} G.hom where
  isLimit_map K p q h c hc := by
    simp only [Category.id_comp] at h
    subst q
    exact adj.isLimit_map hc

/-- A left adjoint preserves colimits of every supported indexing size. -/
theorem preservesColimitsOfSize {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) : PreservesColimitsOfSize.{w, u} F.hom where
  isColimit_map K p q h c hc := by
    simp only [Category.id_comp] at h
    subst q
    exact adj.isColimit_map hc

end CategoryTheory.Bicategory.Adjunction
