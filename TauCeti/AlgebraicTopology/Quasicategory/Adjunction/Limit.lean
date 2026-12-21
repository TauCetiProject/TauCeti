/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.ConeSpaces
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits

/-!
# Adjoints preserve limits and colimits of quasicategories

Restricting cones over the entire limit cone to cones over its base diagram is a trivial
fibration. The adjunction comparisons on the spaces of cones with specified apex
intertwine this restriction. Thus the corresponding restriction for the image cone under
the right adjoint is fibrewise a weak homotopy equivalence, and it is a trivial fibration.
The dual assertion for left adjoints follows by passing to opposite quasicategories.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.2.3.5.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  SSet SSet.QCat SSet.Homotopy SSet.Edge

namespace CategoryTheory.Bicategory.Adjunction

open SSet.slice

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)

section coneComparison

variable {C' D' : SSet.{u}} [C'.Quasicategory] [D'.Quasicategory]
  {F' : C' ⟶ D'} {G' : D' ⟶ C'} (e : ∀ x : C' _⦋0⦌, Edge x (G'.app _ (F'.app _ x)))

private lemma isIso_restrictionClass_image {K L : SSet.{u}} {p : K ⟶ D'} {q : L ⟶ D'}
    (i : L ⟶ K) (hi : i ≫ p = q) (x : C' _⦋0⦌)
    (hp : IsIso (coneComparison G' p (F'.app _ x) (e x)))
    (hq : IsIso (coneComparison G' q (F'.app _ x) (e x)))
    (h : IsIso (restrictionClass i hi (F'.app _ x))) :
    IsIso (restrictionClass (p := p ≫ G') (q := q ≫ G') i
      (by rw [← Category.assoc, hi]) x) := by
  let a := coneComparison G' p (F'.app _ x) (e x)
  let b := coneComparison G' q (F'.app _ x) (e x)
  have hs : a ≫ restrictionClass (p := p ≫ G') i (by rw [← Category.assoc, hi]) x =
      restrictionClass i hi (F'.app _ x) ≫ b := by
    dsimp only [a, b]
    rw [coneComparison_def, coneComparison_def, Category.assoc]
    -- Match the fibre of the composed diagram with the proof-indexed restriction.
    erw [transportClass_comp_restrictionClass (p := p ≫ G') (q := q ≫ G') i
      (by rw [← Category.assoc, hi]) (e x)]
    -- Both target diagram indices are the same composite maps.
    erw [← restrictionClass_comp_pushforwardClass_assoc i hi G' rfl rfl (F'.app _ x)]
  have : IsIso a := hp
  have : IsIso b := hq
  apply (isIso_comp_left_iff a _).1
  rw [hs]
  infer_instance

private lemma isLimit_map_of_comparison {K : SSet.{u}} {p : K ⟶ D'} {c : (slice p) _⦋0⦌}
    (hc : IsLimit p c)
    (hbase : ∀ x : C' _⦋0⦌, IsIso (coneComparison G' p (F'.app _ x) (e x)))
    (hcone : ∀ x : C' _⦋0⦌, IsIso (coneComparison G' (objEquiv c).val (F'.app _ x) (e x))) :
    IsLimit (p ≫ G') ((map (𝟙 K) G' (by simp)).app _ c) := by
  rw [isLimit_iff_forall_isIso_restrictionClass] at hc ⊢
  intro x
  let i := join.inr Δ[0] K
  let p' := (objEquiv c).val
  have hp' : i ≫ p' = p := (objEquiv c).property
  have h := isIso_restrictionClass_image e i hp' x (hcone x) (hbase x) (hc (F'.app _ x))
  have he : (objEquiv ((map (p := p) (q := p ≫ G') (𝟙 K) G' (by simp)).app _ c)).val =
      p' ≫ G' := by
    rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]
  -- Identify the diagram of the mapped cone using the formula for `slice.map`.
  let s : { s : Δ[0].join K ⟶ C' // i ≫ s = p ≫ G' } :=
    ⟨p' ≫ G', by rw [← Category.assoc, hp']⟩
  have hs : objEquiv ((map (p := p) (q := p ≫ G') (𝟙 K) G' (by simp)).app _ c) = s :=
    Subtype.ext he
  -- The subtype s packages the diagram p' ≫ G' with the same restriction equality.
  have hh : IsIso (restrictionClass i s.property x) := h
  exact (congrArg (fun s : { s : Δ[0].join K ⟶ C' // i ≫ s = p ≫ G' } ↦
    IsIso (restrictionClass i s.property x)) hs).mpr hh

end coneComparison

include adj in
/-- **Right adjoints of quasicategories preserve limits.** The image of a limit cone of
any simplicial diagram under the right adjoint is a limit cone of the image diagram. -/
theorem rightAdjoint_isLimit_map {K : SSet.{u}} {p : K ⟶ D.obj} {c : (slice p) _⦋0⦌}
    (hc : IsLimit p c) :
    IsLimit (p ≫ G.hom) ((map (𝟙 K) G.hom (by simp)).app _ c) := by
  obtain ⟨H, hH⟩ := homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  have he (x : C.obj _⦋0⦌) : HomotopyCategory.homMk (H.component x) =
      (homotopyCategoryMap₂ adj.unit).toNatTrans.app (HomotopyCategory.mk x) := by
    -- Identify the underlying simplicial maps of the bicategorical unit.
    erw [← hH, homotopyCategoryMap₂_homotopyClass₂_app]
  exact isLimit_map_of_comparison H.component hc
    (fun x ↦ adj.isIso_coneComparison p x _ (he x))
    (fun x ↦ adj.isIso_coneComparison (objEquiv c).val x _ (he x))

include adj in
/-- **Left adjoints of quasicategories preserve colimits.** The image of a colimit cocone
of any simplicial diagram under the left adjoint is a colimit cocone of the image diagram. -/
theorem leftAdjoint_isColimit_map {K : SSet.{u}} {p : K ⟶ C.obj} {c : (coslice p) _⦋0⦌}
    (hc : coslice.IsColimit p c) :
    coslice.IsColimit (p ≫ F.hom) ((coslice.map (𝟙 K) F.hom (by simp)).app _ c) := by
  rw [coslice.isColimit_map_iff_isLimit_op (𝟙 K) F.hom (by simp) (opFunctor.map_id K) rfl]
  obtain ⟨J, hJ⟩ := homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
  have he (x : D.obj.op _⦋0⦌) : HomotopyCategory.homMk (J.op.component x).unop =
      (homotopyCategoryMap₂ adj.counit).toNatTrans.app
        (HomotopyCategory.mk (D.obj.opObjEquiv x)) := by
    -- Identify the underlying simplicial maps of the bicategorical counit.
    erw [Homotopy.component_op, Edge.unop_op, ← hJ, homotopyCategoryMap₂_homotopyClass₂_app]
    rfl
  exact isLimit_map_of_comparison (F' := opFunctor.map G.hom) (G' := opFunctor.map F.hom)
    J.op.component ((coslice.isColimit_iff_isLimit_op c).1 hc)
    (fun x ↦ adj.isIso_coneComparison_op _ x _ (he x))
    (fun x ↦ adj.isIso_coneComparison_op _ x _ (he x))

/-- A right adjoint preserves limits of every supported indexing size. -/
theorem rightAdjoint_preservesLimits {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) : PreservesLimitsOfSize.{w, u} G.hom where
  isLimit_map K p q h c hc := by
    simp only [Category.id_comp] at h
    subst q
    exact adj.rightAdjoint_isLimit_map hc

/-- A left adjoint preserves colimits of every supported indexing size. -/
theorem leftAdjoint_preservesColimits {C D : QCat.{max w u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) : PreservesColimitsOfSize.{w, u} F.hom where
  isColimit_map K p q h c hc := by
    simp only [Category.id_comp] at h
    subst q
    exact adj.leftAdjoint_isColimit_map hc

include adj in
/-- A right adjoint preserves terminal vertices. -/
theorem rightAdjoint_isTerminalVertex_map {d : D.obj _⦋0⦌} (hd : D.obj.IsTerminalVertex d) :
    C.obj.IsTerminalVertex (G.hom.app _ d) := by
  have := adj.rightAdjoint_preservesLimits.{0, u}
  exact PreservesLimitsOfSize.isTerminalVertex_map.{0, u} G.hom hd

include adj in
/-- A left adjoint preserves initial vertices. -/
theorem leftAdjoint_isInitialVertex_map {c : C.obj _⦋0⦌} (hc : C.obj.IsInitialVertex c) :
    D.obj.IsInitialVertex (F.hom.app _ c) := by
  have := adj.leftAdjoint_preservesColimits.{0, u}
  exact PreservesColimitsOfSize.isInitialVertex_map.{0, u} F.hom hc

end CategoryTheory.Bicategory.Adjunction
