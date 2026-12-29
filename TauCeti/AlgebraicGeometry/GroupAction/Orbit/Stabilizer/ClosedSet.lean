/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Closure
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Slice
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Stabilizers of closed sets are Zariski closed

Let a group scheme `G` over a field act on a scheme `X`. The rational points of `G` act on the
underlying space of `X` by translation (`TauCeti.SchemeAction.translationMulAction`). This file
shows that the stabilizer of a closed subset `Z` of `X` is Zariski closed among the rational points
of `G`. No finiteness hypothesis on `G` or `X` is needed, and the field is arbitrary.

For a rational point `x` of `Z` the condition `g • x ∈ Z` on `g` is closed, so the closure of the
stabilizer of `Z` is carried into `Z` by the orbit morphism of `x`. In general `Z` has few rational
points. The same argument is then applied to the action morphism `G × Z ⟶ X`: the points of `G × Z`
over a rational point `g` of `G` are the pairs `(g, z)`, and the projection `G × Z ⟶ G` is open, so
the preimage of the closure of the stabilizer lies in the closure of the preimage.

## Main results

* `TauCeti.SchemeAction.closure_pointValue_stabilizer_subset`: the orbit morphism of a rational
  point of a closed set `Z` carries the Zariski closure of the stabilizer of `Z` into `Z`.
* `TauCeti.SchemeAction.pointValue_mem_closure_stabilizer_iff`: a rational point of `G` lies in the
  Zariski closure of the stabilizer of a closed set exactly when it lies in the stabilizer.
* `TauCeti.SchemeAction.exists_comp_ofPointSubgroup_stabilizer_arrow_iff`: over a perfect field, the
  stabilizer of a closed set is the group of rational points of its reduced closure.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory ModObj AlgebraicGeometry
open scoped MonObj Pointwise

universe u

namespace TauCeti.SchemeAction

variable {K : Type u} [Field K] {G X : Over (Spec (.of K))} [GrpObj G] [ModObj G X]

/-- If a rational point `x` lies in a closed set `Z`, then the orbit morphism `g ↦ g • x` carries
the Zariski closure of the underlying points of the stabilizer of `Z` into `Z`. -/
theorem closure_pointValue_stabilizer_subset {Z : Set X.left} (hZ : IsClosed Z)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ X} (hx : Over.pointValue x ∈ Z) :
    letI := translationMulAction G X
    closure (Over.pointValue ''
        (MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) Z : Set (𝟙_ _ ⟶ G))) ⊆
      (orbitMap G x).left ⁻¹' Z := by
  let := translationMulAction G X
  refine closure_minimal ?_ (hZ.preimage (orbitMap G x).left.continuous)
  rintro _ ⟨g, hg, rfl⟩
  have h : Over.pointValue (g • x) = g • Over.pointValue x :=
    (translationMulAction_smul_apply g x _).symm
  rw [Set.mem_preimage, ← Over.pointValue_comp, comp_orbitMap, toUnit_unit, Category.id_comp, h]
  exact (MulAction.mem_stabilizer_set.1 hg _).2 hx

/-- A rational point in the Zariski closure of the stabilizer of a closed set `Z` carries `Z` into
itself. -/
private theorem mapsTo_smul_of_pointValue_mem_closure {Z : Set X.left} (hZ : IsClosed Z)
    {g : 𝟙_ (Over (Spec (.of K))) ⟶ G} (hg : letI := translationMulAction G X
      Over.pointValue g ∈ closure (Over.pointValue ''
        (MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) Z : Set (𝟙_ _ ⟶ G)))) :
    letI := translationMulAction G X
    Set.MapsTo (g • ·) Z Z := by
  let := translationMulAction G X
  -- Let `ζ : T ⟶ X` be the reduced closed subscheme on `Z`, and `a : G ⊗ T ⟶ X` the action.
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩
  let T : Over (Spec (.of K)) := Over.mk (I.subschemeι ≫ X.hom)
  let ζ : T ⟶ X := Over.homMk I.subschemeι rfl
  have hζ : Set.range ζ.left = Z :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨Z, hZ⟩)
  let a : G ⊗ T ⟶ X := fst G T • (snd G T ≫ ζ)
  let s (h : 𝟙_ (Over (Spec (.of K))) ⟶ G) : T ⟶ G ⊗ T := lift (toUnit T ≫ h) (𝟙 T)
  have ha (h : 𝟙_ (Over (Spec (.of K))) ⟶ G) (t : T.left) :
      a.left ((s h).left t) = h • ζ.left t := by
    have : s h ≫ a = ζ ≫ (translation X h).hom := by
      rw [comp_translation_hom, comp_smul, lift_fst, lift_snd_assoc, Category.id_comp]
    rw [translationMulAction_smul, ← Scheme.Hom.comp_apply, ← Over.comp_left, this, Over.comp_left,
      Scheme.Hom.comp_apply]
  have : UniversallyOpen (fst G T).left := by
    rw [Over.fst_left]
    infer_instance
  -- The points of `G ⊗ T` over the stabilizer are carried into `Z`, hence so is their closure.
  have hsub : closure ((fst G T).left ⁻¹' (Over.pointValue ''
      (MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) Z : Set (𝟙_ _ ⟶ G)))) ⊆
        a.left ⁻¹' Z := by
    refine closure_minimal ?_ (hZ.preimage a.left.continuous)
    rintro w ⟨h, hh, hw⟩
    obtain ⟨t, rfl, -⟩ := Scheme.exists_preimage_of_isPullback
      (Over.isPullback_lift_toUnit_comp_id (Y := T) h) w _ hw.symm
    rw [Set.mem_preimage, ha]
    exact (MulAction.mem_stabilizer_set.1 hh _).2 (hζ ▸ Set.mem_range_self t)
  intro z hz
  obtain ⟨t, rfl⟩ := hζ.symm ▸ hz
  have hst : (fst G T).left ((s g).left t) = Over.pointValue g := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, Over.comp_left,
      Scheme.Hom.comp_apply]
    exact congrArg g.left (Subsingleton.elim _ _)
  have h := hsub ((fst G T).left.isOpenMap.preimage_closure_subset_closure_preimage
    (Set.mem_preimage.2 (hst ▸ hg)))
  rwa [Set.mem_preimage, ha] at h

/-- **The stabilizer of a closed set is Zariski closed.** Let a group scheme over a field act on a
scheme `X`, and let `Z` be a closed set of points of `X`. A rational point of the group scheme
lies in the Zariski closure of the underlying points of the stabilizer of `Z` exactly when it
stabilizes `Z`. -/
theorem pointValue_mem_closure_stabilizer_iff {Z : Set X.left} (hZ : IsClosed Z)
    {g : 𝟙_ (Over (Spec (.of K))) ⟶ G} :
    letI := translationMulAction G X
    Over.pointValue g ∈ closure (Over.pointValue ''
        (MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) Z : Set (𝟙_ _ ⟶ G))) ↔
      g ∈ MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) Z := by
  let := translationMulAction G X
  refine ⟨fun hg ↦ TauCeti.mem_stabilizer_set_iff_mapsTo.2
    ⟨mapsTo_smul_of_pointValue_mem_closure hZ hg, mapsTo_smul_of_pointValue_mem_closure hZ ?_⟩,
    fun hg ↦ subset_closure ⟨g, hg, rfl⟩⟩
  -- Inversion is continuous and carries the stabilizer into itself.
  have hinv : Set.MapsTo ι[G].left
      (Over.pointValue '' (MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) Z :
        Set (𝟙_ _ ⟶ G)))
      (Over.pointValue '' (MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) Z :
        Set (𝟙_ _ ⟶ G))) := by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h⁻¹, inv_mem hh, by rw [Hom.inv_def, Over.pointValue_comp]⟩
  rw [Hom.inv_def, Over.pointValue_comp]
  exact hinv.closure ι[G].left.continuous hg

/-- **The stabilizer of a closed set as a reduced closed subgroup scheme.** Let a group scheme over
a perfect field act on a scheme `X`. The rational points of the reduced Zariski closure of the
stabilizer of a closed set `Z` of points of `X` are exactly the points of the stabilizer. -/
theorem exists_comp_ofPointSubgroup_stabilizer_arrow_iff [PerfectField K]
    {Z : Set X.left} (hZ : IsClosed Z) {g : 𝟙_ (Over (Spec (.of K))) ⟶ G} :
    letI := translationMulAction G X
    (∃ q, q ≫ (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk G)
      (MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) Z)).val.arrow.hom.hom = g) ↔
        g ∈ MulAction.stabilizer (𝟙_ (Over (Spec (.of K))) ⟶ G) Z :=
  letI := translationMulAction G X
  (ClosedSubgroupScheme.exists_comp_ofPointSubgroup_arrow_iff _).trans
    (pointValue_mem_closure_stabilizer_iff hZ)

end TauCeti.SchemeAction
