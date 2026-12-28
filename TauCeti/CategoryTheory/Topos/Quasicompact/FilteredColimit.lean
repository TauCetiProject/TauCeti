/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Topos.Quasicompact
public import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import TauCeti.CategoryTheory.EffectiveEpi.Colimit

/-!
# Equality at a filtered stage for a quasicompact source

The theorem `TauCeti.Topos.IsQuasicompact.exists_map_eq_of_comp_ι_app_eq` gives the
injectivity step for sections of filtered colimits of sheaves of sets. The index category may be
filtered or empty. The given stage `i` witnesses nonemptiness. The target category must have
equalizers and colimits of shape `Under i`. These colimits must preserve equalizers.
The equalizers of the two maps after each transition from `i` cover the source. A finite
subcover suffices, so one transition makes the maps agree on the entire source.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.Topos

variable {C : Type u} [Category.{v} C]

/-- Two maps from a quasicompact object to a stage of a filtered diagram that agree
in the colimit agree after some transition out of that stage. -/
theorem IsQuasicompact.exists_map_eq_of_comp_ι_app_eq {X : C} (hX : IsQuasicompact X)
    [HasEqualizers C] {K : Type v} [Category.{v} K] [IsFilteredOrEmpty K]
    {F : K ⥤ C} {c : Cocone F} (hc : IsColimit c) {i : K}
    [HasColimitsOfShape (Under i) C]
    [PreservesLimitsOfShape WalkingParallelPair (colim (J := Under i) (C := C))]
    {f g : X ⟶ F.obj i} (h : f ≫ c.ι.app i = g ≫ c.ι.app i) :
    ∃ (j : K) (u : i ⟶ j), f ≫ F.map u = g ≫ F.map u := by
  classical
  let G := Under.forget i ⋙ F
  let a (z : X ⟶ F.obj i) : (Functor.const (Under i)).obj X ⟶ G :=
    ((F.mapCone (Under.forgetCone i)).extend z).π
  have := IsFiltered.isConnected (Under i)
  have hG := (Functor.Final.isColimitWhiskerEquiv (Under.forget i) c).symm hc
  have he : colimMap (a f) = colimMap (a g) := by
    have := hG.isIso_colimMap_ι
    apply (cancel_mono (colimMap (c.whisker (Under.forget i)).ι)).mp
    apply colimit.hom_ext
    intro j
    simp only [ι_colimMap_assoc, ι_colimMap]
    -- The extended cone has component z ≫ F.map j.hom by definition.
    -- The whiskered cocone uses the underlying stage of the arrow from i.
    change (f ≫ F.map j.hom) ≫ c.ι.app j.right ≫ _ = (g ≫ F.map j.hom) ≫ c.ι.app j.right ≫ _
    rw [Category.assoc, Category.assoc, c.w_assoc, ← Category.assoc, h, Category.assoc]
  let e := equalizer.ι (a f) (a g)
  have he' : IsIso (colimMap e) := by
    exact isIso_limit_cone_parallelPair_of_eq he
      (isLimitOfHasEqualizerOfPreservesLimit colim (a f) (a g))
  have hE := (Cocone.mk X e).isColimitOfIsIsoColimMapι
  obtain ⟨s, hs⟩ := (isQuasicompact_iff X).mp hX _ _ hE.effectiveEpiFamily
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists s
  refine ⟨k.right, k.hom, ?_⟩
  refine EffectiveEpiFamily.hom_ext (fun j : s ↦ (equalizer (a f) (a g)).obj j.val)
    (fun j ↦ e.app j.val) _ _ fun j ↦ ?_
  let u := (hk j.property).some
  -- The extended cone has (a z).app k = z ≫ F.map k.hom by definition.
  -- Fold these composites to use the equalizer condition at k.
  change e.app j.val ≫ (a f).app k = e.app j.val ≫ (a g).app k
  have hu : (equalizer (a f) (a g)).map u ≫ e.app k = e.app j.val := (Cocone.mk X e).w u
  rw [← hu, Category.assoc, Category.assoc]
  exact congrArg (fun t : equalizer (a f) (a g) ⟶ G ↦
    (equalizer (a f) (a g)).map u ≫ t.app k) (equalizer.condition (a f) (a g))

end TauCeti.Topos
