/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange
public import TauCeti.AlgebraicGeometry.Limits.Affine.Covering

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Limits.BaseChange

/-!
# Descent of étale covering families along inverse limits

A family of étale morphisms to one stage covers the inverse limit if and only if it covers
after base change to some later stage. This supplies the covering part of the comparison
between the stage and limit small étale sites used for continuity in degree zero. For a
quasi-compact common target in a stage small étale site, cover descent follows by
applying eventual open containment to the system pulled back to that target.

## References

* [Stacks Project, Lemma 32.4.10](https://stacks.math.columbia.edu/tag/05F4)
* [Stacks Project, Lemma 59.51.2](https://stacks.math.columbia.edu/tag/0EYL)
-/

public section

open CategoryTheory Limits Topology

namespace AlgebraicGeometry.Scheme

universe u v

variable {J : Type u} [SmallCategory J] [IsCofiltered J]
variable {D : J ⥤ Scheme.{u}} [∀ j, CompactSpace (D.obj j)]
  [∀ {j k : J} (g : j ⟶ k), IsAffineHom (D.map g)]

section Covers

variable {S : Scheme.{u}} {ι : Type v} {X : ι → Scheme.{u}}

/-- The family of arrows to the terminal object obtained by pulling back a family of étale
schemes. -/
noncomputable def etalePullbackFamily (f : ∀ a, X a ⟶ S) [∀ a, Etale (f a)]
    {T : Scheme.{u}} (p : T ⟶ S) (a : ι) :
    Etale.mk (pullback.snd (f a) p) ⟶ Etale.mk (𝟙 T) :=
  MorphismProperty.Over.homMk (pullback.snd (f a) p) (Category.comp_id _)

/-- The arrows of the pulled-back cover have the canonical second projections as their
underlying scheme morphisms. -/
@[simp]
theorem etalePullbackFamily_left (f : ∀ a, X a ⟶ S) [∀ a, Etale (f a)]
    {T : Scheme.{u}} (p : T ⟶ S) (a : ι) :
    (etalePullbackFamily f p a).left = pullback.snd (f a) p :=
  (rfl)

end Covers

/-- A family of étale schemes at a fixed stage covers the terminal object of the small étale
site of the limit exactly when it covers at a later stage. -/
theorem ofArrows_etalePullbackFamily_mem_smallEtaleTopology_iff_of_isLimit
    {c : Cone D} (hc : IsLimit c) {i : J} {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ a, X a ⟶ D.obj i) [∀ a, Etale (f a)] :
    Sieve.ofArrows _ (etalePullbackFamily f (c.π.app i)) ∈
        smallEtaleTopology c.pt (Etale.mk (𝟙 c.pt)) ↔
      ∃ (j : J) (g : j ⟶ i), Sieve.ofArrows _ (etalePullbackFamily f (D.map g)) ∈
        smallEtaleTopology (D.obj j) (Etale.mk (𝟙 (D.obj j))) := by
  simp only [ofArrows_mem_smallEtaleTopology_iff, etalePullbackFamily_left]
  exact jointlySurjective_pullback_iff_of_isLimit hc f fun a ↦ (f a).isOpenMap

open TauCeti.AlgebraicGeometry.Scheme

/-- A family of maps in a stage small étale site which covers on base change to the
limit already covers on base change to some later stage. The common target is any
quasi-compact étale object at the original stage. -/
theorem exists_ofArrows_smallEtaleBaseChange_mem_of_isLimit
    {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} (hc : IsLimit c) {i : I} {V : (D.obj i).Etale} [CompactSpace V.left]
    {ι : Type*} {U : ι → (D.obj i).Etale} (f : ∀ a, U a ⟶ V)
    (hf : Sieve.ofArrows _ (fun a ↦ (c.π.app i).smallEtaleBaseChange.map (f a)) ∈
      c.pt.smallEtaleTopology ((c.π.app i).smallEtaleBaseChange.obj V)) :
    ∃ (j : I) (q : j ⟶ i), Sieve.ofArrows _ (fun a ↦ (D.map q).smallEtaleBaseChange.map (f a)) ∈
      (D.obj j).smallEtaleTopology ((D.map q).smallEtaleBaseChange.obj V) := by
  let W : V.left.Opens := ⟨⋃ a, Set.range (f a).left,
    isOpen_iUnion fun a ↦ (f a).left.isOpenMap.isOpen_range⟩
  have cover {T : Scheme.{u}} (g : T ⟶ D.obj i) :
      Sieve.ofArrows _ (fun a ↦ g.smallEtaleBaseChange.map (f a)) ∈
        T.smallEtaleTopology (g.smallEtaleBaseChange.obj V) ↔
      pullback.snd g V.hom ⁻¹ᵁ W = ⊤ := by
    rw [ofArrows_mem_smallEtaleTopology_iff, g.iUnion_range_smallEtaleBaseChange_map_left]
    have h : (pullback.fst V.hom g ⁻¹ᵁ W = ⊤) ↔ pullback.snd g V.hom ⁻¹ᵁ W = ⊤ := by
      constructor
      · intro h
        rw [← pullbackSymmetry_hom_comp_fst g V.hom, Hom.comp_preimage, h, Hom.preimage_top]
      · intro h
        rw [← pullbackSymmetry_inv_comp_snd g V.hom, Hom.comp_preimage, h, Hom.preimage_top]
    refine Iff.trans ?_ h
    -- Equality of opens is equality of the underlying subsets.
    let Z : Scheme.{u} := pullback V.hom g
    change ((↑(pullback.fst V.hom g ⁻¹ᵁ W) : Set Z) = ↑(⊤ : Z.Opens)) ↔ _
    exact ⟨fun eq ↦ SetLike.coe_injective eq, congrArg fun T : Z.Opens ↦ (T : Set Z)⟩
  let r : V.left ⟶ D.obj i := V.hom
  let D' := D.pullbackOver r
  have : ∀ j : Over i, CompactSpace (D'.obj j) := fun j ↦
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map j.hom) r)
  let c' := c.pullbackOver r
  let i₀ : Over i := Over.mk (𝟙 i)
  let w : (D'.obj i₀).Opens := pullback.snd (D.map i₀.hom) r ⁻¹ᵁ W
  have hlim : c'.π.app i₀ ⁻¹ᵁ w = ⊤ := by
    rw [← Hom.comp_preimage, c.pullbackOver_π_app_snd r i₀]
    exact (cover _).mp hf
  obtain ⟨j, q, hq⟩ := AlgebraicGeometry.exists_map_eq_top D' c' (hc.pullbackOver r) w hlim
  have hstage : pullback.snd (D.map j.hom) r ⁻¹ᵁ W = ⊤ := by
    rw [← D.pullbackOver_map_snd r q, Hom.comp_preimage]
    exact hq
  exact ⟨j.left, j.hom, (cover _).mpr hstage⟩

end AlgebraicGeometry.Scheme
