/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Affine.Transition

import TauCeti.Topology.Spectral.Limits.Detection

/-!
# Open families and constructible containment under affine inverse limits

For cofiltered limits of quasi-compact schemes with affine transition maps, a jointly
surjective family of open maps descends to a later stage. With quasi-separated stages,
the image of the limit lying in a constructible subset is also eventually detected.

* [Stacks Project, Lemma 32.4.10](https://stacks.math.columbia.edu/tag/05F4)
* [Stacks Project, Lemma 32.8.15](https://stacks.math.columbia.edu/tag/07RR)
-/

public section

open CategoryTheory Limits Topology

namespace AlgebraicGeometry.Scheme

universe u v

variable {J : Type u} [SmallCategory J] [IsCofiltered J]
variable {D : J ⥤ Scheme.{u}} [∀ j, CompactSpace (D.obj j)]
  [∀ {j k : J} (g : j ⟶ k), IsAffineHom (D.map g)]

section Constructible

variable [∀ j, QuasiSeparatedSpace (D.obj j)]

/-- If the image of the inverse limit is contained in a constructible subset of one stage,
then the image of a later transition map is contained in that subset. -/
theorem exists_range_subset_of_isConstructible_of_isLimit
    {c : Cone D} (hc : IsLimit c) {i : J} {U : Set (D.obj i)}
    (hU : IsConstructible U) (h : Set.range (c.π.app i) ⊆ U) :
    ∃ (j : J) (g : j ⟶ i), Set.range (D.map g) ⊆ U := by
  have hlimit : (c.π.app i) ⁻¹' Uᶜ = ∅ := by
    rw [Set.preimage_compl, Set.compl_empty_iff, Set.preimage_eq_univ_iff]
    exact h
  let F := D ⋙ Scheme.forgetToTop
  have hSpec (j : J) : SpectralSpace (F.obj j) := by
    -- The composed forgetful functor has the scheme's point type with its topology.
    -- Use that type to construct the spectral structure from the scheme instances.
    change SpectralSpace (D.obj j)
    exact {}
  have hF {j k : J} (g : j ⟶ k) : IsSpectralMap (F.map g) :=
    (D.map g).isSpectralMap
  let c' := Scheme.forgetToTop.mapCone c
  have hc' : IsLimit c' := isLimitOfPreserves Scheme.forgetToTop hc
  obtain ⟨j, g, hg⟩ := TopCat.exists_preimage_eq_empty_of_isProConstructible F
    (fun g ↦ hF g) c' hc' hU.compl.isProConstructible hlimit
  have hg' : (D.map g) ⁻¹' Uᶜ = ∅ := hg
  rw [Set.preimage_compl, Set.compl_empty_iff, Set.preimage_eq_univ_iff] at hg'
  exact ⟨j, g, hg'⟩

end Constructible

/-- A family of open morphisms is jointly surjective on the limit exactly when it is jointly
surjective after base change to some later stage. -/
theorem jointlySurjective_pullback_iff_of_isLimit
    {c : Cone D} (hc : IsLimit c) {i : J} {ι : Type v}
    {X : ι → Scheme.{u}} (f : ∀ a, X a ⟶ D.obj i) (hf : ∀ a, IsOpenMap (f a)) :
    (⋃ a, Set.range (pullback.snd (f a) (c.π.app i))) = Set.univ ↔
      ∃ (j : J) (g : j ⟶ i), ⋃ a, Set.range (pullback.snd (f a) (D.map g)) = Set.univ := by
  constructor
  · intro h
    simp only [Pullback.range_snd, ← Set.preimage_iUnion, Set.preimage_eq_univ_iff] at h ⊢
    let U : (D.obj i).Opens := ⟨⋃ a, Set.range (f a),
      isOpen_iUnion fun a ↦ (hf a).isOpen_range⟩
    have hU : c.π.app i ⁻¹ᵁ U = ⊤ := by
      apply SetLike.coe_injective
      -- The carrier of the inverse-image open is the preimage of the union of ranges.
      -- Display the carrier explicitly to apply the set-theoretic preimage criterion.
      change (c.π.app i) ⁻¹' (⋃ a, Set.range (f a)) = Set.univ
      exact Set.preimage_eq_univ_iff.mpr h
    obtain ⟨j, g, hg⟩ := AlgebraicGeometry.exists_map_eq_top D c hc U hU
    -- Taking carriers turns the eventual open-set equality into the analogous set equality.
    have hg' : D.map g ⁻¹' ⋃ a, Set.range (f a) = Set.univ :=
      congrArg (fun V : (D.obj j).Opens ↦ (V : Set (D.obj j))) hg
    exact ⟨j, g, Set.preimage_eq_univ_iff.mp hg'⟩
  rintro ⟨j, g, hg⟩
  simp only [Pullback.range_snd, ← Set.preimage_iUnion] at hg ⊢
  have hcomp : c.π.app j ≫ D.map g = c.π.app i := c.w g
  rw [← hcomp, Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, hg, Set.preimage_univ]

end AlgebraicGeometry.Scheme
