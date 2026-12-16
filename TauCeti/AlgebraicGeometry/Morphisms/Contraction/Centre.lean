/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Descent.Contraction
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField

/-!
# Contractions with singleton centre

The centre determines the isomorphism locus. If the centre is a singleton, the fibres
are determined by the preimage of that point. Consequently two contractions with singleton
centres and the same exceptional set have canonically isomorphic targets.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The complement of the point ideal of a singleton centre is the isomorphism locus. -/
theorem support_compl_ker_fromSpecResidueField_le_isoLocus {X Y : Scheme.{u}}
    (c : X ⟶ Y) {q : Y} (hc : c.centre = {q}) :
    (Y.fromSpecResidueField q).ker.support.compl ≤ c.isoLocus := by
  have hq : IsClosed ({q} : Set Y) := hc ▸ c.isClosed_centre
  rw [← SetLike.coe_subset_coe, Closeds.coe_compl, ← c.compl_centre, hc,
    Scheme.support_ker_fromSpecResidueField_of_isClosed hq]

/-- Two points have the same image under a morphism with singleton centre if and only if
they are equal or both belong to the fibre over that centre. -/
theorem apply_eq_iff_of_centre_eq_singleton {X Y : Scheme.{u}} (c : X ⟶ Y) {q : Y}
    (hc : c.centre = {q}) (x y : X) :
    c x = c y ↔ x = y ∨ (x ∈ c ⁻¹' {q} ∧ y ∈ c ⁻¹' {q}) := by
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hxy
    by_cases hxq : c x = q
    · exact Or.inr ⟨hxq, hxy ▸ hxq⟩
    · left
      have hxiso : c x ∈ c.isoLocus := by
        rw [← SetLike.mem_coe, ← c.compl_centre, hc]
        exact hxq
      have hyiso : c y ∈ c.isoLocus := hxy ▸ hxiso
      exact c.injOn_preimage_isoLocus hxiso hyiso hxy
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact hx.trans hy.symm

/-- Two contractions with singleton centres and the same exceptional set have targets unique up
to a unique isomorphism identifying the contractions. -/
theorem existsUnique_iso_of_isContraction {X Y₁ Y₂ : Scheme.{u}}
    (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂) [IsContraction c₁] [IsContraction c₂]
    {q₁ : Y₁} {q₂ : Y₂} (hc₁ : c₁.centre = {q₁}) (hc₂ : c₂.centre = {q₂})
    (hfib : c₁ ⁻¹' {q₁} = c₂ ⁻¹' {q₂}) :
    ∃! e : Y₁ ≅ Y₂, c₁ ≫ e.hom = c₂ := by
  apply existsUnique_iso_of_universallyClosed c₁ c₂
    (fun U ↦ IsContraction.isIso_app U) (fun U ↦ IsContraction.isIso_app U)
  intro x y
  rw [c₁.apply_eq_iff_of_centre_eq_singleton hc₁, c₂.apply_eq_iff_of_centre_eq_singleton hc₂, hfib]


/-- An isomorphism identifying two morphisms sends the first marked point to the second
when they have the same nonempty fibre. -/
theorem iso_hom_apply_eq_of_comp_eq {X Y₁ Y₂ : Scheme.{u}} (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂)
    {q₁ : Y₁} {q₂ : Y₂} (hfib : c₁ ⁻¹' {q₁} = c₂ ⁻¹' {q₂})
    (hne : (c₁ ⁻¹' {q₁}).Nonempty) (e : Y₁ ≅ Y₂) (he : c₁ ≫ e.hom = c₂) :
    e.hom q₁ = q₂ := by
  obtain ⟨x, hx⟩ := hne
  have hy : x ∈ c₂ ⁻¹' {q₂} := hfib ▸ hx
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
  rw [← hx, ← Scheme.Hom.comp_apply, he, hy]

end AlgebraicGeometry.Scheme.Hom
