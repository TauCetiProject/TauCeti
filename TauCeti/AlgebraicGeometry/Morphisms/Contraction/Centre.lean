/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Descent.Contraction
import TauCeti.AlgebraicGeometry.Fibers.Composition

/-!
# Uniqueness of contractions with singleton centre

If a morphism of schemes `c : X ⟶ Y` has centre a closed singleton `{q}` with scheme-theoretic
fibre `E`, then two points of `X` have the same image under `c` if and only if they coincide or
both lie in `E` (`AlgebraicGeometry.Scheme.Hom.apply_eq_iff_of_centre_eq_singleton`). Consequently,
any two contractions (`TauCeti.AlgebraicGeometry.IsContraction`) out of `X` whose centres are
closed singletons with the same scheme-theoretic fibre `E` have targets unique up to unique
isomorphism (`AlgebraicGeometry.Scheme.Hom.existsUnique_iso_of_isContraction`).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Two points of `X` have the same image under a morphism `c : X ⟶ Y` whose centre is a closed
singleton `{q}` with fibre `E` if and only if they are equal or both lie in `E`. -/
theorem apply_eq_iff_of_centre_eq_singleton {X Y : Scheme.{u}} {E : X.IdealSheafData}
    (c : X ⟶ Y) {q : Y} (hq : IsClosed ({q} : Set Y)) (hc : c.centre = {q})
    (hfib : (Y.fromSpecResidueField q).ker.comap c = E) (x y : X) :
    c x = c y ↔ x = y ∨ (x ∈ (E.support : Set X) ∧ y ∈ (E.support : Set X)) := by
  have hE : (E.support : Set X) = c ⁻¹' {q} := by
    rw [← hfib, c.coe_support_comap_ker_fromSpecResidueField hq]
  constructor
  · intro hxy
    by_cases hxq : c x = q
    · right
      rw [hE, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨hxq, hxy ▸ hxq⟩
    · left
      have hxiso : c x ∈ c.isoLocus := by
        rw [← SetLike.mem_coe, ← c.compl_centre, hc]
        exact hxq
      have hyiso : c y ∈ c.isoLocus := hxy ▸ hxiso
      exact c.injOn_preimage_isoLocus hxiso hyiso hxy
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [hE, Set.mem_preimage, Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm

/-- **Uniqueness of contractions with singleton centre.** Two contractions `c₁ : X ⟶ Y₁` and
`c₂ : X ⟶ Y₂` whose centres are closed singletons with the same scheme-theoretic fibre `E` have
targets unique up to unique isomorphism identifying `c₁` with `c₂`. -/
theorem existsUnique_iso_of_isContraction {X Y₁ Y₂ : Scheme.{u}} {E : X.IdealSheafData}
    (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂) [IsContraction c₁] [IsContraction c₂]
    {q₁ : Y₁} {q₂ : Y₂} (hq₁ : IsClosed ({q₁} : Set Y₁)) (hq₂ : IsClosed ({q₂} : Set Y₂))
    (hc₁ : c₁.centre = {q₁}) (hc₂ : c₂.centre = {q₂})
    (hfib₁ : (Y₁.fromSpecResidueField q₁).ker.comap c₁ = E)
    (hfib₂ : (Y₂.fromSpecResidueField q₂).ker.comap c₂ = E) :
    ∃! e : Y₁ ≅ Y₂, c₁ ≫ e.hom = c₂ :=
  existsUnique_iso_of_universallyClosed c₁ c₂
    (fun U ↦ IsContraction.isIso_app U) (fun U ↦ IsContraction.isIso_app U)
    fun x y ↦ (c₁.apply_eq_iff_of_centre_eq_singleton hq₁ hc₁ hfib₁ x y).trans
      (c₂.apply_eq_iff_of_centre_eq_singleton hq₂ hc₂ hfib₂ x y).symm

end AlgebraicGeometry.Scheme.Hom
