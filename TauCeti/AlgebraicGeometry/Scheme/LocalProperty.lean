/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Testing a ring property on affine neighbourhoods

Mathlib's affine communication lemma `AlgebraicGeometry.of_affine_open_cover` applies to
properties of affine opens. This version takes the restriction and gluing hypotheses on
rings, so that one can use locality results stated for the standard localizations.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme

/-- A ring property invariant under isomorphism, preserved by principal localization and
local for finite principal covers holds on all affine opens if and only if every point has
an affine neighbourhood with the property. -/
theorem forall_affineOpens_iff_forall_exists_of_localization (X : Scheme.{u})
    (P : ∀ R : Type u, [CommRing R] → Prop)
    (iso : ∀ {R S : Type u} [CommRing R] [CommRing S], (R ≃+* S) → P R → P S)
    (away : ∀ {R : Type u} [CommRing R] (f : R), P R → P (Localization.Away f))
    (glue : ∀ {R : Type u} [CommRing R] {s : Finset R}, Ideal.span (s : Set R) = ⊤ →
      (∀ f : s, P (Localization.Away f.val)) → P R) :
    (∀ U : X.affineOpens, P Γ(X, U)) ↔
      ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ P Γ(X, U) := by
  constructor
  · intro h x
    obtain ⟨U, hU, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    exact ⟨⟨U, hU⟩, hx, h _⟩
  intro h V
  choose U hx hU using h
  have hc : (⨆ x, U x : X.Opens) = ⊤ :=
    top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  have e (W : X.affineOpens) (f : Γ(X, W)) :
      Localization.Away f ≃+* Γ(X, X.basicOpen f) := by
    have := W.prop.isLocalization_basicOpen f
    exact (IsLocalization.algEquiv (.powers f) _ _).toRingEquiv
  induction V using of_affine_open_cover U hc with
  | basicOpen W f hW => exact iso (e W f) (away f hW)
  | openCover W s hs hW => exact glue hs fun f ↦ iso (e W f.val).symm (hW f)
  | hU => exact hU _

end AlgebraicGeometry.Scheme
