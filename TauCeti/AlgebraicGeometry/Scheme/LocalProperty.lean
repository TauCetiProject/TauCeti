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

open CategoryTheory

variable {X Y : Scheme.{u}}
    (P : ∀ R : Type u, [CommRing R] → Prop)
    (iso : ∀ {R S : Type u} [CommRing R] [CommRing S], (R ≃+* S) → P R → P S)

include iso

/-- An isomorphism-invariant property of all affine section rings pulls back along an
open immersion. -/
theorem forall_affineOpens_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f]
    (h : ∀ U : Y.affineOpens, P Γ(Y, U)) (U : X.affineOpens) : P Γ(X, U) :=
  iso (f.appIso U).commRingCatIsoToRingEquiv (h ⟨_, U.property.image_of_isOpenImmersion f⟩)

/-- Affine neighbourhoods with a given ring property on the members of an open cover
give such neighbourhoods on the base. -/
theorem forall_exists_affineOpen_of_openCover (𝒰 : X.OpenCover)
    (h : ∀ i, ∀ x : 𝒰.X i, ∃ U : (𝒰.X i).affineOpens,
      x ∈ (U : (𝒰.X i).Opens) ∧ P Γ(𝒰.X i, U)) (x : X) :
    ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ P Γ(X, U) := by
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨U, hy, hU⟩ := h i y
  exact ⟨⟨_, U.property.image_of_isOpenImmersion (𝒰.f i)⟩, ⟨y, hy, rfl⟩,
    iso ((𝒰.f i).appIso U).symm.commRingCatIsoToRingEquiv hU⟩

variable
    (away : ∀ {R : Type u} [CommRing R] (f : R), P R → P (Localization.Away f))
    (glue : ∀ {R : Type u} [CommRing R] {s : Finset R}, Ideal.span (s : Set R) = ⊤ →
      (∀ f : s, P (Localization.Away f.val)) → P R)

include away glue

/-- A ring property stable under isomorphism and principal localization and local for
finite principal covers can be tested on any affine open cover. -/
theorem forall_affineOpens_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.affineOpens)
    (hc : (⨆ i, U i : X.Opens) = ⊤) :
    (∀ V : X.affineOpens, P Γ(X, V)) ↔ ∀ i, P Γ(X, U i) := by
  refine ⟨fun h i ↦ h _, fun hU V ↦ ?_⟩
  have e (W : X.affineOpens) (f : Γ(X, W)) :
      Localization.Away f ≃+* Γ(X, X.basicOpen f) := by
    have := W.prop.isLocalization_basicOpen f
    exact (IsLocalization.algEquiv (.powers f) _ _).toRingEquiv
  induction V using of_affine_open_cover U hc with
  | basicOpen W f hW => exact iso (e W f) (away f hW)
  | openCover W s hs hW => exact glue hs fun f ↦ iso (e W f.val).symm (hW f)
  | hU => exact hU _

/-- A ring property invariant under isomorphism, preserved by principal localization and
local for finite principal covers holds on all affine opens if and only if every point has
an affine neighbourhood with the property. -/
theorem forall_affineOpens_iff_forall_exists_of_localization (X : Scheme.{u}) :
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
  exact (forall_affineOpens_iff_of_iSup_eq_top P iso away glue U hc).mpr hU V

/-- A property local for principal covers holds on all affine opens of a spectrum
exactly when it holds on the original ring. -/
theorem forall_affineOpens_Spec_iff (R : CommRingCat.{u}) :
    (∀ U : (Spec R).affineOpens, P Γ(Spec R, U)) ↔ P R := by
  refine ⟨fun h ↦ iso (ΓSpecIso R).commRingCatIsoToRingEquiv
    (h ⟨⊤, isAffineOpen_top _⟩), fun h ↦ ?_⟩
  apply ((Spec R).forall_affineOpens_iff_forall_exists_of_localization P iso away glue).mpr
  exact fun x ↦ ⟨⟨⊤, isAffineOpen_top _⟩, TopologicalSpace.Opens.mem_top x,
    iso (ΓSpecIso R).symm.commRingCatIsoToRingEquiv h⟩

end AlgebraicGeometry.Scheme
