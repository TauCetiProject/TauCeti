/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Covers by basic opens of quasi-affine opens

Basic opens of a quasi-affine open form a basis for its topology. Restrictions to those contained
in a given subopen detect equality of sections of the structure sheaf on that subopen. They are
also cover-dense in the site of opens contained in the quasi-affine open. The whole space of an
affine scheme is an affine, hence quasi-affine, open (`Scheme.Opens.isAffine_top`), so all of this
applies to its global functions.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Opens

variable {X : Scheme.{u}}

/-- The whole space of an affine scheme, as an open subscheme, is affine. -/
instance isAffine_top (X : Scheme.{u}) [IsAffine X] : IsAffine (⊤ : X.Opens).toScheme :=
  isAffineOpen_top X

/-- Every open contained in a quasi-affine open is covered by the basic opens of the latter
that it contains. -/
theorem le_iSup_basicOpen (U : X.Opens) [U.toScheme.IsQuasiAffine] {V : X.Opens} (hVU : V ≤ U) :
    V ≤ ⨆ g : {g : Γ(X, U) // X.basicOpen g ≤ V}, X.basicOpen g.val := by
  intro x hx
  obtain ⟨_, ⟨_, ⟨r, _, rfl⟩, rfl⟩, hr, hrV⟩ :=
    (IsQuasiAffine.isBasis_basicOpen U.toScheme).exists_subset_of_mem_open
      ((U.ι.mem_preimage (x := ⟨x, hVU hx⟩)).mpr (by rwa [U.ι_apply])) (U.ι ⁻¹ᵁ V).isOpen
  let g : Γ(X, U) := U.topIso.hom r
  have he : U.ι ''ᵁ U.toScheme.basicOpen r = X.basicOpen g := by
    simpa only [g, CategoryTheory.Iso.hom_inv_id_apply] using U.ι_image_basicOpen_topIso_inv g
  have hg : X.basicOpen g ≤ V := by
    rw [← he]
    exact (U.ι.image_mono hrV).trans (U.ι.image_preimage_le _)
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, hg⟩, ?_⟩
  change x ∈ X.basicOpen g
  rw [← he]
  exact ⟨⟨x, hVU hx⟩, hr, rfl⟩

/-- Sections over a subopen of a quasi-affine open are determined by their restrictions to
basic opens of the quasi-affine open contained in the subopen. -/
theorem eq_of_basicOpen_restrict_eq (U : X.Opens) [U.toScheme.IsQuasiAffine]
    {V : X.Opens} (hVU : V ≤ U)
    {s t : Γ(X, V)} (h : ∀ (g : Γ(X, U)) (hg : X.basicOpen g ≤ V),
      X.presheaf.map (homOfLE hg).op s = X.presheaf.map (homOfLE hg).op t) : s = t :=
  X.sheaf.eq_of_locally_eq' (fun g : {g : Γ(X, U) // X.basicOpen g ≤ V} ↦ X.basicOpen g.val)
    V (fun g ↦ homOfLE g.property) (U.le_iSup_basicOpen hVU) s t fun g ↦ h g.val g.property

/-- The basic opens of a quasi-affine open `U`, as objects over `U`, are cover-dense for the
topology on the opens contained in `U`. Hence morphisms into a sheaf on `U` are determined by, and
can be constructed from, their components on these basic opens. -/
instance isCoverDense_inducedFunctor_basicOpen (U : X.Opens) [U.toScheme.IsQuasiAffine] :
    (inducedFunctor fun g : Γ(X, U) ↦ Over.mk (homOfLE (X.basicOpen_le g))).IsCoverDense
      ((Opens.grothendieckTopology X).over U) where
  is_cover V := by
    rw [GrothendieckTopology.mem_over_iff]
    intro x hx
    obtain ⟨g, hg⟩ := TopologicalSpace.Opens.mem_iSup.mp (U.le_iSup_basicOpen V.hom.le hx)
    exact ⟨X.basicOpen g.val, homOfLE g.property, (Sieve.overEquiv_iff _ _).mpr
      ⟨⟨g.val, Over.homMk (𝟙 _), Over.homMk (homOfLE g.property), rfl⟩⟩, hg⟩

end AlgebraicGeometry.Scheme.Opens
