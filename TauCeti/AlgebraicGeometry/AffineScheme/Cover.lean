/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Covers by basic opens of affine opens

Basic opens of the affine open form a basis for its topology, so restrictions to those contained
in a given subopen detect equality of sections of the structure sheaf on that subopen.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.IsAffineOpen

variable {X : Scheme.{u}} {U V : X.Opens}

/-- Every open contained in an affine open is covered by the basic opens of the affine open
that it contains. -/
theorem le_iSup_basicOpen (hU : IsAffineOpen U) (hVU : V ≤ U) :
    V ≤ ⨆ g : {g : Γ(X, U) // X.basicOpen g ≤ V}, X.basicOpen g.val := by
  intro x hx
  obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le (⟨x, hx⟩ : V) (hVU hx)
  exact Opens.mem_iSup.mpr ⟨⟨g, hg⟩, hxg⟩

/-- Sections over a subopen of an affine open are determined by their restrictions to basic opens
of the affine open contained in the subopen. -/
theorem eq_of_basicOpen_restrict_eq (hU : IsAffineOpen U) (hVU : V ≤ U)
    {s t : Γ(X, V)} (h : ∀ (g : Γ(X, U)) (hg : X.basicOpen g ≤ V),
      X.presheaf.map (homOfLE hg).op s = X.presheaf.map (homOfLE hg).op t) : s = t :=
  X.sheaf.eq_of_locally_eq' (fun g : {g : Γ(X, U) // X.basicOpen g ≤ V} ↦ X.basicOpen g.val)
    V (fun g ↦ homOfLE g.property) (hU.le_iSup_basicOpen hVU) s t fun g ↦ h g.val g.property

end AlgebraicGeometry.IsAffineOpen
