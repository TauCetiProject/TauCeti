/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic

/-!
# Transporting de Rham classes along equalities of degrees

For an equality of degrees `h : a = b`, transport along `h` preserves closedness of forms
(`TauCeti.cast_mem_closedForms_iff`), and the transport of the class of a closed form is the class
of the transported form (`TauCeti.deRhamCohomology.cast_mk`). This is used to compare classes in
degrees such as `2 * (k + l)` and `2 * k + 2 * l`, which are equal but not by definition.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {a b : ℕ}

/-- Transporting a smooth form along an equality of degrees does not change whether it is
closed. -/
theorem cast_mem_closedForms_iff (h : a = b) {φ : SmoothForm I M ℝ a} :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ ∈ closedForms I M b ↔
      φ ∈ closedForms I M a := by
  subst h
  rfl

/-- The transport along an equality of degrees of the class of a closed form is the class of the
transported form. -/
theorem deRhamCohomology.cast_mk (h : a = b) (φ : closedForms I M a) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ deRhamCohomology I M q) h (mk I a φ) =
      mk I b ⟨_, (cast_mem_closedForms_iff h).2 φ.property⟩ := by
  subst h
  rfl

end TauCeti
