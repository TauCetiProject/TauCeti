/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Local frames of a line bundle from nonvanishing sections

A section `s` of a line bundle is a frame over its nonvanishing locus. Hence over every open
contained in that locus each section is a regular multiple of the restriction of `s`. This is the
form of `AlgebraicGeometry.Scheme.Modules.surjective_smul_of_le_nonvanishingLocus` for a section
that is defined on a larger open. Around every point there are such sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_smul_map_eq_of_le_nonvanishingLocus`: every section is a
  regular multiple of the restriction of `s`.
* `AlgebraicGeometry.Scheme.Modules.exists_mem_nonvanishingLocus`,
  `AlgebraicGeometry.Scheme.Modules.exists_mem_nonvanishingLocus_and_mem`: around every point, one
  or two line bundles have sections that do not vanish there.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- Over an open `W` contained in the nonvanishing locus of `s`, every section is a regular multiple
of the restriction of `s`. -/
theorem exists_smul_map_eq_of_le_nonvanishingLocus {U W : X.Opens} {s : Γ(M, U)}
    (h : W ≤ M.nonvanishingLocus s) (i : W ⟶ U) (t : Γ(M, W)) :
    ∃ r : Γ(X, W), r • M.presheaf.map i.op s = t :=
  surjective_smul_of_le_nonvanishingLocus (by rw [nonvanishingLocus_map]; exact le_inf le_rfl h) t

variable (M) in
/-- Every point has a neighbourhood over which a line bundle has a section that does not vanish at
the point. -/
theorem exists_mem_nonvanishingLocus (x : X) :
    ∃ (O : X.Opens) (σ : Γ(M, O)), x ∈ M.nonvanishingLocus σ := by
  obtain ⟨O, t, hO⟩ := exists_mem_trivialization M x
  exact ⟨O, trivializationGenerator M t, by rwa [nonvanishingLocus_trivializationGenerator]⟩

variable (M) in
/-- Every point has a neighbourhood over which each of two line bundles has a section that does not
vanish at the point. -/
theorem exists_mem_nonvanishingLocus_and_mem (N : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] (x : X) :
    ∃ (O : X.Opens) (σ : Γ(M, O)) (τ : Γ(N, O)),
      x ∈ M.nonvanishingLocus σ ∧ x ∈ N.nonvanishingLocus τ := by
  obtain ⟨O₁, σ, hσ⟩ := exists_mem_nonvanishingLocus M x
  obtain ⟨O₂, τ, hτ⟩ := exists_mem_nonvanishingLocus N x
  have hO : x ∈ O₁ ⊓ O₂ := ⟨nonvanishingLocus_le σ hσ, nonvanishingLocus_le τ hτ⟩
  refine ⟨O₁ ⊓ O₂, M.presheaf.map (homOfLE inf_le_left).op σ,
    N.presheaf.map (homOfLE inf_le_right).op τ, ?_, ?_⟩
  · rw [nonvanishingLocus_map]
    exact ⟨hO, hσ⟩
  · rw [nonvanishingLocus_map]
    exact ⟨hO, hτ⟩

end AlgebraicGeometry.Scheme.Modules
