/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart

/-!
# Truncations of the pair of pants in real coordinates

The truncations `S_T = TauCeti.ThricePuncturedSphere.truncation T` exhaust the pair of pants
`S = ℂ ∖ {0, 1}`. This file records, in the real coordinates of `S` and along the positive end
charts `φ'_q` (`TauCeti.Floer.positiveEndChart`), that they exhaust the compact parts of `S` and
how far out along an end they reach.

## Main results

* `TauCeti.Floer.exists_subset_preimage_truncation`: a compact part of `S` lies in some
  truncation `S_T`, in real coordinates.
* `TauCeti.Floer.fst_le_of_positiveEndChart_mem_truncation`: a point of the truncation `S_T`
  read in the positive end chart of an end lies at most `T` out along it.
* `TauCeti.Floer.preimage_truncation_sub_one_subset`: the truncation `S_{R - 1}` lies in the
  interior of the truncation `S_R`, in real coordinates.
-/

public section

open Set TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- A compact part of `S` lies in some truncation `S_T`, in real coordinates. -/
theorem exists_subset_preimage_truncation {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDS : D ⊆ thricePuncturedSphereReal) :
    ∃ T, D ⊆ Complex.equivRealProdCLM.symm ⁻¹' truncation T := by
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation
    (hD.image Complex.equivRealProdCLM.symm.continuous)
    (by rintro _ ⟨z, hz, rfl⟩; exact mem_thricePuncturedSphereReal_iff.1 (hDS hz))
  exact ⟨T, fun z hz ↦ interior_subset (s := truncation T) (hT ⟨z, hz, rfl⟩)⟩

/-- A point of the truncation `S_T` read in the positive end chart of an end lies at most `T` out
along it. -/
theorem fst_le_of_positiveEndChart_mem_truncation {q : Puncture} {ζ : ℝ × ℝ} {T : ℝ}
    (h : Complex.equivRealProdCLM.symm (positiveEndChart q ζ) ∈ truncation T) : ζ.1 ≤ T := by
  have h' := (mem_truncation.1 h).2.2 q
  rwa [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart] at h'

/-- The truncation `S_{R - 1}` lies in the interior of the truncation `S_R`, in real
coordinates. -/
theorem preimage_truncation_sub_one_subset (R : ℝ) :
    Complex.equivRealProdCLM.symm ⁻¹' truncation (R - 1) ⊆
      Complex.equivRealProdCLM.symm ⁻¹' interior (truncation R) := fun z hz ↦ by
  have h := mem_truncation.1 hz
  exact mem_interior_truncation ⟨h.1, h.2.1⟩ fun r ↦ (h.2.2 r).trans_lt (by linarith)

end TauCeti.Floer
