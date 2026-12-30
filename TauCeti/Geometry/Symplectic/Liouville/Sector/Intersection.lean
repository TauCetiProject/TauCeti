/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic

/-!
# Tangent spaces of sectorial intersections

At a common point of sectorial hypersurfaces let `H i` denote their tangent hyperplanes,
`C i` their characteristic vectors and `dI i` the differentials of the sectorial functions.
The diagonal pairing of the differentials with the characteristic vectors gives the expected
codimension. Orthogonality of the characteristic vectors separately gives coisotropy, even
without transversality. These are the pointwise statements behind Lemmas 12.1 and 12.4 of
Ganatra, Pardon and Shende, *Sectorial descent for wrapped Fukaya categories*.
-/

public section

open Module Submodule

namespace TauCeti.SymplecticForm

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ι → Submodule ℝ V} {C : ι → V}

/-- The symplectic orthogonal of the common tangent space is spanned by the individual
characteristic vectors. -/
theorem orthogonal_iInf_eq_span_range
    (hC : ∀ i, ω.orthogonal (H i) = span ℝ {C i}) :
    ω.orthogonal (⨅ i, H i) = span ℝ (Set.range C) := by
  have h : (⨅ i, H i) = ω.orthogonal (span ℝ (Set.range C)) := by
    rw [span_range_eq_iSup]
    refine (iInf_congr fun i ↦ ?_).trans
      (Submodule.orthogonalBilin_iSup (B := ω.toBilinForm) (fun i ↦ span ℝ {C i})).symm
    change H i = ω.orthogonal (span ℝ {C i})
    rw [← hC, orthogonal_orthogonal]
  rw [h, orthogonal_orthogonal]

/-- Pairwise symplectically orthogonal characteristic lines give a coisotropic intersection. -/
theorem isCoisotropic_iInf_of_pairwise
    (hC : ∀ i, ω.orthogonal (H i) = span ℝ {C i})
    (hω : Pairwise fun i j ↦ ω (C i) (C j) = 0) :
    ω.IsCoisotropic (⨅ i, H i) := by
  rw [isCoisotropic_iff_le]
  conv_rhs => rw [← ω.orthogonal_orthogonal (⨅ i, H i)]
  rw [orthogonal_iInf_eq_span_range hC, ← isIsotropic_iff_le, isIsotropic_span_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rcases eq_or_ne i j with rfl | h
  · exact ω.isAlt _
  · exact hω h

/-- The sectorial differential conditions force the hyperplanes to meet transversely.
This dimension count does not require orthogonality between the characteristic lines. -/
theorem finrank_iInf_add_card_of_sectorial [Fintype ι] {dI : ι → Module.Dual ℝ V}
    (hC : ∀ i, ω.orthogonal (H i) = span ℝ {C i})
    (hdiag : ∀ i, dI i (C i) ≠ 0) (hoff : Pairwise fun i j ↦ dI i (C j) = 0) :
    finrank ℝ ↥(⨅ i, H i) + Fintype.card ι = finrank ℝ V := by
  have hlin : LinearIndependent ℝ C := by
    refine Fintype.linearIndependent_iff.2 fun a ha i ↦ ?_
    have h := congrArg (dI i) ha
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), map_smul,
      smul_eq_mul, map_zero] at h
    · exact (mul_eq_zero.mp h).resolve_right (hdiag i)
    · intro j _ hji
      rw [map_smul, hoff hji.symm, smul_zero]
  rw [← finrank_span_eq_card hlin, ← orthogonal_iInf_eq_span_range hC]
  exact ω.finrank_add_finrank_orthogonal _

end TauCeti.SymplecticForm
