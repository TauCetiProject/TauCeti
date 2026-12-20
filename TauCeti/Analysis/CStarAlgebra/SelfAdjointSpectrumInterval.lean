/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Spectral intervals of a self-adjoint element

Let `a` be a self-adjoint element of a real normed star algebra with an isometric continuous
functional calculus for self-adjoint elements, for instance a C⋆-algebra. Every point of the real
spectrum of `a` has absolute value at most `‖a‖`
(`IsometricContinuousFunctionalCalculus.norm_spectrum_le`). When the algebra is nontrivial, `‖a‖`
is attained as the largest such absolute value
(`IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum`); in a trivial algebra the
spectrum is empty and `‖a‖ = 0`. In either case, for `0 ≤ r`, `‖a‖ ≤ r` exactly when the real
spectrum of `a` lies in the interval `[-r, r]`; this turns spectral localisation into norm bounds
and back.

If instead the spectrum has a gap around zero of radius `r > 0`, then `a` is invertible and its
canonical ring inverse has norm at most `r⁻¹`; this is
`IsometricContinuousFunctionalCalculus.isUnit_and_norm_ringInverse_le` in
`TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.GapInverse`, which applies to `a`
and its real spectrum directly.

## Main results

* `IsSelfAdjoint.norm_le_iff_spectrum_subset_Icc`: for `0 ≤ r`, `‖a‖ ≤ r` if and only if
  `spectrum ℝ a ⊆ Set.Icc (-r) r`.
* `IsSelfAdjoint.spectrum_subset_ofReal_image_Icc`: in a unital C⋆-algebra, if `‖a‖ ≤ r`, then the
  complex spectrum of `a` lies in the real interval `[-r, r]`.
* `IsSelfAdjoint.nonneg_iff_norm_algebraMap_sub_le`: in a unital C⋆-algebra, for `‖a‖ ≤ t`,
  `a` is nonnegative if and only if `‖t - a‖ ≤ t`.
-/

public section

namespace IsSelfAdjoint

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  [IsometricContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {a : A} {r : ℝ}

/-- The norm of a self-adjoint element is at most `r ≥ 0` exactly when its real spectrum lies
in the interval `[-r, r]`. -/
theorem norm_le_iff_spectrum_subset_Icc (ha : IsSelfAdjoint a) (hr : 0 ≤ r) :
    ‖a‖ ≤ r ↔ spectrum ℝ a ⊆ Set.Icc (-r) r := by
  simpa [Set.subset_def, abs_le, cfc_id' ℝ a] using norm_cfc_le_iff (id : ℝ → ℝ) a hr

/-- If a self-adjoint element `a` of a unital C⋆-algebra has `‖a‖ ≤ r`, then its complex spectrum
lies in the real interval `[-r, r]`. -/
theorem spectrum_subset_ofReal_image_Icc {A : Type*} [CStarAlgebra A] {a : A} {r : ℝ}
    (ha : IsSelfAdjoint a) (hr : ‖a‖ ≤ r) :
    spectrum ℂ a ⊆ Complex.ofReal '' Set.Icc (-r) r := fun z hz ↦
  ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans ((spectrum.norm_le_norm_of_mem hz).trans hr)),
    (ha.mem_spectrum_eq_re hz).symm⟩

section Nonneg

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A} {t : ℝ}

/-- A self-adjoint element `a` of a unital C⋆-algebra with `‖a‖ ≤ t` is nonnegative exactly when
`‖t - a‖ ≤ t`: both conditions say that the real spectrum of `a` lies in `[0, t]`. -/
theorem nonneg_iff_norm_algebraMap_sub_le (ha : IsSelfAdjoint a) (ht : ‖a‖ ≤ t) :
    0 ≤ a ↔ ‖algebraMap ℝ A t - a‖ ≤ t := by
  lift t to NNReal using (norm_nonneg a).trans ht
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) a ha, ← SpectrumRestricts.nnreal_iff,
    SpectrumRestricts.nnReal_iff_nnNorm ha (by exact_mod_cast ht), ← NNReal.coe_le_coe,
    coe_nnNorm]

end Nonneg

end IsSelfAdjoint
