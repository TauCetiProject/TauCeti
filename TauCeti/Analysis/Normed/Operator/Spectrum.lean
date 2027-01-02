/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Spectrum and large shifts of bounded operators

An eigenvalue belongs to the spectrum even without completeness
(`ContinuousLinearMap.mem_spectrum_of_apply_eq_algebraMap_smul`).

If `T` intertwines `A` with `B` and `S` intertwines `B` with `A`, then the spectrum of `B` lies
in the union of the spectra of `A` and `B - T S`
(`ContinuousLinearMap.spectrum_subset_union_spectrum_sub_comp`), also for spectra over smaller
scalars such as the real spectra of complex operators.

A bounded operator `A` on a normed space whose endomorphism algebra has summable geometric series,
for instance a Banach space, has its spectrum in the closed ball of radius `‖A‖`. So every shift
`c • 1 - A` by a scalar with `‖A‖ < ‖c‖` is invertible
(`ContinuousLinearMap.isInvertible_smul_one_sub_of_norm_lt`), a restatement of Mathlib's
`mem_resolventSet_of_norm_lt` for operators. At the shift `1`, the inverse has norm at most
`1 / (1 - q)` for any upper bound `q < 1` on `‖A‖`
(`ContinuousLinearMap.norm_inverse_one_sub_le`).
-/

public section

namespace ContinuousLinearMap

/-- If a nonzero vector has eigenvalue `algebraMap S R a` for an `R`-linear operator,
then `a` belongs to the spectrum over `S`. In particular a real eigenvalue of a complex
operator belongs to its real spectrum. -/
theorem mem_spectrum_of_apply_eq_algebraMap_smul {R S M : Type*} [Ring R] [CommSemiring S]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M] [Module S M]
    [Algebra S R] [IsScalarTower S R M] [ContinuousConstSMul S M]
    (T : M →L[R] M) {x : M} (hx : x ≠ 0) {a : S} (he : T x = algebraMap S R a • x) :
    a ∈ spectrum S T := by
  refine spectrum.mem_iff.mpr fun h ↦ hx ((isInvertible_iff_isUnit.mpr h).injective ?_)
  simp [he]

/-- The spectral inclusion `spectrum_subset_union_spectrum_sub_comp` over the scalars of the
operators. -/
private theorem spectrum_subset_union_spectrum_sub_comp_aux {𝕜 E F : Type*} [CommRing 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
    [ContinuousConstSMul 𝕜 E] [ContinuousConstSMul 𝕜 F]
    (T : E →L[𝕜] F) (S : F →L[𝕜] E) {A : E →L[𝕜] E} {B : F →L[𝕜] F}
    (hT : T ∘L A = B ∘L T) (hS : S ∘L B = A ∘L S) :
    spectrum 𝕜 B ⊆ spectrum 𝕜 A ∪ spectrum 𝕜 (B - T ∘L S) := by
  intro z hz
  refine or_iff_not_imp_left.mpr fun ha ↦ ?_
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp ha
  set D := algebraMap 𝕜 (F →L[𝕜] F) z - B
  have ht : D ∘L T = T ∘L (u : E →L[𝕜] E) := by
    rw [hu, comp_sub, sub_comp, hT]
    ext x
    simp
  have hs : S ∘L D = (u : E →L[𝕜] E) ∘L S := by
    rw [hu, sub_comp, comp_sub, hS]
    ext x
    simp
  set C := 1 + (T ∘L (↑u⁻¹ : E →L[𝕜] E)) ∘L S
  have ht' (x : E) : D (T x) = T ((u : E →L[𝕜] E) x) := by
    simpa only [comp_apply] using DFunLike.congr_fun ht x
  have hs' (y : F) : S (D y) = (u : E →L[𝕜] E) (S y) := by
    simpa only [comp_apply] using DFunLike.congr_fun hs y
  have h₁ : D * C = D + T ∘L S := by
    ext y
    simp [C, ht']
  have h₂ : C * D = D + T ∘L S := by
    ext y
    simp [C, hs']
  have hc : Commute D C := h₁.trans h₂.symm
  rw [spectrum.mem_iff, ← sub_add, ← h₁, hc.isUnit_mul_iff]
  exact fun h ↦ spectrum.mem_iff.mp hz h.1

/-- If `T` and `S` intertwine `A` and `B` in opposite directions, any spectral point of `B`
outside the spectrum of `A` remains in the spectrum after subtracting `T S`. Indeed, for
`z ∉ spectrum 𝕜 A`, multiplying `z - B` on either side by `1 + T (z - A)⁻¹ S` gives
`z - B + T S`. The spectra may be taken over any scalars `R` acting through `𝕜`, for instance
the real spectra of complex-linear operators. -/
theorem spectrum_subset_union_spectrum_sub_comp {R 𝕜 E F : Type*} [CommSemiring R] [CommRing 𝕜]
    [Algebra R 𝕜] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
    [ContinuousConstSMul 𝕜 E] [ContinuousConstSMul 𝕜 F]
    [Algebra R (E →L[𝕜] E)] [IsScalarTower R 𝕜 (E →L[𝕜] E)]
    [Algebra R (F →L[𝕜] F)] [IsScalarTower R 𝕜 (F →L[𝕜] F)]
    (T : E →L[𝕜] F) (S : F →L[𝕜] E) {A : E →L[𝕜] E} {B : F →L[𝕜] F}
    (hT : T ∘L A = B ∘L T) (hS : S ∘L B = A ∘L S) :
    spectrum R B ⊆ spectrum R A ∪ spectrum R (B - T ∘L S) := by
  simp only [← spectrum.preimage_algebraMap (R := R) 𝕜, ← Set.preimage_union]
  exact Set.preimage_mono (spectrum_subset_union_spectrum_sub_comp_aux T S hT hS)

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [HasSummableGeomSeries (E →L[𝕜] E)]

/-- A bounded operator shifted by a scalar of larger norm is invertible. -/
theorem isInvertible_smul_one_sub_of_norm_lt {A : E →L[𝕜] E} {c : 𝕜} (h : ‖A‖ < ‖c‖) :
    (c • 1 - A).IsInvertible :=
  isInvertible_iff_isUnit.2 <| by
    simpa [Algebra.algebraMap_eq_smul_one] using
      spectrum.mem_resolventSet_iff.1 (mem_resolventSet_of_norm_lt h)

omit [HasSummableGeomSeries (E →L[𝕜] E)] in
/-- The inverse of the identity minus a linear contraction of norm at most `q` has norm at
most `1 / (1 - q)`. The estimate also holds on incomplete spaces, where the inverse may
take its default value zero. -/
theorem norm_inverse_one_sub_le {A : E →L[𝕜] E} {q : ℝ} (hA : ‖A‖ ≤ q) (hq : q < 1) :
    ‖(1 - A).inverse‖ ≤ (1 - q)⁻¹ := by
  have h₁ : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := ContinuousLinearMap.norm_one_le
  have hprod := (mul_le_of_le_one_left (norm_nonneg A) h₁).trans hA
  have h := NormedRing.norm_inverse_add_le (1 : (E →L[𝕜] E)ˣ) (t := -A)
    (by simpa using hprod.trans_lt hq)
  simp only [inv_one, Units.val_one, norm_neg, ← sub_eq_add_neg, ringInverse_eq_inverse] at h
  rw [← one_div]
  exact h.trans (div_le_div₀ zero_le_one h₁ (sub_pos.mpr hq) (sub_le_sub_left hprod 1))

end ContinuousLinearMap
