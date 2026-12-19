/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Sidon.Basic

/-!
# The least Sidon constant

The extended Sidon constant of a continuous family is the supremum of its finite
coefficient-to-polynomial norm ratios. It is finite exactly when the family admits a
Sidon bound. In that case its value is itself an admissible bound, so estimates stated
with an arbitrary Sidon bound can use the least constant without an approximation loss.

The definition allows dependent families, assigning infinity when a nonzero coefficient
tuple synthesizes to zero. The empty family has constant zero. For integer characters
on the period-one circle, every nonempty selected family has constant at least one,
and a singleton has constant exactly one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Definition 6.5.2 and Theorem 6.5.5.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

variable {K ι : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The least Sidon constant, as an extended nonnegative real. Each finite ratio uses
extended division, so a nonzero coefficient tuple with zero synthesis norm forces infinity. -/
def familySidonConstant (φ : ι → C(K, ℂ)) (Λ : Set ι) : ℝ≥0∞ :=
  ⨆ a : Λ →₀ ℂ, ENNReal.ofReal (a.sum (fun _ z ↦ ‖z‖)) /
    ENNReal.ofReal ‖Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a‖

/-- Every finite coefficient-to-polynomial norm ratio is bounded by the Sidon constant. -/
theorem ofReal_sum_norm_div_le_familySidonConstant {φ : ι → C(K, ℂ)} {Λ : Set ι}
    (a : Λ →₀ ℂ) :
    ENNReal.ofReal (a.sum (fun _ z ↦ ‖z‖)) /
      ENNReal.ofReal ‖Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a‖ ≤
        familySidonConstant φ Λ := by
  rw [familySidonConstant]
  exact le_iSup_of_le a le_rfl

/-- A finite constant bounds all coefficient ratios exactly when it is a Sidon bound. -/
theorem familySidonConstant_le_iff {φ : ι → C(K, ℂ)} {Λ : Set ι} {C : ℝ≥0} :
    familySidonConstant φ Λ ≤ C ↔ FamilySidonBound φ Λ C := by
  rw [familySidonConstant, iSup_le_iff, familySidonBound_iff]
  apply forall_congr'
  intro a
  rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.coe_ne_top)
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (norm_nonneg _))]

/-- Every admissible Sidon bound dominates the extended Sidon constant. -/
theorem FamilySidonBound.constant_le {φ : ι → C(K, ℂ)} {Λ : Set ι} {C : ℝ≥0}
    (h : FamilySidonBound φ Λ C) : familySidonConstant φ Λ ≤ C :=
  familySidonConstant_le_iff.mpr h

/-- A finite extended Sidon constant is attained as a nonnegative real Sidon bound. -/
theorem familySidonBound_constant {φ : ι → C(K, ℂ)} {Λ : Set ι}
    (h : familySidonConstant φ Λ ≠ ∞) :
    FamilySidonBound φ Λ (familySidonConstant φ Λ).toNNReal := by
  apply familySidonConstant_le_iff.mp
  rw [ENNReal.coe_toNNReal h]

/-- Finiteness of the extended Sidon constant is equivalent to existence of a Sidon bound. -/
theorem familySidonConstant_lt_top_iff {φ : ι → C(K, ℂ)} {Λ : Set ι} :
    familySidonConstant φ Λ < ∞ ↔ ∃ C, FamilySidonBound φ Λ C := by
  constructor
  · intro h
    exact ⟨_, familySidonBound_constant h.ne⟩
  · rintro ⟨C, hC⟩
    exact hC.constant_le.trans_lt ENNReal.coe_lt_top

/-- When a Sidon bound exists, the finite extended constant is the least admissible bound. -/
theorem FamilySidonBound.isLeast_constant {φ : ι → C(K, ℂ)} {Λ : Set ι} {C : ℝ≥0}
    (h : FamilySidonBound φ Λ C) :
    IsLeast {D : ℝ≥0 | FamilySidonBound φ Λ D} (familySidonConstant φ Λ).toNNReal := by
  have hfin := (h.constant_le.trans_lt ENNReal.coe_lt_top).ne
  refine ⟨familySidonBound_constant hfin, fun D hD ↦ ?_⟩
  exact_mod_cast (ENNReal.coe_toNNReal hfin ▸ hD.constant_le)

/-- Restriction of the selected index set decreases the Sidon constant, even if it is infinite. -/
theorem familySidonConstant_mono {φ : ι → C(K, ℂ)} {Λ Γ : Set ι} (h : Λ ⊆ Γ) :
    familySidonConstant φ Λ ≤ familySidonConstant φ Γ := by
  classical
  apply iSup_le
  intro a
  have hle := ofReal_sum_norm_div_le_familySidonConstant (φ := φ)
    (a.embDomain (Set.embeddingOfSubset Λ Γ h))
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum_embDomain,
    Set.embeddingOfSubset_apply_coe] using hle

/-- The empty family has Sidon constant zero. -/
@[simp]
theorem familySidonConstant_empty (φ : ι → C(K, ℂ)) : familySidonConstant φ ∅ = 0 := by
  simp [familySidonConstant, Finsupp.sum]

/-- A single coefficient tests the reciprocal norm of every selected family member. -/
theorem inv_norm_le_familySidonConstant (φ : ι → C(K, ℂ)) {Λ : Set ι} {i : ι}
    (hi : i ∈ Λ) : (ENNReal.ofReal ‖φ i‖)⁻¹ ≤ familySidonConstant φ Λ := by
  classical
  have hle := ofReal_sum_norm_div_le_familySidonConstant (φ := φ)
    (Finsupp.single ⟨i, hi⟩ 1)
  simpa using hle

/-- The extended harmonic Sidon constant of a set of integer frequencies. -/
abbrev sidonConstant (Λ : Set ℤ) : ℝ≥0∞ :=
  familySidonConstant (AddCircle.fourier (T := 1)) Λ

/-- Every nonempty set of integer characters has Sidon constant at least one. -/
theorem one_le_sidonConstant {Λ : Set ℤ} (hΛ : Λ.Nonempty) : 1 ≤ sidonConstant Λ := by
  obtain ⟨i, hi⟩ := hΛ
  simpa [AddCircle.fourier_norm] using
    inv_norm_le_familySidonConstant (AddCircle.fourier (T := 1)) hi

/-- A single integer character has Sidon constant one. -/
@[simp]
theorem sidonConstant_singleton (i : ℤ) : sidonConstant {i} = 1 := by
  apply le_antisymm _ (one_le_sidonConstant (Set.singleton_nonempty i))
  rw [← ENNReal.coe_one, familySidonConstant_le_iff, familySidonBound_iff]
  intro a
  simp [Finsupp.linearCombination_unique, Finsupp.sum_unique, norm_smul,
    AddCircle.fourier_norm]

end TauCeti
