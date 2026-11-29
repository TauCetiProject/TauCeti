/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Radon–Nikodým property on atoms

Let `A` be an atom of a measure `μ` (`MeasureTheory.Measure.IsAtom`) of finite mass. A vector
measure `m` whose variation is absolutely continuous with respect to `μ.restrict A` cannot
distinguish the measurable subsets of `A` beyond their mass: it takes the value `m A` on those of
full mass and `0` on the null ones. Hence `m` has the constant density `μ(A)⁻¹ • m A` with respect
to `μ.restrict A` (`MeasureTheory.Measure.IsAtom.eq_withDensityᵥ_restrict`), and every Banach space
has the Radon–Nikodým property with respect to `μ.restrict A`.

By locality of the Radon–Nikodým property (`TauCeti.hasRNPWith_iff_forall_restrict`), countably many
finite-mass atoms never obstruct it: for a Banach space `X`, the property with respect to `μ` is the
property with respect to the restriction of `μ` to the complement of their union
(`TauCeti.hasRNPWith_iff_restrict_compl_sUnion_isAtom`). In particular every Banach space has the
property with respect to a measure carried by countably many finite-mass atoms
(`TauCeti.hasRNPWith_of_isAtom`). Choosing the atoms with
`MeasureTheory.Measure.exists_countable_isAtom_noAtoms_restrict_compl`, whose atoms have finite mass
when `μ` is σ-finite, reduces the Radon–Nikodým property with respect to a σ-finite measure to its
atomless part.

Completeness of `X` is needed: in an incomplete space every Bochner integral vanishes, while a
nonzero vector `x` gives the nonzero vector measure `B ↦ μ(A)⁻¹ μ(B ∩ A) • x`.

## Main results

* `MeasureTheory.Measure.IsAtom.eq_withDensityᵥ_restrict`: the density of a vector measure on a
  finite-mass atom.
* `MeasureTheory.Measure.IsAtom.hasRNPWith_restrict`: every Banach space has the Radon–Nikodým
  property with respect to the restriction of `μ` to a finite-mass atom.
* `TauCeti.hasRNPWith_iff_restrict_compl_sUnion_isAtom`: countably many finite-mass atoms may be
  removed.
* `TauCeti.hasRNPWith_of_isAtom`: every Banach space has the Radon–Nikodým property with respect
  to a measure carried by countably many finite-mass atoms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, proof of Theorem 1.3.26 (the atomic part).
-/

public section

open MeasureTheory Set
open scoped ENNReal

variable {S X : Type*} [MeasurableSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] {μ : Measure S}

namespace MeasureTheory.Measure.IsAtom

variable {A : Set S}

/-- **Densities on an atom.** A vector measure whose variation is absolutely continuous with
respect to the restriction of `μ` to a finite-mass atom `A` has the constant density
`μ(A)⁻¹ • m A` with respect to `μ.restrict A`. -/
theorem eq_withDensityᵥ_restrict (hA : μ.IsAtom A) (hfin : μ A ≠ ∞) {m : VectorMeasure S X}
    (hac : m.variation ≪ μ.restrict A) :
    m = (μ.restrict A).withDensityᵥ fun _ ↦ (μ.real A)⁻¹ • m A := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hfin
  -- `m` does not see measurable sets meeting `A` in a null set.
  have hvar {C : Set S} (hC : MeasurableSet C) (h : μ (C ∩ A) = 0) : m.variation C = 0 :=
    hac (by rw [restrict_apply hC, h])
  ext B hB
  rw [withDensityᵥ_apply (integrable_const _) hB, setIntegral_const, measureReal_restrict_apply hB]
  rcases hA.measure_eq_zero_or_eq' (B ∩ A) inter_subset_right (hB.inter hA.measurableSet) with h | h
  · -- `B` meets `A` in a null set, so both sides vanish.
    rw [measureReal_def, h, ENNReal.toReal_zero, zero_smul, ← eNorm_eq_zero, ← nonpos_iff_eq_zero]
    exact (m.eNorm_measure_le_variation B).trans (hvar hB h).le
  · -- `B` contains almost all of `A`, so `m B = m (B ∩ A) = m A`.
    have hμA : μ.real A ≠ 0 := (measureReal_ne_zero_iff hfin).2 hA.measure_ne_zero
    have hdiff : μ (A \ (B ∩ A)) = 0 := by
      rw [measure_sdiff inter_subset_right (hB.inter hA.measurableSet).nullMeasurableSet
        (h ▸ hfin), h, tsub_self]
    rw [measureReal_def, h, ← measureReal_def, smul_inv_smul₀ hμA,
      ← VectorMeasure.apply_sdiff_of_variation_eq_zero hB hA.measurableSet.compl
        (hvar hA.measurableSet.compl (by rw [compl_inter_self, measure_empty])),
      ← VectorMeasure.apply_sdiff_of_variation_eq_zero hA.measurableSet
        (hA.measurableSet.diff (hB.inter hA.measurableSet))
        (hvar (hA.measurableSet.diff (hB.inter hA.measurableSet))
          (measure_mono_null inter_subset_left hdiff)),
      sdiff_sdiff_cancel_left inter_subset_right, Set.sdiff_compl]

/-- Every Banach space has the Radon–Nikodým property with respect to the restriction of `μ` to a
finite-mass atom. -/
theorem hasRNPWith_restrict (hA : μ.IsAtom A) (hfin : μ A ≠ ∞) :
    TauCeti.HasRNPWith X (μ.restrict A) := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hfin
  exact TauCeti.hasRNPWith_def.2 fun m _ hac ↦
    ⟨_, integrable_const _, hA.eq_withDensityᵥ_restrict hfin hac⟩

end MeasureTheory.Measure.IsAtom

namespace TauCeti

/-- **Atoms do not obstruct the Radon–Nikodým property.** For countably many finite-mass atoms of
`μ`, a Banach space has the Radon–Nikodým property with respect to `μ` exactly when it has it with
respect to the restriction of `μ` to the complement of their union. -/
theorem hasRNPWith_iff_restrict_compl_sUnion_isAtom {𝒜 : Set (Set S)} (h𝒜 : 𝒜.Countable)
    (hatom : ∀ A ∈ 𝒜, μ.IsAtom A) (hfin : ∀ A ∈ 𝒜, μ A ≠ ∞) :
    HasRNPWith X μ ↔ HasRNPWith X (μ.restrict (⋃₀ 𝒜)ᶜ) := by
  have hU : MeasurableSet (⋃₀ 𝒜) := .sUnion h𝒜 fun A hA ↦ (hatom A hA).measurableSet
  refine ⟨fun h ↦ h.restrict hU.compl, fun h ↦ ?_⟩
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · simpa using h
  -- Cover the space by the complement of the union and the atoms themselves.
  obtain ⟨A, rfl⟩ := h𝒜.exists_eq_range hne
  let T : ℕ → Set S := fun
    | 0 => (⋃₀ range A)ᶜ
    | n + 1 => A n
  have hT : ∀ n, MeasurableSet (T n) := by
    rintro (_ | n)
    exacts [hU.compl, (hatom _ (mem_range_self n)).measurableSet]
  have hcover : ⋃ n, T n = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ ⋃₀ range A
    · obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hx
      exact mem_iUnion.2 ⟨n + 1, hxn⟩
    · exact mem_iUnion.2 ⟨0, hx⟩
  refine (hasRNPWith_iff_forall_restrict hT hcover).2 ?_
  rintro (_ | n)
  exacts [h, (hatom _ (mem_range_self n)).hasRNPWith_restrict (hfin _ (mem_range_self n))]

/-- Every Banach space has the Radon–Nikodým property with respect to a measure carried by countably
many finite-mass atoms. -/
theorem hasRNPWith_of_isAtom {𝒜 : Set (Set S)} (h𝒜 : 𝒜.Countable) (hatom : ∀ A ∈ 𝒜, μ.IsAtom A)
    (hfin : ∀ A ∈ 𝒜, μ A ≠ ∞) (hμ : μ (⋃₀ 𝒜)ᶜ = 0) : HasRNPWith X μ := by
  rw [hasRNPWith_iff_restrict_compl_sUnion_isAtom h𝒜 hatom hfin, Measure.restrict_eq_zero.2 hμ]
  exact hasRNPWith_zero

end TauCeti
