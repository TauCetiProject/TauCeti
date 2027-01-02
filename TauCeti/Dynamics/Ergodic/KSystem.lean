/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.MeasureTheory.MeasurableSpace.Iterate

/-!
# K-systems

An invertible map `e` satisfies `TauCeti.IsKSystem e μ` when some sub-σ-algebra `K` is mapped into
itself by pulling back along `e`, generates the whole σ-algebra modulo `μ`-null sets after pulling
back along the backward iterates of `e`, and has a tail `⨅ n, K.comap (e^[n])` that is trivial
modulo `μ`-null sets. The usual notion of a K-system, or K-automorphism, asks moreover that `μ` be a
probability measure and that `e` and its inverse be measurable and preserve `μ`. This is not part of
the predicate, and results that need it assume it separately.

* `TauCeti.IsKSigmaAlgebra e μ K`: the three conditions on `K`.
* `TauCeti.IsKSystem e μ`: some sub-σ-algebra satisfies them.
* `TauCeti.not_isKSystem_refl`: the identity is not a K-system as soon as some measurable set
  and its complement both have positive measure.
* `TauCeti.IsKSigmaAlgebra.measure_zero_or_one_of_measurableSet_iInf_comap`: the tail of a
  K σ-algebra has measure `0` or `1` for a probability measure.

Two-sided Bernoulli shifts are K-systems: see `TauCeti.Probability.Ergodic.Bernoulli.KSystem`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Definition 3.8.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} {mX : MeasurableSpace X}

/-- A sub-σ-algebra `K` witnesses `TauCeti.IsKSystem e μ` for the invertible map `e`: pulling
back along `e` maps `K` into itself, the pullbacks of `K` along the backward iterates of `e`
generate every measurable set modulo `μ`-null sets, and every set of the tail
`⨅ n, K.comap (e^[n])` is null or conull. -/
structure IsKSigmaAlgebra (e : X ≃ X) (μ : Measure X) (K : MeasurableSpace X) : Prop where
  /-- `K` is a sub-σ-algebra. -/
  le : K ≤ mX
  /-- Pulling back along `e` maps `K` into itself. -/
  comap_le : MeasurableSpace.comap e K ≤ K
  /-- The pullbacks of `K` along the backward iterates generate modulo null sets. -/
  generates : ∀ s, MeasurableSet[mX] s →
    ∃ t, MeasurableSet[⨆ n : ℕ, MeasurableSpace.comap (e.symm^[n]) K] t ∧ s =ᵐ[μ] t
  /-- The tail of `K` is trivial modulo null sets. -/
  tail_trivial : ∀ s, MeasurableSet[⨅ n : ℕ, MeasurableSpace.comap (e^[n]) K] s →
    μ s = 0 ∨ μ sᶜ = 0

/-- An invertible map is a **K-system** for `μ` when some sub-σ-algebra is mapped
into itself by pulling back along `e`, generates modulo null sets along the backward iterates, and
has a trivial tail.

The predicate does not include that `e` and its inverse are measurable and preserve `μ`, nor that
`μ` is a probability measure, which the usual definition of a K-automorphism asks. Results that need
this assume it separately. -/
def IsKSystem (e : X ≃ X) (μ : Measure X) : Prop :=
  ∃ K : MeasurableSpace X, IsKSigmaAlgebra e μ K

/-- Unfolding `TauCeti.IsKSystem`. -/
theorem isKSystem_iff {e : X ≃ X} {μ : Measure X} :
    IsKSystem e μ ↔ ∃ K : MeasurableSpace X, IsKSigmaAlgebra e μ K :=
  (Iff.rfl)

/-- The identity is not a K-system for `μ` when some measurable set and its complement both have
positive measure. -/
theorem not_isKSystem_refl {μ : Measure X} {s : Set X} (hs : MeasurableSet s) (h₀ : μ s ≠ 0)
    (h₁ : μ sᶜ ≠ 0) : ¬ IsKSystem (Equiv.refl X) μ := by
  rintro ⟨K, hK⟩
  obtain ⟨t, ht, hst⟩ := hK.generates s hs
  have hgen : (⨆ n : ℕ, MeasurableSpace.comap ((Equiv.refl X).symm^[n]) K) = K := by
    simp [MeasurableSpace.comap_id]
  have htail : (⨅ n : ℕ, MeasurableSpace.comap ((Equiv.refl X)^[n]) K) = K := by
    simp [MeasurableSpace.comap_id]
  rw [hgen] at ht
  rcases hK.tail_trivial t (by rw [htail]; exact ht) with h | h
  · exact h₀ (by rw [measure_congr hst, h])
  · exact h₁ (by rw [measure_congr hst.compl, h])

/-- **Zero–one law for the tail of a K σ-algebra.** Every set measurable for the tail
`⨅ n, K.comap (e^[n])` has measure `0` or `1` for a probability measure (or `μ = 0`). -/
theorem IsKSigmaAlgebra.measure_zero_or_one_of_measurableSet_iInf_comap {e : X ≃ X}
    {μ : Measure X} [IsZeroOrProbabilityMeasure μ] {K : MeasurableSpace X}
    (hK : IsKSigmaAlgebra e μ K) (s : Set X)
    (hs : MeasurableSet[⨅ n : ℕ, K.comap (e^[n])] s) : μ s = 0 ∨ μ s = 1 := by
  have hle : (⨅ n : ℕ, K.comap (e^[n])) ≤ mX :=
    (MeasurableSpace.iInf_comap_iterate_le e).trans hK.le
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact Or.inl rfl
  rcases hK.tail_trivial s hs with h | h
  · exact Or.inl h
  · exact Or.inr ((prob_compl_eq_zero_iff (hle s hs)).1 h)

end TauCeti
