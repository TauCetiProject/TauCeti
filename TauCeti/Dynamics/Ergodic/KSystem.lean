/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# K-systems

An invertible map `e` is a K-system for a measure `μ` when some sub-σ-algebra `K` is
mapped into itself by pulling back along `e`, generates the whole σ-algebra modulo `μ`-null sets
after pulling back along the backward iterates of `e`, and has a tail
`⨅ n, K.comap (e^[n])` that is trivial modulo `μ`-null sets.

* `TauCeti.IsKSigmaAlgebra e μ K`: the three conditions on `K`.
* `TauCeti.IsKSystem e μ`: some sub-σ-algebra satisfies them.
* `TauCeti.not_isKSystem_refl`: the identity is not a K-system as soon as some measurable set
  and its complement both have positive measure.
* `TauCeti.antitone_comap_iterate`, `TauCeti.monotone_comap_symm_iterate`: when
  `K.comap e ≤ K`, the pullbacks `K.comap (e^[n])` decrease and `K.comap (e.symm^[n])` increase.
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

/-- A sub-σ-algebra `K` witnesses that the invertible map `e` is a K-system for `μ`: pulling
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
into itself by `e`, generates modulo null sets along the backward iterates, and has a trivial
tail. -/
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

section Iterate

variable {K : MeasurableSpace X}

/-- Pulling `K.comap (e.symm^[m])` back along `e^[m + j]` gives `K.comap (e^[j])`. -/
theorem comap_iterate_add_comap_symm_iterate (e : X ≃ X) (K : MeasurableSpace X) (m j : ℕ) :
    (K.comap (e.symm^[m])).comap (e^[m + j]) = K.comap (e^[j]) := by
  rw [MeasurableSpace.comap_comp]
  congr 1
  funext x
  simp only [Function.comp_apply, Function.iterate_add_apply]
  exact e.left_inv.iterate m _

/-- If pulling back along `f` maps `K` into itself, the pullbacks `K.comap (f^[n])` decrease. -/
theorem antitone_comap_iterate {f : X → X} (h : K.comap f ≤ K) :
    Antitone fun n : ℕ ↦ K.comap (f^[n]) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h

/-- If pulling back along `e` maps `K` into itself, the pullbacks `K.comap (e.symm^[n])`
increase. -/
theorem monotone_comap_symm_iterate {e : X ≃ X} (h : K.comap e ≤ K) :
    Monotone fun n : ℕ ↦ K.comap (e.symm^[n]) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_mono ?_
  calc K = (K.comap e).comap e.symm := by
        rw [MeasurableSpace.comap_comp, e.self_comp_symm, MeasurableSpace.comap_id]
    _ ≤ K.comap e.symm := MeasurableSpace.comap_mono h

/-- If pulling back along `e` maps `K` into itself, it maps each `K.comap (e.symm^[m])` into
itself. -/
theorem comap_comap_symm_iterate_le {e : X ≃ X} (h : K.comap e ≤ K) (m : ℕ) :
    (K.comap (e.symm^[m])).comap e ≤ K.comap (e.symm^[m]) := by
  have hcomm : Function.Commute (⇑e.symm) (⇑e) := fun x ↦ by simp
  rw [MeasurableSpace.comap_comp, (hcomm.iterate_left m).comp_eq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h

/-- If pulling back along `e` maps `K` into itself, so does pulling back along the forward
iterates of `e` on each `K.comap (e.symm^[m])`. -/
theorem comap_iterate_comap_symm_iterate_le {e : X ≃ X} (h : K.comap e ≤ K) (m p : ℕ) :
    (K.comap (e.symm^[m])).comap (e^[p]) ≤ K.comap (e.symm^[m]) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (comap_comap_symm_iterate_le h m)).trans ih

end Iterate

/-- The pullbacks of a sub-σ-algebra along the iterates of a measurable map are
sub-σ-algebras. -/
theorem comap_iterate_le {f : X → X} (hf : Measurable f) {K : MeasurableSpace X} (hle : K ≤ mX)
    (m : ℕ) : K.comap (f^[m]) ≤ mX :=
  (MeasurableSpace.comap_mono hle).trans (hf.iterate m).comap_le

/-- **Zero–one law for the tail of a K σ-algebra.** Every set measurable for the tail
`⨅ n, K.comap (e^[n])` has measure `0` or `1` for a probability measure (or `μ = 0`). -/
theorem IsKSigmaAlgebra.measure_zero_or_one_of_measurableSet_iInf_comap {e : X ≃ X}
    {μ : Measure X} [IsZeroOrProbabilityMeasure μ] {K : MeasurableSpace X}
    (hK : IsKSigmaAlgebra e μ K) (s : Set X)
    (hs : MeasurableSet[⨅ n : ℕ, K.comap (e^[n])] s) : μ s = 0 ∨ μ s = 1 := by
  have hle : (⨅ n : ℕ, K.comap (e^[n])) ≤ mX :=
    (iInf_le _ 0).trans (by simpa [MeasurableSpace.comap_id] using hK.le)
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact Or.inl rfl
  rcases hK.tail_trivial s hs with h | h
  · exact Or.inl h
  · exact Or.inr ((prob_compl_eq_zero_iff (hle s hs)).1 h)

end TauCeti
