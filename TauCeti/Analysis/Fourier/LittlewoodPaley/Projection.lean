/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FinsetSum
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic

/-!
# Randomized bounds for disjoint frequency projections

For disjoint frequency sets, projecting the sum of supported frequency data recovers
each summand almost everywhere. This transfers a randomized projection estimate to
the inverse transforms of the summands, both for bands on the line and for Whitney cubes.
-/

public section

open MeasureTheory Function TauCeti
open scoped ENNReal FourierTransform

/-- A randomized projection bound for pairwise disjoint frequency sets gives the same
bound for summands supported almost everywhere in the corresponding sets. Only the sum
of their inverse transforms needs to belong to `Lʳ`. -/
theorem Pairwise.eLpNorm_steinhausMoment_fourierInv_le_of_projection_bound
    {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {Q : Fin n → Set V} {a : Fin n → V → X} {p : ℝ} {r K : ℝ≥0∞}
    (hd : Pairwise (Disjoint on Q)) (ha : ∀ i, Integrable (a i))
    (hs : ∀ i, ∀ᵐ ξ, ξ ∉ Q i → a i ξ = 0) (hap : MemLp (∑ i, 𝓕⁻ (a i)) r volume)
    (hproj : ∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) r volume →
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ ((Q i).indicator g) x)) r volume ≤
        K * eLpNorm (𝓕⁻ g) r volume) :
    eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) r volume ≤
      K * eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) r volume := by
  have he := Real.fourierInv_finsetSum Finset.univ (g := a) (fun i _ ↦ ha i)
  rw [← he] at hap
  have hu := hproj _ (integrable_finsetSum' _ fun i _ ↦ ha i) hap
  simp only [Real.fourierInv_indicator_sum_of_pairwise_disjoint hd hs, he] at hu
  simpa only [Finset.sum_fn] using hu
