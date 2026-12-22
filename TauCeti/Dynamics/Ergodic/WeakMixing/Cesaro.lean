/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.WeakMixing.Basic
import TauCeti.Analysis.SpecificLimits.Cesaro.Density
import TauCeti.Dynamics.Ergodic.WeakMixing.Product
import TauCeti.Dynamics.Ergodic.WeakMixing.Spectral

/-!
# Weak mixing of a map: correlations, products and iterates

Let `T` preserve a probability measure `μ`, and for measurable sets `A`, `B` let
`r(n) = μ(A ∩ T⁻ⁿ B) - μ(A) μ(B)`. Weak mixing of `T` is equivalent to
`N⁻¹ ∑_{n < N} |r(n)| → 0` for all `A` and `B` (`TauCeti.weakMixing_iff_tendsto_cesaro`). This file
draws the consequences.

* `TauCeti.weakMixing_iff_tendsto_cesaro_sq`: the same with `r(n)²`.
* `TauCeti.weakMixing_iff_exists_density_one`: for all `A` and `B` there is a set `J ⊆ ℕ` of density
  one, `#(J ∩ [0, N)) / N → 1`, with `μ(A ∩ T⁻ⁿ B) → μ(A) μ(B)` as `n → ∞` along `J`. This is the
  lemma of Koopman and von Neumann (`TauCeti.tendsto_cesaro_iff_exists_density_one`).
* `TauCeti.WeakMixing.ergodic_prodMap_of_ergodic`: the product of a weakly mixing map with any
  ergodic map of a probability space is ergodic; `TauCeti.weakMixing_iff_forall_ergodic_prodMap`
  says that this characterizes weak mixing.
* `TauCeti.WeakMixing.prodMap`: products of weakly mixing maps are weakly mixing.
* `TauCeti.WeakMixing.iterate`: `T^[k]` is weakly mixing for every `k ≥ 1`. In contrast, iterates of
  an ergodic map need not be ergodic: the square of the swap of two points is the identity.

## References

* O. Sarig, *Lecture notes on ergodic theory*, 2023, Theorem 3.2, p. 91.
-/

public section

open Filter MeasureTheory Topology

namespace TauCeti

universe u

variable {X : Type u} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- The deviation of a correlation from the product of the measures is at most `1`. -/
private theorem abs_measureReal_inter_sub_le (A B : Set X) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ 1 := by
  have h₁ : μ.real A * μ.real B ≤ 1 :=
    (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans measureReal_le_one
  have h₂ : 0 ≤ μ.real A * μ.real B := mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A ∩ B),
    measureReal_le_one (μ := μ) (s := A ∩ B)]

/-- **Weak mixing with squared deviations.** A map preserving a probability measure is weakly mixing
exactly when, for all measurable sets `A` and `B`, the Cesàro means of
`(μ(A ∩ T⁻ⁿ B) - μ(A) μ(B))²` tend to `0`. -/
theorem weakMixing_iff_tendsto_cesaro_sq (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, (μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2)
        atTop (𝓝 0) := by
  refine (weakMixing_iff_tendsto_cesaro hT).trans (forall₄_congr fun A B _ hB ↦ ?_)
  refine tendsto_cesaro_abs_iff_tendsto_cesaro_sq (C := 1) fun n ↦ ?_
  rw [← (hT.iterate n).measureReal_preimage hB.nullMeasurableSet]
  exact abs_measureReal_inter_sub_le _ _

/-- **Weak mixing as convergence along a set of density one.** A map preserving a probability
measure is weakly mixing exactly when, for all measurable sets `A` and `B`, there is a set `J ⊆ ℕ`
with `#(J ∩ [0, N)) / N → 1` along which `μ(A ∩ T⁻ⁿ B)` tends to `μ(A) μ(B)`. -/
theorem weakMixing_iff_exists_density_one (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      ∃ J : Set ℕ, Tendsto (fun N : ℕ ↦ ((J ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 1) ∧
        Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) (atTop ⊓ 𝓟 J)
          (𝓝 (μ.real A * μ.real B)) := by
  refine (weakMixing_iff_tendsto_cesaro hT).trans (forall₄_congr fun A B _ hB ↦ ?_)
  refine (tendsto_cesaro_iff_exists_density_one (fun n ↦ abs_nonneg _) (C := 1) fun n ↦ ?_).trans
    (exists_congr fun J ↦ and_congr_right fun _ ↦ ?_)
  · rw [← (hT.iterate n).measureReal_preimage hB.nullMeasurableSet]
    exact abs_measureReal_inter_sub_le _ _
  · rw [tendsto_iff_norm_sub_tendsto_zero (b := μ.real A * μ.real B)]
    simp only [Real.norm_eq_abs]

/-- **The multiplier property of weak mixing.** The product of a weakly mixing map with any ergodic
map of a probability space is ergodic. -/
theorem WeakMixing.ergodic_prodMap_of_ergodic (hT : WeakMixing T μ) {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y → Y} (hS : Ergodic S ν) :
    Ergodic (Prod.map T S) (μ.prod ν) :=
  hT.toMeasurePreserving.ergodic_prodMap_of_tendsto_cesaro
    ((weakMixing_iff_tendsto_cesaro hT.toMeasurePreserving).1 hT) hS

/-- **Weak mixing and ergodic multipliers.** A map preserving a probability measure is weakly mixing
exactly when its product with every ergodic map of a probability space is ergodic. -/
theorem weakMixing_iff_forall_ergodic_prodMap (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      (S : Y → Y), Ergodic S ν → Ergodic (Prod.map T S) (μ.prod ν) := by
  refine ⟨fun h _ _ _ _ _ hS ↦ h.ergodic_prodMap_of_ergodic hS, fun h ↦ ⟨hT, h X μ T ?_⟩⟩
  -- The product with the one-point system is ergodic, hence so is its factor `T`.
  have hpt : Ergodic (id : PUnit.{u + 1} → PUnit) (Measure.dirac PUnit.unit) :=
    .of_preimage_eq (.id _) fun s _ _ ↦ eventuallyEmptyOrUniv_iff'.2 <|
       (Set.eq_empty_or_nonempty s).imp (fun hs ↦ .of_eq hs)
        fun hs ↦ .of_eq (Subsingleton.eq_univ_of_nonempty hs)
  exact measurePreserving_fst.ergodic_of_ergodic_semiconj
    (h PUnit (Measure.dirac PUnit.unit) id hpt) hT.measurable fun _ ↦ rfl

/-- **Products of weakly mixing maps are weakly mixing.** -/
theorem WeakMixing.prodMap (hT : WeakMixing T μ) {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {S : Y → Y} (hS : WeakMixing S ν) :
    WeakMixing (Prod.map T S) (μ.prod ν) := by
  have hTS := hT.toMeasurePreserving.prod hS.toMeasurePreserving
  refine ⟨hTS, ?_⟩
  -- Multiply the ergodic map `T × S` by `S` and then by `T`.
  have h := hT.ergodic_prodMap_of_ergodic
    (hS.ergodic_prodMap_of_ergodic (hT.ergodic_prodMap_of_ergodic hS.ergodic))
  exact ((measurePreserving_prodAssoc μ ν (μ.prod ν)).symm _).ergodic_of_ergodic_semiconj h
    (hTS.prod hTS).measurable fun _ ↦ rfl

/-- **Iterates of a weakly mixing map are weakly mixing.** -/
theorem WeakMixing.iterate (hT : WeakMixing T μ) {k : ℕ} (hk : k ≠ 0) : WeakMixing T^[k] μ := by
  refine (weakMixing_iff_tendsto_cesaro (hT.toMeasurePreserving.iterate k)).2 fun A B hA hB ↦ ?_
  have h := tendsto_cesaro_comp_mul (fun n ↦ abs_nonneg _) hk
    ((weakMixing_iff_tendsto_cesaro hT.toMeasurePreserving).1 hT A B hA hB)
  simpa only [Function.iterate_mul] using h

end TauCeti
