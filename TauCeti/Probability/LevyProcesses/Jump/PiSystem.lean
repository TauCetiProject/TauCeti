/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.LevyProcesses.Jump.Measure
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.Probability.InfinitelyDivisible.LevyTriplet
import TauCeti.Probability.RandomMeasure.PiSystem

/-!
# The numbers of jumps in windows determine the jump measure

The rectangles `[0, t] × B`, with `B` a Borel set and `B \ {0}` bounded away from `0`, are a
π-system which generates the σ-algebra of `ℝ≥0 × ℝ`, and the jump measure of a real process is
finite on them. So the numbers of jumps in `(0, t]` with size in finitely many Borel sets bounded
away from `0`, as processes in `t`, determine

* the law of the jump measure
  (`TauCeti.map_levyJumpMeasure_eq_of_forall_identDistrib_measureReal`);
* independence from the jump measure
  (`TauCeti.indepFun_levyJumpMeasure_of_forall_indepFun_measureReal`).

Both follow from the criteria for a general random measure and a general π-system,
`MeasureTheory.Measure.map_eq_of_forall_map_eval_eq_of_isPiSystem` and
`MeasureTheory.Measure.indepFun_of_forall_indepFun_eval_of_isPiSystem`. The process need not be a
Lévy process, and its jump measure is only assumed to be almost everywhere measurable.

## References

* O. Kallenberg, *Random Measures, Theory and Applications*, Probability Theory and Stochastic
  Modelling 77, Springer, 2017, Chapter 2.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.LevyTriplet
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {k : ℕ} {B : Fin k → Set ℝ}

/-! ### The rectangles -/

/-- The measurable sets of jump sizes which are bounded away from `0`, up to the point `0`. -/
private def markSets : Set (Set ℝ) := {A | MeasurableSet A ∧ ∀ᶠ r in 𝓝 0, r ∉ A \ {0}}

private lemma sigmaFiniteCover_mem (n : ℕ) : sigmaFiniteCover n ∈ markSets :=
  ⟨measurableSet_sigmaFiniteCover n, eventually_notMem_sigmaFiniteCover_sdiff_singleton n⟩

private lemma isPiSystem_markSets : IsPiSystem markSets := fun _ hA _ hB _ ↦
  ⟨hA.1.inter hB.1, hA.2.mono fun _ hr h ↦ hr ⟨h.1.1, h.2⟩⟩

private lemma generateFrom_markSets :
    MeasurableSpace.generateFrom markSets = Real.measurableSpace := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun A hA ↦ hA.1) fun A hA ↦ ?_
  rw [← inter_univ A, ← iUnion_sigmaFiniteCover, inter_iUnion]
  exact .iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
    ⟨hA.inter (sigmaFiniteCover_mem n).1,
      (sigmaFiniteCover_mem n).2.mono fun _ hr h ↦ hr ⟨h.1.2, h.2⟩⟩

/-- The rectangles `[0, t] × A` with `A ∈ markSets`. -/
private def windowSets : Set (Set (ℝ≥0 × ℝ)) := image2 (· ×ˢ ·) (range Iic) markSets

private lemma windowCover_mem (n : ℕ) : Iic (n : ℝ≥0) ×ˢ sigmaFiniteCover n ∈ windowSets :=
  mem_image2_of_mem (mem_range_self _) (sigmaFiniteCover_mem n)

private lemma iUnion_windowCover : ⋃ n : ℕ, Iic (n : ℝ≥0) ×ˢ sigmaFiniteCover n = univ := by
  rw [iUnion_prod_of_monotone (fun _ _ h ↦ Iic_subset_Iic.2 (Nat.cast_le.2 h))
      monotone_sigmaFiniteCover,
    iUnion_Iic_of_not_bddAbove_range (not_bddAbove_of_tendsto_atTop tendsto_natCast_atTop_atTop),
    iUnion_sigmaFiniteCover, univ_prod_univ]

private lemma generateFrom_windowSets :
    (inferInstance : MeasurableSpace (ℝ≥0 × ℝ)) = MeasurableSpace.generateFrom windowSets := by
  have h₁ : (inferInstance : MeasurableSpace ℝ≥0) = .generateFrom (range Iic) :=
    (BorelSpace.measurable_eq (X := ℝ≥0)).trans (borel_eq_generateFrom_Iic ℝ≥0)
  rw [windowSets, ← generateFrom_prod_eq ⟨fun n ↦ Iic (n : ℝ≥0), fun _ ↦ mem_range_self _,
    iUnion_Iic_of_not_bddAbove_range (not_bddAbove_of_tendsto_atTop tendsto_natCast_atTop_atTop)⟩
    ⟨sigmaFiniteCover, sigmaFiniteCover_mem, iUnion_sigmaFiniteCover⟩, generateFrom_markSets,
    ← h₁]

/-- A finite family of sets of `windowSets` consists of rectangles `[0, t i] × B i`, and the sets
`B i \ {0}` are measurable and bounded away from `0`. -/
private lemma exists_eq_Iic_prod_of_mem_windowSets {A : Fin k → Set (ℝ≥0 × ℝ)}
    (hA : ∀ i, A i ∈ windowSets) :
    ∃ (t : Fin k → ℝ≥0) (B : Fin k → Set ℝ), (∀ i, B i ∈ markSets) ∧
      (∀ i, MeasurableSet (B i \ {0})) ∧ (∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i \ {0}) ∧
        A = fun i ↦ Iic (t i) ×ˢ B i := by
  choose S hS B hB hSB using hA
  choose t ht using hS
  exact ⟨t, B, hB, fun i ↦ MeasurableSet.diff (hB i).1 (measurableSet_singleton 0),
    fun i ↦ (hB i).2, funext fun i ↦ by rw [ht i]; exact (hSB i).symm⟩

/-- The numbers of jumps in the rectangles of `windowSets` in terms of windows `(0, t]` and of jump
sizes bounded away from `0`. -/
private lemma levyJumpMeasure_Iic_prod_eq_ofReal {t : Fin k → ℝ≥0} (hB : ∀ i, B i ∈ markSets) :
    (fun ω i ↦ levyJumpMeasure X ω (Iic (t i) ×ˢ B i)) = fun ω i ↦
      ENNReal.ofReal ((levyJumpMeasure X ω).real (Ioc 0 (t i) ×ˢ (B i \ {0}))) := by
  funext ω i
  rw [measure_Iic_prod_eq_measure_Ioc_prod_sdiff (levyJumpMeasure_singleton_zero_prod_univ X ω)
    (levyJumpMeasure_univ_prod_singleton_zero X ω), ofReal_measureReal
    (levyJumpMeasure_Ioc_prod_lt_top X ω (MeasurableSet.diff (hB i).1 (measurableSet_singleton 0))
      (hB i).2 _ _).ne]

private lemma levyJumpMeasure_windowCover_ne_top (ω : Ω) (n : ℕ) :
    levyJumpMeasure X ω (Iic (n : ℝ≥0) ×ˢ sigmaFiniteCover n) ≠ ∞ := by
  have hK := sigmaFiniteCover_mem n
  rw [measure_Iic_prod_eq_measure_Ioc_prod_sdiff (levyJumpMeasure_singleton_zero_prod_univ X ω)
    (levyJumpMeasure_univ_prod_singleton_zero X ω)]
  exact (levyJumpMeasure_Ioc_prod_lt_top X ω
    (MeasurableSet.diff hK.1 (measurableSet_singleton 0)) hK.2 _ _).ne

/-! ### The criteria -/

/-- **The numbers of jumps determine the law of the jump measure.** Let `N` be a random measure on
`ℝ≥0 × ℝ` without mass at time `0` or at the mark `0`, and with finite mass on `(0, t] × B` for `B`
bounded away from `0`. If, for all finite families of measurable sets `B i` bounded away from `0`,
the numbers of jumps of `X` in `(0, t]` with size in `B i` have the same law, as processes in `t`,
as the masses `N ((0, t] × B i)`, then the jump measure of `X` has the same law as `N`. -/
theorem map_levyJumpMeasure_eq_of_forall_identDistrib_measureReal [IsFiniteMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {N : Ω' → Measure (ℝ≥0 × ℝ)}
    (hX : AEMeasurable (levyJumpMeasure X) P) (hN : AEMeasurable N Q)
    (h0 : ∀ᵐ ω ∂Q, N ω ({0} ×ˢ univ) = 0) (h0' : ∀ᵐ ω ∂Q, N ω (univ ×ˢ {0}) = 0)
    (hfin : ∀ B : Set ℝ, MeasurableSet B → (∀ᶠ r in 𝓝 0, r ∉ B) →
      ∀ t, ∀ᵐ ω ∂Q, N ω (Ioc 0 t ×ˢ B) < ∞)
    (h : ∀ (n : ℕ) (B : Fin n → Set ℝ), (∀ i, MeasurableSet (B i)) →
      (∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i) →
        IdentDistrib (fun ω t i ↦ (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ B i))
          (fun ω t i ↦ (N ω).real (Ioc 0 t ×ˢ B i)) P Q) :
    P.map (levyJumpMeasure X) = Q.map N := by
  refine Measure.map_eq_of_forall_map_eval_eq_of_isPiSystem generateFrom_windowSets
    (isPiSystem_Iic.prod isPiSystem_markSets) windowCover_mem iUnion_windowCover hX hN
    (fun n ↦ ae_of_all _ fun ω ↦ levyJumpMeasure_windowCover_ne_top ω n) fun n A hA ↦ ?_
  obtain ⟨t, B, hB, hB', hB0, rfl⟩ := exists_eq_Iic_prod_of_mem_windowSets hA
  have hid := (h n _ hB' hB0).comp
    (u := fun (y : ℝ≥0 → Fin n → ℝ) i ↦ ENNReal.ofReal (y (t i) i)) (by fun_prop)
  have hN' : (fun ω i ↦ N ω (Iic (t i) ×ˢ B i)) =ᵐ[Q] fun ω i ↦
      ENNReal.ofReal ((N ω).real (Ioc 0 (t i) ×ˢ (B i \ {0}))) := by
    filter_upwards [h0, h0', ae_all_iff.2 fun i ↦ hfin _ (hB' i) (hB0 i) (t i)] with ω h0 h0' hω
    funext i
    rw [measure_Iic_prod_eq_measure_Ioc_prod_sdiff h0 h0', ofReal_measureReal (hω i).ne]
  rw [levyJumpMeasure_Iic_prod_eq_ofReal hB, Measure.map_congr hN']
  exact hid.map_eq

/-- **Independence from the jump measure.** A random variable `Y` is independent of the jump measure
of a process as soon as it is independent of the numbers of jumps in `(0, t]` with size in `B i`, as
processes in `t`, for all finite families of measurable sets `B i` which are bounded away from
`0`. -/
theorem indepFun_levyJumpMeasure_of_forall_indepFun_measureReal [IsZeroOrProbabilityMeasure P]
    {β : Type*} [MeasurableSpace β] {Y : Ω → β} (hN : AEMeasurable (levyJumpMeasure X) P)
    (h : ∀ (n : ℕ) (B : Fin n → Set ℝ), (∀ i, MeasurableSet (B i)) →
      (∀ i, ∀ᶠ r in 𝓝 0, r ∉ B i) →
        IndepFun Y (fun ω t i ↦ (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ B i)) P) :
    IndepFun Y (levyJumpMeasure X) P := by
  refine Measure.indepFun_of_forall_indepFun_eval_of_isPiSystem generateFrom_windowSets
    (isPiSystem_Iic.prod isPiSystem_markSets) windowCover_mem iUnion_windowCover hN
    (fun n ↦ ae_of_all _ fun ω ↦ levyJumpMeasure_windowCover_ne_top ω n) fun n A hA ↦ ?_
  obtain ⟨t, B, hB, hB', hB0, rfl⟩ := exists_eq_Iic_prod_of_mem_windowSets hA
  rw [levyJumpMeasure_Iic_prod_eq_ofReal hB]
  exact (h n _ hB' hB0).comp (φ := id)
    (ψ := fun (y : ℝ≥0 → Fin n → ℝ) i ↦ ENNReal.ofReal (y (t i) i)) measurable_id (by fun_prop)

end TauCeti
