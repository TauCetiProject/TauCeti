/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.LeftLimProcess
import TauCeti.Probability.Process.Jump.GraphSum
import TauCeti.Probability.Process.OscillationExit
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Sums over the jumps of an adapted càdlàg process are adapted

Let `X` be a strongly adapted process with càdlàg paths, with left-limit process `X₋`
(`MeasureTheory.leftLimProcess`). A sum over the jumps of `X` up to time `t` is known at time `t`:
if `φ` is a continuous function with `φ (w, x, x) = 0` and `W` is a strongly progressive process,
then the process `t ↦ ∑_{s ≤ t} φ (W s, X₋ s, X s)` is adapted as soon as the sums converge
(`MeasureTheory.StronglyAdapted.stronglyAdapted_tsum_Iic_comp_leftLimProcess`). Examples are the sum
of the squared jumps `∑ ‖X s - X₋ s‖²`, its weighted versions `∑ ‖V s‖² ‖X s - X₋ s‖²`, and the
jump terms `∑ (f (X s) - f (X₋ s) - f' (X₋ s) (X s - X₋ s))` of Itô's formula.

The sum runs over all the times `s ≤ t`, uncountably many in general. It is nevertheless measurable
because every jump occurs at an oscillation exit time of level `1 / (k + 1)` for some `k`
(`IsCadlag.exists_oscillationExit_eq_of_not_tendsto`), and these are countably many stopping times.
Neither completeness nor right-continuity of the filtration is needed.

The value `X₋ s` is the left limit of the path at `s`, or its value at the predecessor of `s` when
there is one, and `X₋ ⊥ = X ⊥`. So on `ℕ` the jumps are the increments, and there is no jump at the
initial time.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory.StronglyAdapted

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [TopologicalSpace E] [PseudoMetrizableSpace E] [AddCommMonoid G] [TopologicalSpace G]
  [ContinuousAdd G] {m : MeasurableSpace Ω} {ℱ : Filtration ι m} {X : ι → Ω → E}

/-- **Sums over the jumps of an adapted càdlàg process are adapted.** Let `X` be a strongly adapted
process with càdlàg paths, and let `Y` be a strongly progressive process with `Y s ω = 0` whenever
the path of `X` does not jump at `s`, that is whenever it converges to `X s ω` along the times
strictly before `s`. If the values `Y s ω`, `s ≤ t`, are always summable, then the process
`t ↦ ∑_{s ≤ t} Y s` is adapted. The filtration is arbitrary. -/
theorem stronglyAdapted_tsum_Iic_of_forall_tendsto [PseudoMetrizableSpace G] {Y : ι → Ω → G}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (X · ω)) (hY : IsStronglyProgressive ℱ Y)
    (hXY : ∀ s ω, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X s ω)) → Y s ω = 0)
    (hs : ∀ (t : ι) ω, Summable fun s : Iic t ↦ Y s ω) :
    StronglyAdapted ℱ fun t ω ↦ ∑' s : Iic t, Y s ω := by
  let := pseudoMetrizableSpacePseudoMetric E
  -- The jumps occur at the oscillation exit times of levels `1 / (k + 1)`.
  refine hY.stronglyAdapted_tsum_Iic
    (T := fun (p : ℕ × ℕ) ω ↦ TauCeti.oscillationExit (X · ω) (1 / (p.1 + 1)) p.2)
    (fun p ↦ hX.isStoppingTime_oscillationExit hc Nat.one_div_pos_of_nat p.2)
    (fun s ω hsω ↦ hXY s ω (not_not.1 fun h ↦ hsω ?_)) hs
  obtain ⟨k, n, hkn⟩ := (hc ω).exists_oscillationExit_eq_of_not_tendsto h
  exact mem_iUnion.2 ⟨(k, n), mem_stochGraph.2 hkn.symm⟩

/-- **Weighted sums over the jumps of an adapted càdlàg process are adapted.** Let `X` be a strongly
adapted process with càdlàg paths, let `W` be a strongly progressive process, and let `φ` be a
continuous function with `φ (w, x, x) = 0`. If the values `φ (W s ω, X₋ s ω, X s ω)`, `s ≤ t`, are
always summable, then the process `t ↦ ∑_{s ≤ t} φ (W s, X₋ s, X s)` is adapted. The filtration is
arbitrary. -/
theorem stronglyAdapted_tsum_Iic_comp_leftLimProcess [TopologicalSpace F] [MetrizableSpace G]
    {φ : F × E × E → G} {W : ι → Ω → F} (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsCadlag (X · ω)) (hW : IsStronglyProgressive ℱ W) (hφ : Continuous φ)
    (hφ₀ : ∀ w x, φ (w, x, x) = 0)
    (hs : ∀ (t : ι) ω, Summable fun s : Iic t ↦ φ (W s ω, leftLimProcess X s ω, X s ω)) :
    StronglyAdapted ℱ fun t ω ↦ ∑' s : Iic t, φ (W s ω, leftLimProcess X s ω, X s ω) := by
  refine hX.stronglyAdapted_tsum_Iic_of_forall_tendsto hc
    (Y := fun s ω ↦ φ (W s ω, leftLimProcess X s ω, X s ω)) (fun t ↦ ?_) (fun s ω h ↦ ?_) hs
  · exact hφ.comp_stronglyMeasurable ((hW t).prodMk
      (((hX.isStronglyPredictable_leftLimProcess_of_isCadlag hc).isStronglyProgressive t).prodMk
        (hX.isStronglyProgressive_of_isRightContinuous (fun ω ↦ (hc ω).isRightContinuous) t)))
  · rcases eq_or_ne s ⊥ with rfl | hs
    · simp [hφ₀]
    -- `X₋ s ω` and `X s ω` are limits of the same path, so `φ` does not distinguish them.
    have : Nonempty (Iio s) := ⟨⟨⊥, bot_lt_iff_ne_bot.2 hs⟩⟩
    have hins : Inseparable (leftLimProcess X s ω) (X s ω) :=
      tendsto_nhds_unique_inseparable
        (tendsto_coe_Iio_leftLimProcess ((hc ω).tendsto_nhdsLT s)) h
    rw [(((Inseparable.refl (W s ω)).prod (hins.prod .rfl)).map hφ).eq, hφ₀]

end MeasureTheory.StronglyAdapted
