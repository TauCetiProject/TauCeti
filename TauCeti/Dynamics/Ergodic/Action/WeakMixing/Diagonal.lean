/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Eigenfunction
public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Basic
public import TauCeti.MeasureTheory.Group.Action
import TauCeti.Analysis.Semigroups.Group.MeanErgodic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Dynamics.Ergodic.Action.Mixing.Eigenfunction
import TauCeti.Dynamics.Ergodic.Action.TimeMap
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Koopman
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Product
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Weak mixing of real flows: the diagonal action, Cesàro means and time maps

Let `ℝ` act jointly measurably on `X`, preserving a probability measure `μ`. This file proves that
the following are equivalent.

1. The diagonal action of `ℝ` on `X × X` is ergodic for `μ × μ` (`TauCeti.WeakMixingVAdd`).
2. For all measurable `A`, `B`, the averages `T⁻¹ ∫₀ᵀ |μ(A ∩ (t +ᵥ ·)⁻¹' B) - μ(A) μ(B)| dt` tend
   to `0` (`MeasureTheory.Measure.IsWeaklyMixing`).
3. Every measurable eigenfunction of the flow is almost everywhere constant.
4. For one, equivalently for every, `t ≠ 0`, the time-`t` map is weakly mixing: its square
   `Prod.map (t +ᵥ ·) (t +ᵥ ·)` is ergodic for `μ × μ`.

The implications from 3 to 2 and from 2 to 1 are in the sibling files `WeakMixing.Koopman` and
`WeakMixing.Product`. The equivalent condition that functions of integral
`0` have spectral measures vanishing on singletons is in `WeakMixing.Spectral`.

* From 1 to 3: if `f (t +ᵥ x) = χ t * f x` with `|χ t| = 1`, then `f x * conj (f y)` is invariant
  under the diagonal action, hence constant, and by Fubini `f` is constant. The argument works for
  every action (`TauCeti.WeakMixingSMul.exists_ae_eq_const_of_ae_eq_mul`).
* From 2 to 4: let `B` be invariant under the time-`t` map. Then the correlation
  `s ↦ μ((s +ᵥ ·)⁻¹' B ∩ B)` is continuous and has period `t`. A continuous nonnegative periodic
  function whose averages tend to `0` vanishes, so the correlation is `μ(B)²` for every `s`; at
  `s = 0` this gives `μ(B) = μ(B)²`. So every time map with `t ≠ 0` is ergodic
  (`MeasureTheory.Measure.IsWeaklyMixing.ergodic_vadd`). Apply this to the diagonal flow, which is
  weakly mixing too (`MeasureTheory.Measure.IsWeaklyMixing.prod`).
* From 4 to 1: a set invariant under the flow is invariant under each of its time maps.

In contrast to weak mixing, ergodicity of a flow does not pass to its time maps: the time-`1` map of
the unit speed flow on `ℝ / ℤ` is the identity.

## Main results

* `MeasureTheory.Measure.IsWeaklyMixing.exists_ae_eq_const_of_eigenfunction` and
  `MeasureTheory.Measure.isWeaklyMixing_iff_forall_eigenfunction`: eigenfunctions of a weakly mixing
  flow are almost everywhere constant, and this characterizes weak mixing.
* `MeasureTheory.Measure.isWeaklyMixing_iff_forall_mem_eigenspace_koopmanGroup` and
  `MeasureTheory.Measure.isWeaklyMixing_iff_forall_mem_orthogonal_eigenspace_koopmanGroup`: the same
  criterion in `L²`. The flow is weakly mixing exactly when every eigenvector of the Koopman group
  is a multiple of `1`, and exactly when every function of integral `0` is orthogonal to every
  eigenspace of the Koopman group.
* `MeasureTheory.Measure.IsWeaklyMixing.prod`: products of weakly mixing flows are weakly mixing.
* `TauCeti.weakMixingVAdd_real_iff_isWeaklyMixing` and
  `TauCeti.weakMixingVAdd_real_iff_tendsto_average`: the equivalence of 1 and 2.
* `TauCeti.weakMixingVAdd_real_iff_forall_eigenfunction`: the equivalence of 1 and 3.
* `TauCeti.weakMixingVAdd_real_iff_ergodic_prodMap_vadd`,
  `TauCeti.weakMixingVAdd_real_iff_weakMixingSMul_iterateMulAct`: the equivalence of 1 and 4.

## References

* M. Hochman, *Notes on ergodic theory*, 2012, Chapter 6, for a single measure-preserving map, with
  weak mixing defined as ergodicity of the square (Definition 6.1.1).
* M. Auer, [*Weak mixing and sparse equidistribution*](https://arxiv.org/abs/2408.15238v3),
  Theorem 3, for the equivalence of 1 and 4, stated there for continuous actions of `ℝ^d`. The proof
  here, by periodicity of the correlations of an invariant set, is a different one.
-/

public section

open Filter MeasureTheory Set Topology

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-! ### Eigenfunctions of a weakly mixing flow -/

/-- **Eigenfunctions of a weakly mixing action are constant.** For a weakly mixing jointly
measurable action of `ℝ` preserving a finite measure `μ`, every a.e. strongly measurable
`f : X → ℂ` with, for some `a` and every `t`, `f(t +ᵥ x) = exp(2πiat) f(x)` for almost every `x`,
is almost everywhere constant. This is one half of the eigenfunction criterion for weak mixing. -/
theorem IsWeaklyMixing.exists_ae_eq_const_of_eigenfunction {X : Type*} [MeasurableSpace X]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X} [IsFiniteMeasure μ]
    [VAddInvariantMeasure ℝ X μ] (h : IsWeaklyMixing μ) {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) {a : ℝ}
    (heig : ∀ t : ℝ, (fun x => f (t +ᵥ x)) =ᵐ[μ]
      fun x => Complex.exp (2 * Real.pi * a * t * Complex.I) * f x) :
    ∃ c : ℂ, f =ᵐ[μ] Function.const X c := by
  -- The total mass is `0` or `1`, so `μ` is zero or a probability measure.
  rcases h.measureReal_univ_eq_zero_or_one with h0 | h1
  · rw [measureReal_eq_zero_iff, measure_univ_eq_zero] at h0
    exact ⟨0, by simp [h0, Filter.EventuallyEq]⟩
  have : IsProbabilityMeasure μ := ⟨(ENNReal.toReal_eq_one_iff _).1 h1⟩
  have := h.ergodicVAdd
  refine (TauCeti.weakMixingVAdd_iff.2 h.ergodicVAdd_prod).exists_ae_eq_const_of_ae_eq_mul hf
    (Complex.norm_exp_two_pi_mul_ofReal_mul_ofReal_mul_I a) heig

/-- **The eigenfunction criterion for weak mixing.** A jointly measurable action of `ℝ` preserving
a probability measure `μ` is weakly mixing exactly when every a.e. strongly measurable
`f : X → ℂ` with, for some `a` and every `t`, `f(t +ᵥ x) = exp(2πiat) f(x)` for almost every
`x`, is almost everywhere constant. -/
theorem isWeaklyMixing_iff_forall_eigenfunction :
    IsWeaklyMixing μ ↔ ∀ f : X → ℂ, AEStronglyMeasurable f μ → ∀ a : ℝ,
      (∀ t : ℝ, (fun x => f (t +ᵥ x)) =ᵐ[μ]
        fun x => Complex.exp (2 * Real.pi * a * t * Complex.I) * f x) →
      ∃ c : ℂ, f =ᵐ[μ] Function.const X c :=
  ⟨fun h _ hf _ heig => h.exists_ae_eq_const_of_eigenfunction hf heig,
    isWeaklyMixing_of_forall_eigenfunction⟩

/-- **Koopman eigenvectors of a weakly mixing flow are constant.** For a weakly mixing jointly
measurable action of `ℝ` preserving a finite measure `μ`, every common eigenvector of the Koopman
group on complex `L²(μ)` is a multiple of the constant function `1`. -/
theorem IsWeaklyMixing.exists_eq_smul_of_mem_eigenspace_koopmanGroup {X : Type*}
    [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X} [IsFiniteMeasure μ]
    [VAddInvariantMeasure ℝ X μ] (h : IsWeaklyMixing μ) {ω : ℝ} {u : Lp ℂ 2 μ}
    (hu : u ∈ (TauCeti.koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top).eigenspace
      (TauCeti.koopmanGroup_isUnitary μ ℂ).isComplexLinear ω) :
    ∃ c : ℂ, u = c • Lp.const 2 μ (1 : ℂ) := by
  obtain ⟨c, hc⟩ := h.exists_ae_eq_const_of_eigenfunction (Lp.aestronglyMeasurable u)
    (TauCeti.ae_eq_of_mem_eigenspace_koopmanGroup hu)
  refine ⟨c, ?_⟩
  rw [← Lp.const_smul, smul_eq_mul, mul_one]
  exact Lp.ext (hc.trans (Lp.coeFn_const 2 μ c).symm)

/-- **The Koopman eigenvector criterion for weak mixing.** A jointly measurable action of `ℝ`
preserving a probability measure `μ` is weakly mixing exactly when every common eigenvector of the
Koopman group on complex `L²(μ)` is a multiple of the constant function `1`. -/
theorem isWeaklyMixing_iff_forall_mem_eigenspace_koopmanGroup :
    IsWeaklyMixing μ ↔ ∀ ω : ℝ, ∀ u ∈
      (TauCeti.koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top).eigenspace
        (TauCeti.koopmanGroup_isUnitary μ ℂ).isComplexLinear ω,
      ∃ c : ℂ, u = c • Lp.const 2 μ (1 : ℂ) :=
  ⟨fun h _ _ hu ↦ h.exists_eq_smul_of_mem_eigenspace_koopmanGroup hu,
    isWeaklyMixing_of_forall_mem_eigenspace_koopmanGroup⟩

/-- **Weak mixing as orthogonality to the Koopman eigenspaces.** A jointly measurable action of `ℝ`
preserving a probability measure `μ` is weakly mixing exactly when every function in complex `L²(μ)`
of integral `0` is orthogonal to every eigenspace of the Koopman group. -/
theorem isWeaklyMixing_iff_forall_mem_orthogonal_eigenspace_koopmanGroup :
    IsWeaklyMixing μ ↔ ∀ f : Lp ℂ 2 μ, ∫ x, f x ∂μ = 0 → ∀ ω : ℝ,
      f ∈ ((TauCeti.koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top).eigenspace
        (TauCeti.koopmanGroup_isUnitary μ ℂ).isComplexLinear ω)ᗮ := by
  rw [isWeaklyMixing_iff_forall_mem_eigenspace_koopmanGroup]
  refine ⟨fun h f hf ω ↦ (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_, fun h ω u hu ↦
    (TauCeti.koopmanGroup_isUnitary μ ℂ).exists_eq_smul_of_mem_eigenspace
      (TauCeti.koopmanGroup_const μ ℂ 2 ENNReal.ofNat_ne_top 1)
      (fun v hv ↦ h v ((L2.inner_const_one v).symm.trans hv) ω) hu⟩
  obtain ⟨c, rfl⟩ := h ω u hu
  exact (inner_smul_left _ _ _).trans (mul_eq_zero_of_right _ ((L2.inner_const_one f).trans hf))

/-! ### Time maps of a weakly mixing flow -/

/-- **Time maps of a weakly mixing flow are ergodic.** For a weakly mixing jointly measurable action
of `ℝ` preserving a probability measure, the map `(t +ᵥ ·)` is ergodic for every `t ≠ 0`. -/
theorem IsWeaklyMixing.ergodic_vadd (h : IsWeaklyMixing μ) {t : ℝ} (ht : t ≠ 0) :
    Ergodic (fun x : X ↦ t +ᵥ x) μ := by
  refine .of_preimage_eq (measurePreserving_vadd t μ) fun B hB hinv ↦ ?_
  -- The deviation of the correlation of `B` with itself is continuous and has period `t`.
  set g : ℝ → ℝ := fun s ↦ |μ.real ((fun x ↦ s +ᵥ x) ⁻¹' B ∩ B) - μ.real B * μ.real B| with hg
  have hcont : Continuous g := ((TauCeti.continuous_measureReal_preimage_vadd_inter μ hB hB
    (measure_ne_top _ _) (measure_ne_top _ _)).sub continuous_const).abs
  have hper : Function.Periodic g t := fun s ↦ by
    have hpre : (fun x : X ↦ (s + t) +ᵥ x) ⁻¹' B = (fun x ↦ s +ᵥ x) ⁻¹' B := by
      ext x
      rw [mem_preimage, mem_preimage, add_comm, add_vadd]
      exact Set.ext_iff.1 hinv (s +ᵥ x)
    simp only [hg, hpre]
  -- So it vanishes, and at time `0` this says that `μ B` is `0` or `1`.
  have h0 := congrFun (hper.eq_zero_of_tendsto_average_zero ht hcont (fun _ ↦ abs_nonneg _)
    (isWeaklyMixing_def.1 h B B hB hB)) 0
  simp only [hg, Pi.zero_apply, zero_vadd, preimage_id', inter_self, abs_eq_zero, sub_eq_zero] at h0
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hB]
  rcases eq_zero_or_one_of_sq_eq_self ((pow_two _).trans h0.symm) with h1 | h1
  · exact .inl ((measureReal_eq_zero_iff).1 h1)
  · exact .inr ((ENNReal.toReal_eq_one_iff _).1 h1)

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-! ### The equivalences -/

/-- **Weak mixing of real flows: the diagonal action and Cesàro means.** For a jointly measurable
action of `ℝ` preserving a probability measure, the diagonal action on `X × X` is ergodic exactly
when the deviations `|μ((t +ᵥ ·)⁻¹' A ∩ B) - μ(A) μ(B)|` of the correlations of measurable sets tend
to `0` in Cesàro mean. -/
theorem weakMixingVAdd_real_iff_isWeaklyMixing : WeakMixingVAdd ℝ X μ ↔ IsWeaklyMixing μ := by
  refine ⟨fun h ↦ isWeaklyMixing_of_forall_eigenfunction fun f hf a heig ↦
    h.exists_ae_eq_const_of_ae_eq_mul hf
      (Complex.norm_exp_two_pi_mul_ofReal_mul_ofReal_mul_I a) heig, fun h ↦ ?_⟩
  have := h.ergodicVAdd
  exact weakMixingVAdd_iff.2 h.ergodicVAdd_prod

/-- **Weak mixing of real flows as Cesàro decay of correlations.** For a jointly measurable action
of `ℝ` preserving a probability measure, the diagonal action on `X × X` is ergodic exactly when, for
all measurable sets `A` and `B`, `T⁻¹ ∫₀ᵀ |μ(A ∩ (t +ᵥ ·)⁻¹' B) - μ(A) μ(B)| dt → 0`. -/
theorem weakMixingVAdd_real_iff_tendsto_average :
    WeakMixingVAdd ℝ X μ ↔ ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        |μ.real (A ∩ (fun x ↦ t +ᵥ x) ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0) := by
  rw [weakMixingVAdd_real_iff_isWeaklyMixing, isWeaklyMixing_def]
  exact ⟨fun h A B hA hB ↦ by simpa only [inter_comm A, mul_comm (μ.real A)] using h B A hB hA,
    fun h A B hA hB ↦ by simpa only [inter_comm B, mul_comm (μ.real B)] using h B A hB hA⟩

/-- **The eigenfunction criterion for weak mixing of real flows.** For a jointly measurable action
of `ℝ` preserving a probability measure, the diagonal action on `X × X` is ergodic exactly when
every a.e. strongly measurable `f : X → ℂ` with, for some `a` and every `t`,
`f (t +ᵥ x) = exp (2πiat) f x` for almost every `x`, is almost everywhere constant. -/
theorem weakMixingVAdd_real_iff_forall_eigenfunction :
    WeakMixingVAdd ℝ X μ ↔ ∀ f : X → ℂ, AEStronglyMeasurable f μ → ∀ a : ℝ,
      (∀ t : ℝ, (fun x ↦ f (t +ᵥ x)) =ᵐ[μ]
        fun x ↦ Complex.exp (2 * Real.pi * a * t * Complex.I) * f x) →
      ∃ c : ℂ, f =ᵐ[μ] Function.const X c :=
  weakMixingVAdd_real_iff_isWeaklyMixing.trans isWeaklyMixing_iff_forall_eigenfunction

end TauCeti

namespace MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ] [MeasurableSpace Y] [AddAction ℝ Y]
  [MeasurableVAdd₂ ℝ Y] {ν : Measure Y} [IsProbabilityMeasure ν] [VAddInvariantMeasure ℝ Y ν]

/-- **Products of weakly mixing flows are weakly mixing.** -/
theorem IsWeaklyMixing.prod (hμ : IsWeaklyMixing μ) (hν : IsWeaklyMixing ν) :
    IsWeaklyMixing (μ.prod ν) := by
  rw [← TauCeti.weakMixingVAdd_real_iff_isWeaklyMixing, TauCeti.weakMixingVAdd_iff]
  have := hν.ergodicVAdd
  -- Build `X × (Y × (X × Y))` one factor at a time: `ergodicVAdd_prod` takes the ergodicity of the
  -- second factor as an instance, supplied each time by the previous line.
  have : ErgodicVAdd ℝ (X × Y) (μ.prod ν) := hμ.ergodicVAdd_prod
  have : ErgodicVAdd ℝ (Y × X × Y) (ν.prod (μ.prod ν)) := hν.ergodicVAdd_prod
  have : ErgodicVAdd ℝ (X × Y × X × Y) (μ.prod (ν.prod (μ.prod ν))) := hμ.ergodicVAdd_prod
  exact (TauCeti.IsFactorMapVAdd.of_map_vadd (M := ℝ)
    ((measurePreserving_prodAssoc μ ν (μ.prod ν)).symm _) fun _ _ ↦ rfl).ergodicVAdd

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-! ### Weak mixing of the time maps -/

/-- **Weak mixing of a flow and of its time maps.** For a jointly measurable action of `ℝ`
preserving a probability measure and any `t ≠ 0`, the flow is weakly mixing exactly when its
time-`t` map is, in the sense that the square `Prod.map (t +ᵥ ·) (t +ᵥ ·)` is ergodic for
`μ × μ`. -/
theorem weakMixingVAdd_real_iff_ergodic_prodMap_vadd {t : ℝ} (ht : t ≠ 0) :
    WeakMixingVAdd ℝ X μ ↔
      Ergodic (Prod.map (fun x : X ↦ t +ᵥ x) fun x ↦ t +ᵥ x) (μ.prod μ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ weakMixingVAdd_iff.2 (ErgodicVAdd.of_ergodic_vadd t h)⟩
  rw [weakMixingVAdd_real_iff_isWeaklyMixing] at h
  exact (h.prod h).ergodic_vadd ht

/-- **Weak mixing of a flow and of its time maps.** For a jointly measurable action of `ℝ`
preserving a probability measure and any `t ≠ 0`, the flow is weakly mixing exactly when the action
of the iterates of its time-`t` map is. -/
theorem weakMixingVAdd_real_iff_weakMixingSMul_iterateMulAct {t : ℝ} (ht : t ≠ 0) :
    WeakMixingVAdd ℝ X μ ↔ WeakMixingSMul (IterateMulAct fun x : X ↦ t +ᵥ x) X μ :=
  (weakMixingVAdd_real_iff_ergodic_prodMap_vadd ht).trans
    (weakMixingSMul_iterateMulAct_iff (measurable_const_vadd t)).symm

end TauCeti
