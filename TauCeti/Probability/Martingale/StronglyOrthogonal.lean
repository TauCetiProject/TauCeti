/-
Copyright (c) 2026 Rémy Degenne, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.ExpectedStoppedValue
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.DoobMeyer.Uniqueness
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Strongly orthogonal martingales

Two processes `M` and `N` with values in a real inner product space are *strongly orthogonal* if
the real process `⟪M, N⟫` is a martingale. This is a property of the pair at all times, and it is
what makes `‖M‖²` additive up to martingales, hence the predictable quadratic variation additive.

Strong orthogonality is not comparable with orthogonality of the terminal values,
`E⟪M_∞, N_∞⟫ = 0`: in general neither implies the other. A constant vector `c ≠ 0`, seen as a
martingale, is strongly orthogonal to itself although `E⟪c, c⟫ ≠ 0`. Conversely, for independent
centered real variables `ξ₁`, `ξ₂` of variance `1`, the martingales with successive values
`0, ξ₁, ξ₁ + ξ₂` and `0, ξ₁, ξ₁ - ξ₂` have orthogonal terminal values, but the expected value of
their product is `1` at time `1`. What strong orthogonality does say is that `E⟪M_τ, N_τ⟫` is the
same for all bounded stopping times `τ` with countably many values. For adapted processes with
integrable inner products this characterizes it. Boundedness cannot be dropped: at an unbounded
stopping time the expected value may change.

A different statement is that strong orthogonality is preserved when the processes are stopped.
There the stopping time may be unbounded, since the stopped processes are observed at fixed times.

Except in the last section and in `TauCeti.IsStronglyOrthogonal.stoppedProcess`, which assume
right-continuous paths, stopping times have countably many values, so that neither a topology on
the time set nor regularity of the paths nor completeness or right-continuity of the filtration is
needed. The time set is a directed partial order in the stopping-time criterion, and a linear order
in the results on stopped processes, which are evaluated at the minimum of two times.
In these results the filtration is only assumed to be σ-finite. If the time set is countable, every
stopping time has countably many values.

The result on predictable compensators also needs a topology on the time set and right-continuous
paths, namely those of the compensators, since it rests on the uniqueness of the Doob–Meyer
decomposition.

## Main definitions

* `TauCeti.IsStronglyOrthogonal M N ℱ P`: the process `⟪M, N⟫` is a martingale.

## Main statements

* `isStronglyOrthogonal_iff_forall_integral_inner_stoppedValue_of_countable_range`, in the namespace
  `MeasureTheory.StronglyAdapted`: strongly adapted processes `M` and `N` with integrable inner
  products `⟪M t, N t⟫` are strongly orthogonal if and only if `E⟪M_τ, N_τ⟫ = E⟪M_{t₀}, N_{t₀}⟫` for
  all bounded stopping times `τ` with countably many values. For such processes, stopping times with
  two values suffice: `isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_piecewise`, and
  hence so do those with finitely many values:
  `isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_of_finite_range`, both in the same
  namespace.
* `MeasureTheory.Martingale.isStronglyOrthogonal_iff_martingale_norm_add_sq_sub_add`: if `‖M‖² - A`
  and `‖N‖² - B` are martingales, then `M` and `N` are strongly orthogonal if and only if
  `‖M + N‖² - (A + B)` is a martingale.
* `TauCeti.IsStronglyOrthogonal.indist_add_of_martingale_norm_sq_sub`: for strongly orthogonal
  square-integrable processes `M` and `N`, the predictable compensator of `‖M + N‖²` is the sum of
  those of `‖M‖²` and `‖N‖²`.
* `TauCeti.IsStronglyOrthogonal.setIntegral_inner_sub_sub_eq_zero`,
  `TauCeti.IsStronglyOrthogonal.setIntegral_norm_add_sub_add_sq`: the increments between `i` and `j`
  of strongly orthogonal martingales are orthogonal on every event known at time `i`, and their
  second moments add up there. The martingales are in `Lᵖ` and `L^q` at time `j`, with Hölder
  conjugate exponents, respectively in `L²`.
* `MeasureTheory.Martingale.isStronglyOrthogonal_stoppedProcess_sub_of_countable_range`: for
  martingales `M` in `Lᵖ` and `N` in `L^q` with Hölder conjugate exponents, for instance
  square-integrable martingales, the stopped martingale `M^τ` is strongly orthogonal to the part
  `N - N^τ` of `N` after `τ`.
* `TauCeti.IsStronglyOrthogonal.stoppedProcess_stoppedProcess_of_countable_range`: strongly
  orthogonal martingales in `Lᵖ` and `L^q`, with Hölder conjugate exponents, remain strongly
  orthogonal when they are stopped, even at two different stopping times.
* `TauCeti.IsStronglyOrthogonal.stoppedProcess`: strongly orthogonal processes `M` and `N` remain
  strongly orthogonal when both are stopped at the same stopping time, which may have uncountably
  many values, if the stopped processes are strongly adapted, for instance if both processes are
  strongly progressive, and `⟪M, N⟫` has right-continuous paths, for instance if both processes do.
* `MeasureTheory.Martingale.isStronglyOrthogonal_stoppedProcess_sub` and
  `TauCeti.IsStronglyOrthogonal.stoppedProcess_stoppedProcess`: the statements above on `M^τ` and
  `N - N^τ`, and on stopping at two different times, for arbitrary stopping times and martingales
  with right-continuous paths whose stopped processes (`M^τ` and `N^τ`, respectively `M^τ` and
  `N^σ`) are strongly adapted, for instance strongly progressive martingales. For the first one, if
  the inner products `⟪M^τ, N - N^τ⟫` are integrable, then `M` need not be a martingale:
  `MeasureTheory.Martingale.isStronglyOrthogonal_stoppedProcess_sub_of_integrable_inner`.
* `TauCeti.IsStronglyOrthogonal.stoppedProcess_left_of_integrable_inner` and
  `TauCeti.IsStronglyOrthogonal.stoppedProcess_right_of_integrable_inner`: if only one of two
  strongly orthogonal processes is stopped, and the inner products of the stopped process with the
  other one are integrable, then the stopped process need not be a martingale, and no moment bounds
  are needed.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, Section 17.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter VI.

## Provenance

The definition of `IsStronglyOrthogonal`, the lemmas `IsStronglyOrthogonal.symm` and
`isStronglyOrthogonal_comm`, and the form of the stopping-time criterion are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/Orthogonality.lean` by Rémy Degenne. There the criterion is
stated for right-continuous square-integrable martingales and all bounded stopping times.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Basic

variable [Preorder ι] {ℱ : Filtration ι m} {M M' N N' : ι → Ω → E}

/-- Two processes `M` and `N` with values in a real inner product space are *strongly orthogonal*
if the real process `⟪M, N⟫` is a martingale. -/
def IsStronglyOrthogonal (M N : ι → Ω → E) (ℱ : Filtration ι m) (P : Measure Ω) : Prop :=
  Martingale (fun t ω ↦ ⟪M t ω, N t ω⟫) ℱ P

/-- Strong orthogonality of `M` and `N` means that `⟪M, N⟫` is a martingale. -/
theorem isStronglyOrthogonal_iff :
    IsStronglyOrthogonal M N ℱ P ↔ Martingale (fun t ω ↦ ⟪M t ω, N t ω⟫) ℱ P := Iff.rfl

namespace IsStronglyOrthogonal

/-- Strong orthogonality is symmetric. -/
@[symm]
theorem symm (h : IsStronglyOrthogonal M N ℱ P) : IsStronglyOrthogonal N M ℱ P := by
  simpa only [isStronglyOrthogonal_iff, real_inner_comm] using h

/-- Strong orthogonality is preserved by adapted modifications. -/
theorem congr (h : IsStronglyOrthogonal M N ℱ P) (hM' : StronglyAdapted ℱ M')
    (hN' : StronglyAdapted ℱ N') (hM : ∀ t, M t =ᵐ[P] M' t) (hN : ∀ t, N t =ᵐ[P] N' t) :
    IsStronglyOrthogonal M' N' ℱ P := by
  refine Martingale.congr h (fun t ↦ (hM' t).inner (hN' t)) fun t ↦ ?_
  filter_upwards [hM t, hN t] with ω h₁ h₂
  rw [h₁, h₂]

/-- The zero process is strongly orthogonal to every process. -/
@[simp]
theorem zero_left : IsStronglyOrthogonal 0 N ℱ P := by
  rw [isStronglyOrthogonal_iff]
  convert martingale_zero ℝ ℱ P using 1
  ext t ω
  exact inner_zero_left _

/-- Every process is strongly orthogonal to the zero process. -/
@[simp]
theorem zero_right : IsStronglyOrthogonal M 0 ℱ P := zero_left.symm

theorem add_left (h : IsStronglyOrthogonal M N ℱ P) (h' : IsStronglyOrthogonal M' N ℱ P) :
    IsStronglyOrthogonal (M + M') N ℱ P := by
  rw [isStronglyOrthogonal_iff]
  convert Martingale.add h h' using 1
  ext t ω
  exact inner_add_left _ _ _

theorem add_right (h : IsStronglyOrthogonal M N ℱ P) (h' : IsStronglyOrthogonal M N' ℱ P) :
    IsStronglyOrthogonal M (N + N') ℱ P :=
  (h.symm.add_left h'.symm).symm

theorem neg_left (h : IsStronglyOrthogonal M N ℱ P) : IsStronglyOrthogonal (-M) N ℱ P := by
  rw [isStronglyOrthogonal_iff]
  convert Martingale.neg h using 1
  ext t ω
  exact inner_neg_left _ _

theorem neg_right (h : IsStronglyOrthogonal M N ℱ P) : IsStronglyOrthogonal M (-N) ℱ P :=
  h.symm.neg_left.symm

theorem sub_left (h : IsStronglyOrthogonal M N ℱ P) (h' : IsStronglyOrthogonal M' N ℱ P) :
    IsStronglyOrthogonal (M - M') N ℱ P := by
  simpa only [sub_eq_add_neg] using h.add_left h'.neg_left

theorem sub_right (h : IsStronglyOrthogonal M N ℱ P) (h' : IsStronglyOrthogonal M N' ℱ P) :
    IsStronglyOrthogonal M (N - N') ℱ P :=
  (h.symm.sub_left h'.symm).symm

theorem const_smul_left (h : IsStronglyOrthogonal M N ℱ P) (c : ℝ) :
    IsStronglyOrthogonal (c • M) N ℱ P := by
  rw [isStronglyOrthogonal_iff]
  convert Martingale.smul c h using 1
  ext t ω
  exact real_inner_smul_left _ _ _

theorem const_smul_right (h : IsStronglyOrthogonal M N ℱ P) (c : ℝ) :
    IsStronglyOrthogonal M (c • N) ℱ P :=
  (h.symm.const_smul_left c).symm

end IsStronglyOrthogonal

/-- Strong orthogonality is symmetric. -/
theorem isStronglyOrthogonal_comm :
    IsStronglyOrthogonal M N ℱ P ↔ IsStronglyOrthogonal N M ℱ P :=
  ⟨.symm, .symm⟩

/-- **Strong orthogonality as additivity of the square**: if the squared norms of `M` and `N` are
compensated by `A` and `B`, that is, if `‖M‖² - A` and `‖N‖² - B` are martingales, then `M` and `N`
are strongly orthogonal if and only if `A + B` compensates `‖M + N‖²`. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_iff_martingale_norm_add_sq_sub_add
    {A B : ι → Ω → ℝ} (hA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) ℱ P)
    (hB : Martingale (fun t ω ↦ ‖N t ω‖ ^ 2 - B t ω) ℱ P) :
    IsStronglyOrthogonal M N ℱ P ↔
      Martingale (fun t ω ↦ ‖M t ω + N t ω‖ ^ 2 - (A t ω + B t ω)) ℱ P := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert (hA.add hB).add (Martingale.smul 2 h) using 1
    ext t ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_add_sq_real]
    ring
  · rw [isStronglyOrthogonal_iff]
    convert (h.sub (hA.add hB)).smul (2⁻¹ : ℝ) using 1
    ext t ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_add_sq_real]
    ring

/-- A random variable `ξ` known at all times, seen as a process which is constant in time, is
strongly orthogonal to every martingale `N` such that all `⟪ξ, N t⟫` are integrable. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_const_fun_left
    [CompleteSpace E] (hN : Martingale N ℱ P) {ξ : Ω → E} (hξ : ∀ t, StronglyMeasurable[ℱ t] ξ)
    (hint : ∀ t, Integrable (fun ω ↦ ⟪ξ ω, N t ω⟫) P) :
    IsStronglyOrthogonal (fun _ ↦ ξ) N ℱ P := by
  refine ⟨fun t ↦ (hξ t).inner (hN.stronglyAdapted t), fun {s t} hst ↦ ?_⟩
  simpa only [innerSL_real_apply_apply] using hN.condExp_bilin_left (innerSL ℝ) hst
    (hξ s).aestronglyMeasurable (by simpa only [innerSL_real_apply_apply] using hint t)

/-- Every martingale `M` is strongly orthogonal to a random variable `ξ` known at all times, seen as
a process which is constant in time, if all `⟪M t, ξ⟫` are integrable. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_const_fun_right
    [CompleteSpace E] (hM : Martingale M ℱ P) {ξ : Ω → E} (hξ : ∀ t, StronglyMeasurable[ℱ t] ξ)
    (hint : ∀ t, Integrable (fun ω ↦ ⟪M t ω, ξ ω⟫) P) :
    IsStronglyOrthogonal M (fun _ ↦ ξ) ℱ P :=
  (hM.isStronglyOrthogonal_const_fun_left hξ
    (by simpa only [real_inner_comm] using hint)).symm

/-- A constant vector is strongly orthogonal to every martingale. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_const_left [CompleteSpace E]
    (hN : Martingale N ℱ P) (c : E) : IsStronglyOrthogonal (fun _ _ ↦ c) N ℱ P :=
  hN.isStronglyOrthogonal_const_fun_left (fun _ ↦ stronglyMeasurable_const)
    fun t ↦ (hN.integrable t).const_inner c

/-- Every martingale is strongly orthogonal to a constant vector. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_const_right [CompleteSpace E]
    (hM : Martingale M ℱ P) (c : E) : IsStronglyOrthogonal M (fun _ _ ↦ c) ℱ P :=
  (hM.isStronglyOrthogonal_const_left c).symm

/-! ### Increments of strongly orthogonal martingales -/

section Increments

variable [CompleteSpace E] [SigmaFiniteFiltration P ℱ] {i j : ι}

/-- Let `M` and `N` be strongly orthogonal martingales, in `L^p` and `L^q` at time `j` for Hölder
conjugate exponents `p` and `q`. Their increments between `i` and `j` are orthogonal on every event
known at time `i`. -/
theorem IsStronglyOrthogonal.setIntegral_inner_sub_sub_eq_zero {p q : ℝ≥0∞} [p.HolderConjugate q]
    (h : IsStronglyOrthogonal M N ℱ P) (hM : Martingale M ℱ P) (hN : Martingale N ℱ P)
    (hij : i ≤ j) (hMj : MemLp (M j) p P) (hNj : MemLp (N j) q P) {A : Set Ω}
    (hA : MeasurableSet[ℱ i] A) : ∫ ω in A, ⟪M j ω - M i ω, N j ω - N i ω⟫ ∂P = 0 := by
  rw [isStronglyOrthogonal_iff] at h
  have h' := hM.integral_smul_bilin_sub_sub hN (innerSL ℝ) hij hMj hNj
    (g := A.indicator fun _ ↦ 1) (C := 1)
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
    (.of_forall fun ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp))
  simp only [integral_indicator_one_smul (ℱ.le i A hA), innerSL_real_apply_apply] at h'
  rw [h', integral_sub (h.integrable j).integrableOn (h.integrable i).integrableOn, sub_eq_zero]
  exact (h.setIntegral_eq hij hA).symm

/-- **The second moments of the increments add up.** Let `M` and `N` be strongly orthogonal
martingales, square integrable at time `j`. For `i ≤ j` and an event `A` known at time `i`, the
second moment on `A` of the increment of `M + N` between `i` and `j` is the sum of those of the
increments of `M` and `N`. -/
theorem IsStronglyOrthogonal.setIntegral_norm_add_sub_add_sq (h : IsStronglyOrthogonal M N ℱ P)
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) (hij : i ≤ j) (hMj : MemLp (M j) 2 P)
    (hNj : MemLp (N j) 2 P) {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
    ∫ ω in A, ‖(M j ω + N j ω) - (M i ω + N i ω)‖ ^ 2 ∂P =
      ∫ ω in A, ‖M j ω - M i ω‖ ^ 2 ∂P + ∫ ω in A, ‖N j ω - N i ω‖ ^ 2 ∂P := by
  have hMi : MemLp (fun ω ↦ M j ω - M i ω) 2 P := hMj.sub (hM.memLp_of_le hij one_le_two hMj)
  have hNi : MemLp (fun ω ↦ N j ω - N i ω) 2 P := hNj.sub (hN.memLp_of_le hij one_le_two hNj)
  have hint : Integrable (fun ω ↦ 2 * ⟪M j ω - M i ω, N j ω - N i ω⟫) P :=
    (hMi.integrable_inner hNi).const_mul 2
  simp only [add_sub_add_comm, norm_add_sq_real]
  rw [integral_add (hMi.norm.integrable_sq.fun_add hint).integrableOn
      hNi.norm.integrable_sq.integrableOn,
    integral_add hMi.norm.integrable_sq.integrableOn hint.integrableOn]
  simp [integral_const_mul, h.setIntegral_inner_sub_sub_eq_zero hM hN hij hMj hNj hA]

end Increments

end Basic

/-! ### Predictable compensators -/

/-- **The predictable compensator of `‖M + N‖²` is the sum of those of `‖M‖²` and `‖N‖²`** if `M`
and `N` are strongly orthogonal and square integrable at each time. Here `A`, `B` and `C` are
predictable processes with nondecreasing right-continuous paths such that `‖M‖² - A`, `‖N‖² - B` and
`‖M + N‖² - C` are martingales. If `C` and `A + B` have the same initial value almost surely, then
they are indistinguishable. In terms of predictable quadratic variations, this is
`⟨M + N⟩ = ⟨M⟩ + ⟨N⟩`. -/
theorem IsStronglyOrthogonal.indist_add_of_martingale_norm_sq_sub [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration P ℱ] {M N : ι → Ω → E}
    (h : IsStronglyOrthogonal M N ℱ P) (hM : ∀ t, MemLp (M t) 2 P) (hN : ∀ t, MemLp (N t) 2 P)
    {A B C : ι → Ω → ℝ} (hA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) ℱ P)
    (hB : Martingale (fun t ω ↦ ‖N t ω‖ ^ 2 - B t ω) ℱ P)
    (hC : Martingale (fun t ω ↦ ‖M t ω + N t ω‖ ^ 2 - C t ω) ℱ P)
    (hA_pred : IsStronglyPredictable ℱ A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB_pred : IsStronglyPredictable ℱ B) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hC_pred : IsStronglyPredictable ℱ C) (hC_mono : ∀ ω, Monotone (C · ω))
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (h_bot : C ⊥ =ᵐ[P] A ⊥ + B ⊥) :
    C ≡ᵐ[P] A + B :=
  (doob_meyer_unique_of_integrable (S := fun t ω ↦ ‖M t ω + N t ω‖ ^ 2)
    (fun t ↦ ((hM t).add (hN t)).norm.integrable_sq) (by ext; simp) (by ext; simp) hC
    ((hA.isStronglyOrthogonal_iff_martingale_norm_add_sq_sub_add hB).1 h) hC_pred hC_mono hC_rc
    (hA_pred.add hB_pred) (fun ω ↦ (hA_mono ω).add (hB_mono ω))
    (fun ω t ↦ (hA_rc ω t).add (hB_rc ω t)) h_bot).1

end TauCeti

namespace MeasureTheory

open TauCeti

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nonempty ι] {M N : ι → Ω → E}

namespace StronglyAdapted

open scoped Classical in
/-- **Two-valued stopping times detect strong orthogonality**: let `M` and `N` be strongly adapted
processes with integrable inner products `⟪M t, N t⟫`. If `E⟪M_τ, N_τ⟫` is the same constant for all
stopping times `τ` equal to `s` on an event `A` known at time `s` and to `t ≥ s` off `A`, then `M`
and `N` are strongly orthogonal. -/
theorem isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_piecewise [Preorder ι]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration P ℱ] (hM : StronglyAdapted ℱ M)
    (hN : StronglyAdapted ℱ N) (hint : ∀ t, Integrable (fun ω ↦ ⟪M t ω, N t ω⟫) P) {c : ℝ}
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      ∫ ω, ⟪stoppedValue M (A.piecewise (fun _ ↦ (s : WithTop ι)) fun _ ↦ (t : WithTop ι)) ω,
        stoppedValue N (A.piecewise (fun _ ↦ (s : WithTop ι)) fun _ ↦ (t : WithTop ι)) ω⟫ ∂P = c) :
    IsStronglyOrthogonal M N ℱ P :=
  StronglyAdapted.martingale_of_forall_integral_stoppedValue_piecewise
    (fun t ↦ (hM t).inner (hN t)) hint (c := c) (by simpa only [stoppedValue_inner] using h)

/-- **Finite-range stopping times detect strong orthogonality**: let `M` and `N` be strongly adapted
processes with integrable inner products `⟪M t, N t⟫`. If `E⟪M_σ, N_σ⟫` is the same constant for all
bounded stopping times `σ` with finitely many values, then `M` and `N` are strongly orthogonal. -/
theorem isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_of_finite_range [Preorder ι]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration P ℱ] (hM : StronglyAdapted ℱ M)
    (hN : StronglyAdapted ℱ N) (hint : ∀ t, Integrable (fun ω ↦ ⟪M t ω, N t ω⟫) P) {c : ℝ}
    (h : ∀ (σ : Ω → WithTop ι) (t : ι), IsStoppingTime ℱ σ → (range σ).Finite → (∀ ω, σ ω ≤ t) →
      ∫ ω, ⟪stoppedValue M σ ω, stoppedValue N σ ω⟫ ∂P = c) :
    IsStronglyOrthogonal M N ℱ P := by
  classical
  refine hM.isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_piecewise hN hint
    fun s t hst A hA ↦ h _ t (isStoppingTime_piecewise_const hst hA) ?_
      (piecewise_le (fun _ _ ↦ WithTop.coe_le_coe.2 hst) (fun _ _ ↦ le_rfl))
  -- `σ` takes two values; `Set.piecewise` is by definition an `if` on membership in `A`
  exact finite_range_ite (p := (· ∈ A)) finite_range_const finite_range_const

/-- **Stopping-time criterion for strong orthogonality**: adapted processes `M` and `N` with
integrable inner products are strongly orthogonal if and only if `E⟪M_τ, N_τ⟫ = E⟪M_{t₀}, N_{t₀}⟫`
for every bounded stopping time `τ` with countably many values, where `t₀` is any fixed time, for
instance the first one. -/
theorem isStronglyOrthogonal_iff_forall_integral_inner_stoppedValue_of_countable_range
    [PartialOrder ι] [IsDirectedOrder ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration P ℱ]
    (hM : StronglyAdapted ℱ M) (hN : StronglyAdapted ℱ N)
    (hint : ∀ t, Integrable (fun ω ↦ ⟪M t ω, N t ω⟫) P) (t₀ : ι) :
    IsStronglyOrthogonal M N ℱ P ↔ ∀ τ : Ω → WithTop ι, IsStoppingTime ℱ τ →
      (range τ).Countable → (∃ T : ι, ∀ ω, τ ω ≤ T) →
      ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = ∫ ω, ⟪M t₀ ω, N t₀ ω⟫ ∂P := by
  simpa only [isStronglyOrthogonal_iff, stoppedValue_inner] using
    StronglyAdapted.martingale_iff_forall_integral_stoppedValue_of_countable_range
      (fun t ↦ (hM t).inner (hN t)) hint t₀

end StronglyAdapted

section StoppedProcess

variable [LinearOrder ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration P ℱ] {τ : Ω → WithTop ι}

/-- The two-valued stopping-time criterion for the strong orthogonality of `M^τ` and `N - N^τ`, in
terms of the values of `M` and `N` at the times `σ` and `min τ σ`. -/
private theorem isStronglyOrthogonal_stoppedProcess_sub_of_forall_integral_inner
    (hM : StronglyAdapted ℱ (stoppedProcess M τ)) (hN : StronglyAdapted ℱ (N - stoppedProcess N τ))
    (hint : ∀ t, Integrable
      (fun ω ↦ ⟪stoppedProcess M τ t ω, (N - stoppedProcess N τ) t ω⟫) P)
    (h : ∀ (σ : Ω → WithTop ι) (t : ι), IsStoppingTime ℱ σ → (range σ).Finite → (∀ ω, σ ω ≤ t) →
      ∫ ω, innerSL ℝ (stoppedValue M (fun ω ↦ min (τ ω) (σ ω)) ω)
        (stoppedValue N σ ω - stoppedValue N (fun ω ↦ min (τ ω) (σ ω)) ω) ∂P = 0) :
    IsStronglyOrthogonal (stoppedProcess M τ) (N - stoppedProcess N τ) ℱ P := by
  refine hM.isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_of_finite_range hN hint
    (c := 0) fun σ t hσ hfin hσt ↦ ?_
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans (h σ t hσ hfin hσt)
  have hσ_top : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσt ω)
  have hstop (X : ι → Ω → E) : stoppedValue (stoppedProcess X τ) σ ω =
      stoppedValue X (fun ω ↦ min (τ ω) (σ ω)) ω := by
    simp only [stoppedValue_stoppedProcess_apply hσ_top, min_comm]
  simp only [← hstop, stoppedValue_sub, Pi.sub_apply]
  exact (innerSL_real_apply_apply _ _).symm

/-- A process `M` stopped at `τ` is strongly orthogonal to the part `N - N^τ` of a martingale `N`
after `τ`, provided that the stopped process `M^τ` is strongly adapted, that the inner products
`⟪M^τ, N - N^τ⟫` are integrable, and that `τ` has countably many values. The process `M` need not be
a martingale. -/
theorem Martingale.isStronglyOrthogonal_stoppedProcess_sub_of_integrable_inner_of_countable_range
    [CompleteSpace E] (hN : Martingale N ℱ P) (hMτ : StronglyAdapted ℱ (stoppedProcess M τ))
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable)
    (hint : ∀ t, Integrable
      (fun ω ↦ ⟪stoppedProcess M τ t ω, (N - stoppedProcess N τ) t ω⟫) P) :
    IsStronglyOrthogonal (stoppedProcess M τ) (N - stoppedProcess N τ) ℱ P := by
  exact isStronglyOrthogonal_stoppedProcess_sub_of_forall_integral_inner hMτ
    (hN.stronglyAdapted.sub (hN.stronglyAdapted.stoppedProcess_of_countable_range hτ hc)) hint
    fun _ _ hσ hfin hσt ↦
      hN.integral_bilin_stoppedValue_sub_min_eq_zero_of_countable_range (innerSL ℝ) hτ hσ hc
        hfin.countable hσt
        ((hMτ.stronglyMeasurable_stoppedValue_min_of_stoppedProcess hτ hσ hfin.countable
          fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hσt ω)).mono
            ((hτ.min hσ).measurableSpace_mono hτ fun _ ↦ min_le_left _ _)).aestronglyMeasurable

end StoppedProcess

end MeasureTheory

namespace TauCeti

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section StoppingTime

variable [Nonempty ι] {M N : ι → Ω → E} {τ : Ω → WithTop ι}

/-- If `M` and `N` are strongly orthogonal, then `E⟪M_τ, N_τ⟫` at a bounded stopping time `τ` with
countably many values is `E⟪M_t, N_t⟫` for any fixed time `t`. -/
theorem IsStronglyOrthogonal.integral_inner_stoppedValue_eq_of_countable_range [PartialOrder ι]
    [IsDirectedOrder ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration P ℱ]
    (h : IsStronglyOrthogonal M N ℱ P) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι}
    (hT : ∀ ω, τ ω ≤ T) (t : ι) :
    ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = ∫ ω, ⟪M t ω, N t ω⟫ ∂P := by
  simpa only [stoppedValue_inner] using
    (isStronglyOrthogonal_iff.1 h).integral_stoppedValue_eq_of_countable_range hτ hc hT t

/-- Strong orthogonality is preserved by stopping both processes at the same stopping time with
countably many values. The processes need not be martingales or satisfy moment bounds. -/
theorem IsStronglyOrthogonal.stoppedProcess_of_countable_range [LinearOrder ι]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration P ℱ] (h : IsStronglyOrthogonal M N ℱ P)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    IsStronglyOrthogonal (stoppedProcess M τ) (stoppedProcess N τ) ℱ P := by
  simpa only [isStronglyOrthogonal_iff, stoppedProcess_inner] using
    (isStronglyOrthogonal_iff.1 h).stoppedProcess_of_countable_range hτ hc

/-- Strong orthogonality is preserved by stopping both processes at the same stopping time, if the
stopped processes are strongly adapted, `⟪M, N⟫` has almost surely right-continuous paths and the
measure is finite. The adaptedness holds if the processes are strongly progressive, and `⟪M, N⟫` has
right-continuous paths if both processes do. The processes need not be martingales or satisfy moment
bounds. -/
protected theorem IsStronglyOrthogonal.stoppedProcess [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [IsFiniteMeasure P] {ℱ : Filtration ι m}
    (h : IsStronglyOrthogonal M N ℱ P) (hMτ : StronglyAdapted ℱ (stoppedProcess M τ))
    (hNτ : StronglyAdapted ℱ (stoppedProcess N τ))
    (hMNc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ⟪M t ω, N t ω⟫) (hτ : IsStoppingTime ℱ τ) :
    IsStronglyOrthogonal (stoppedProcess M τ) (stoppedProcess N τ) ℱ P := by
  simpa only [isStronglyOrthogonal_iff, stoppedProcess_inner] using
    (isStronglyOrthogonal_iff.1 h).stoppedProcess_of_stronglyAdapted_stoppedProcess
      (by rw [stoppedProcess_inner]; exact fun t ↦ (hMτ t).inner (hNτ t)) hMNc hτ

end StoppingTime

section HolderConjugate

variable [Nonempty ι] [LinearOrder ι] [CompleteSpace E] {ℱ : Filtration ι m}
  [SigmaFiniteFiltration P ℱ]
  {p q : ℝ≥0∞} [p.HolderConjugate q] {M N : ι → Ω → E} {τ σ : Ω → WithTop ι}

/-- **A stopped martingale is strongly orthogonal to what happens after the stopping time**: for
martingales `M` in `Lᵖ` and `N` in `L^q`, with Hölder conjugate exponents `p` and `q`, and a
stopping time `τ` with countably many values, `M^τ` and `N - N^τ` are strongly orthogonal. For
`p = q = 2` these are square-integrable martingales. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_stoppedProcess_sub_of_countable_range
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) (hMp : ∀ t, MemLp (M t) p P)
    (hNq : ∀ t, MemLp (N t) q P) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    IsStronglyOrthogonal (stoppedProcess M τ) (N - stoppedProcess N τ) ℱ P :=
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  hN.isStronglyOrthogonal_stoppedProcess_sub_of_integrable_inner_of_countable_range
    (hM.stronglyAdapted.stoppedProcess_of_countable_range hτ hc) hτ hc fun t ↦
      MemLp.integrable_inner_of_holderConjugate
      (hM.memLp_stoppedProcess_of_countable_range hτ hc hp (hMp t))
      ((hNq t).sub (hN.memLp_stoppedProcess_of_countable_range hτ hc hq (hNq t)))

namespace IsStronglyOrthogonal

/-- If the martingales `M` in `Lᵖ` and `N` in `L^q`, with Hölder conjugate exponents, are strongly
orthogonal, then so are `M^τ` and `N`, for a stopping time `τ` with countably many values. -/
theorem stoppedProcess_left_of_countable_range (h : IsStronglyOrthogonal M N ℱ P)
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) (hMp : ∀ t, MemLp (M t) p P)
    (hNq : ∀ t, MemLp (N t) q P) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    IsStronglyOrthogonal (stoppedProcess M τ) N ℱ P := by
  simpa only [add_sub_cancel] using (h.stoppedProcess_of_countable_range hτ hc).add_right
    (hM.isStronglyOrthogonal_stoppedProcess_sub_of_countable_range hN hMp hNq hτ hc)

/-- If the martingales `M` in `Lᵖ` and `N` in `L^q`, with Hölder conjugate exponents, are strongly
orthogonal, then so are `M` and `N^τ`, for a stopping time `τ` with countably many values. -/
theorem stoppedProcess_right_of_countable_range (h : IsStronglyOrthogonal M N ℱ P)
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) (hMp : ∀ t, MemLp (M t) p P)
    (hNq : ∀ t, MemLp (N t) q P) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    IsStronglyOrthogonal M (stoppedProcess N τ) ℱ P :=
  (h.symm.stoppedProcess_left_of_countable_range hN hM hNq hMp hτ hc).symm

/-- If the martingales `M` in `Lᵖ` and `N` in `L^q`, with Hölder conjugate exponents, are strongly
orthogonal, then so are `M^τ` and `N^σ`, for any two stopping times `τ` and `σ` with countably many
values. -/
theorem stoppedProcess_stoppedProcess_of_countable_range (h : IsStronglyOrthogonal M N ℱ P)
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) (hMp : ∀ t, MemLp (M t) p P)
    (hNq : ∀ t, MemLp (N t) q P) (hτ : IsStoppingTime ℱ τ) (hcτ : (range τ).Countable)
    (hσ : IsStoppingTime ℱ σ) (hcσ : (range σ).Countable) :
    IsStronglyOrthogonal (stoppedProcess M τ) (stoppedProcess N σ) ℱ P :=
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  (h.stoppedProcess_left_of_countable_range hM hN hMp hNq hτ hcτ)
    |>.stoppedProcess_right_of_countable_range (hM.stoppedProcess_of_countable_range hτ hcτ) hN
      (fun t ↦ hM.memLp_stoppedProcess_of_countable_range hτ hcτ hp (hMp t)) hNq hσ hcσ

end IsStronglyOrthogonal

end HolderConjugate

/-! ### Right-continuous martingales stopped at arbitrary stopping times -/

section RightContinuous

variable [Nonempty ι] [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompleteSpace E] [IsFiniteMeasure P] {ℱ : Filtration ι m}
  {p q : ℝ≥0∞} [p.HolderConjugate q] {M N : ι → Ω → E} {τ σ : Ω → WithTop ι}

/-- Stopping a martingale with almost surely right-continuous paths keeps its value at time `t` in
`Lᵖ`, for `1 ≤ p`. -/
private theorem memLp_stoppedProcess_of_isRightContinuous (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) (hp : 1 ≤ p) {t : ι}
    (hMp : MemLp (M t) p P) : MemLp (stoppedProcess M τ t) p P :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2
    ((hM.eLpNorm_stoppedProcess_le hMc hτ hp t).trans_lt hMp.eLpNorm_lt_top)

/-- A process `M` stopped at `τ` is strongly orthogonal to the part `N - N^τ` after `τ` of a
martingale `N` with almost surely right-continuous paths, provided that the stopped processes `M^τ`
and `N^τ` are strongly adapted and that the inner products `⟪M^τ, N - N^τ⟫` are integrable. The
adaptedness holds if `M` and `N` are strongly progressive. The process `M` need not be a martingale,
and its paths need not be right-continuous. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_stoppedProcess_sub_of_integrable_inner
    (hN : Martingale N ℱ P) (hNc : ∀ᵐ ω ∂P, IsRightContinuous (N · ω))
    (hMτ : StronglyAdapted ℱ (stoppedProcess M τ)) (hNτ : StronglyAdapted ℱ (stoppedProcess N τ))
    (hτ : IsStoppingTime ℱ τ)
    (hint : ∀ t, Integrable
      (fun ω ↦ ⟪stoppedProcess M τ t ω, (N - stoppedProcess N τ) t ω⟫) P) :
    IsStronglyOrthogonal (stoppedProcess M τ) (N - stoppedProcess N τ) ℱ P :=
  isStronglyOrthogonal_stoppedProcess_sub_of_forall_integral_inner hMτ
    (hN.stronglyAdapted.sub hNτ) hint fun _ _ hσ hfin hσt ↦
      hN.integral_bilin_stoppedValue_sub_min_eq_zero (innerSL ℝ) hNc hτ hσ (.of_forall hσt)
        ((hMτ.stronglyMeasurable_stoppedValue_min_of_stoppedProcess hτ hσ hfin.countable
          fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hσt ω)).mono
            ((hτ.min hσ).measurableSpace_mono hτ fun _ ↦ min_le_left _ _)).aestronglyMeasurable

/-- **A stopped martingale is strongly orthogonal to what happens after the stopping time**: let `M`
and `N` be martingales with almost surely right-continuous paths, in `Lᵖ` and `L^q` at each time,
with Hölder conjugate exponents `p` and `q`. If the stopped processes `M^τ` and `N^τ` are strongly
adapted, for instance if `M` and `N` are strongly progressive, then `M^τ` and `N - N^τ` are strongly
orthogonal. For `p = q = 2` these are martingales which are square integrable at each time; no bound
uniform in time is needed. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_stoppedProcess_sub
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P)
    (hMτ : StronglyAdapted ℱ (stoppedProcess M τ)) (hNτ : StronglyAdapted ℱ (stoppedProcess N τ))
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hNc : ∀ᵐ ω ∂P, IsRightContinuous (N · ω))
    (hMp : ∀ t, MemLp (M t) p P) (hNq : ∀ t, MemLp (N t) q P) (hτ : IsStoppingTime ℱ τ) :
    IsStronglyOrthogonal (stoppedProcess M τ) (N - stoppedProcess N τ) ℱ P := by
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  exact hN.isStronglyOrthogonal_stoppedProcess_sub_of_integrable_inner hNc hMτ hNτ hτ
    fun t ↦ MemLp.integrable_inner_of_holderConjugate
      (memLp_stoppedProcess_of_isRightContinuous hM hMc hτ hp (hMp t))
      ((hNq t).sub (memLp_stoppedProcess_of_isRightContinuous hN hNc hτ hq (hNq t)))

namespace IsStronglyOrthogonal

/-- Let `M` and `N` be strongly orthogonal, with `N` a martingale, and let `N` and `⟪M, N⟫` have
almost surely right-continuous paths. If the stopped process `M^τ` is strongly adapted and the inner
products `⟪M^τ, N⟫` are integrable, then `M^τ` and `N` are strongly orthogonal. The process `M` need
not be a martingale, and no moment bounds are needed. -/
theorem stoppedProcess_left_of_integrable_inner (h : IsStronglyOrthogonal M N ℱ P)
    (hN : Martingale N ℱ P) (hMτ : StronglyAdapted ℱ (stoppedProcess M τ))
    (hNc : ∀ᵐ ω ∂P, IsRightContinuous (N · ω))
    (hMNc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ⟪M t ω, N t ω⟫) (hτ : IsStoppingTime ℱ τ)
    (hint : ∀ t, Integrable (fun ω ↦ ⟪stoppedProcess M τ t ω, N t ω⟫) P) :
    IsStronglyOrthogonal (stoppedProcess M τ) N ℱ P := by
  refine hMτ.isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_of_finite_range
    hN.stronglyAdapted hint
    (c := ∫ ω, ⟪M (Classical.arbitrary ι) ω, N (Classical.arbitrary ι) ω⟫ ∂P)
    fun σ t hσ hfin hσt ↦ ?_
  have hρ := hτ.min hσ
  have hρt (ω : Ω) : min (τ ω) (σ ω) ≤ t := (min_le_right _ _).trans (hσt ω)
  have hσ_top (ω : Ω) : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσt ω)
  have hpair (ω : Ω) : ⟪stoppedValue (stoppedProcess M τ) σ ω, stoppedValue N σ ω⟫ =
      ⟪stoppedValue M (fun ω ↦ min (τ ω) (σ ω)) ω, stoppedValue N σ ω⟫ := by
    simp only [stoppedValue_stoppedProcess_apply (hσ_top ω), min_comm]
  -- the pairing at time `σ` is integrable since `σ` has finitely many values
  have hσint : Integrable
      (fun ω ↦ ⟪stoppedValue (stoppedProcess M τ) σ ω, stoppedValue N σ ω⟫) P := by
    simp only [← stoppedValue_inner]
    refine integrable_stoppedValue_of_mem_finset hσ hint
      (s := (hfin.preimage WithTop.coe_injective.injOn).toFinset) fun ω ↦ ?_
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (hσ_top ω)
    exact ⟨i, by simp [hi], hi⟩
  -- the pairing at time `τ ∧ σ` is given by optional sampling of the martingale `⟪M, N⟫`
  have hMN := isStronglyOrthogonal_iff.1 h
  have hρint : Integrable (fun ω ↦ ⟪stoppedValue M (fun ω ↦ min (τ ω) (σ ω)) ω,
      stoppedValue N (fun ω ↦ min (τ ω) (σ ω)) ω⟫) P := by
    simpa only [stoppedValue_inner] using hMN.integrable_stoppedValue hMNc hρ hρt
  have h1 := hMN.setIntegral_stoppedValue_eq hMNc hρ hρt .univ
  simp only [setIntegral_univ, stoppedValue_inner] at h1
  have h2 := h.integral_inner_stoppedValue_eq_of_countable_range (isStoppingTime_const ℱ t)
    ((countable_singleton _).mono range_const_subset) (fun _ ↦ le_rfl) (Classical.arbitrary ι)
  simp only [stoppedValue_const] at h2
  -- split `N_σ` into `N_{τ ∧ σ}` and the increment after `τ`, whose pairing with `M_{τ ∧ σ}` has
  -- integral zero
  have h0 := hN.integral_bilin_stoppedValue_sub_min_eq_zero (innerSL ℝ) hNc hτ hσ (.of_forall hσt)
    ((hMτ.stronglyMeasurable_stoppedValue_min_of_stoppedProcess hτ hσ hfin.countable
      hσ_top).mono (hρ.measurableSpace_mono hτ fun _ ↦ min_le_left _ _)).aestronglyMeasurable
  simp only [innerSL_real_apply_apply] at h0
  have hdiff : Integrable (fun ω ↦ ⟪stoppedValue M (fun ω ↦ min (τ ω) (σ ω)) ω,
      stoppedValue N σ ω - stoppedValue N (fun ω ↦ min (τ ω) (σ ω)) ω⟫) P :=
    (hσint.sub hρint).congr
      (.of_forall fun ω ↦ by simp only [Pi.sub_apply, hpair, inner_sub_right])
  rw [← h2]
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans
    ((integral_add hρint hdiff).trans (by rw [h0, add_zero, h1]))
  simp only [hpair, ← inner_add_right, add_sub_cancel]

/-- Let `M` and `N` be strongly orthogonal, with `M` a martingale, and let `M` and `⟪M, N⟫` have
almost surely right-continuous paths. If the stopped process `N^τ` is strongly adapted and the inner
products `⟪M, N^τ⟫` are integrable, then `M` and `N^τ` are strongly orthogonal. The process `N` need
not be a martingale, and no moment bounds are needed. -/
theorem stoppedProcess_right_of_integrable_inner (h : IsStronglyOrthogonal M N ℱ P)
    (hM : Martingale M ℱ P) (hNτ : StronglyAdapted ℱ (stoppedProcess N τ))
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hMNc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ ⟪M t ω, N t ω⟫) (hτ : IsStoppingTime ℱ τ)
    (hint : ∀ t, Integrable (fun ω ↦ ⟪M t ω, stoppedProcess N τ t ω⟫) P) :
    IsStronglyOrthogonal M (stoppedProcess N τ) ℱ P :=
  (h.symm.stoppedProcess_left_of_integrable_inner hM hNτ hMc
    (by simpa only [real_inner_comm] using hMNc) hτ
    (by simpa only [real_inner_comm] using hint)).symm

/-- Let the martingales `M` in `Lᵖ` and `N` in `L^q`, with Hölder conjugate exponents and almost
surely right-continuous paths, be strongly orthogonal. If the stopped process `M^τ` is strongly
adapted, for instance if `M` is strongly progressive, then `M^τ` and `N` are strongly
orthogonal. -/
theorem stoppedProcess_left (h : IsStronglyOrthogonal M N ℱ P) (hM : Martingale M ℱ P)
    (hN : Martingale N ℱ P) (hMτ : StronglyAdapted ℱ (stoppedProcess M τ))
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hNc : ∀ᵐ ω ∂P, IsRightContinuous (N · ω))
    (hMp : ∀ t, MemLp (M t) p P) (hNq : ∀ t, MemLp (N t) q P) (hτ : IsStoppingTime ℱ τ) :
    IsStronglyOrthogonal (stoppedProcess M τ) N ℱ P :=
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  h.stoppedProcess_left_of_integrable_inner hN hMτ hNc
    (by filter_upwards [hMc, hNc] with ω h₁ h₂ u using (h₁ u).inner (h₂ u)) hτ
    fun t ↦ MemLp.integrable_inner_of_holderConjugate
      (memLp_stoppedProcess_of_isRightContinuous hM hMc hτ hp (hMp t)) (hNq t)

/-- Let the martingales `M` in `Lᵖ` and `N` in `L^q`, with Hölder conjugate exponents and almost
surely right-continuous paths, be strongly orthogonal. If the stopped process `N^τ` is strongly
adapted, for instance if `N` is strongly progressive, then `M` and `N^τ` are strongly
orthogonal. -/
theorem stoppedProcess_right (h : IsStronglyOrthogonal M N ℱ P) (hM : Martingale M ℱ P)
    (hN : Martingale N ℱ P) (hNτ : StronglyAdapted ℱ (stoppedProcess N τ))
    (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (hNc : ∀ᵐ ω ∂P, IsRightContinuous (N · ω))
    (hMp : ∀ t, MemLp (M t) p P) (hNq : ∀ t, MemLp (N t) q P) (hτ : IsStoppingTime ℱ τ) :
    IsStronglyOrthogonal M (stoppedProcess N τ) ℱ P :=
  (h.symm.stoppedProcess_left hN hM hNτ hNc hMc hNq hMp hτ).symm

/-- Let the martingales `M` in `Lᵖ` and `N` in `L^q`, with Hölder conjugate exponents and almost
surely right-continuous paths, be strongly orthogonal, and let `τ` and `σ` be any two stopping
times. If the stopped processes `M^τ` and `N^σ` are strongly adapted, for instance if `M` and `N`
are strongly progressive, then `M^τ` and `N^σ` are strongly orthogonal. -/
theorem stoppedProcess_stoppedProcess (h : IsStronglyOrthogonal M N ℱ P) (hM : Martingale M ℱ P)
    (hN : Martingale N ℱ P) (hMτ : StronglyAdapted ℱ (stoppedProcess M τ))
    (hNσ : StronglyAdapted ℱ (stoppedProcess N σ)) (hMc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω))
    (hNc : ∀ᵐ ω ∂P, IsRightContinuous (N · ω)) (hMp : ∀ t, MemLp (M t) p P)
    (hNq : ∀ t, MemLp (N t) q P) (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) :
    IsStronglyOrthogonal (stoppedProcess M τ) (stoppedProcess N σ) ℱ P :=
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  (h.stoppedProcess_left hM hN hMτ hMc hNc hMp hNq hτ).stoppedProcess_right
    (hM.stoppedProcess_of_stronglyAdapted_stoppedProcess hMτ hMc hτ) hN hNσ
    (hMc.mono fun _ h ↦ h.stoppedProcess) hNc
    (fun t ↦ memLp_stoppedProcess_of_isRightContinuous hM hMc hτ hp (hMp t)) hNq hσ

end IsStronglyOrthogonal

end RightContinuous

end TauCeti
