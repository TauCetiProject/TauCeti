/-
Copyright (c) 2026 Rémy Degenne, The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Probability.Martingale.CountableStopping
public import TauCeti.Probability.Martingale.ExpectedStoppedValue
import TauCeti.MeasureTheory.Function.Holder

/-!
# Strongly orthogonal martingales

Two processes `M` and `N` with values in a real inner product space are *strongly orthogonal* if
the real process `⟪M, N⟫` is a martingale. For square-integrable martingales this is much stronger
than orthogonality of the terminal values, `E⟪M_∞, N_∞⟫ = 0`: it is a property of the pair at all
stopping times, and it is what makes `‖M‖²` additive up to martingales, hence the predictable
quadratic variation additive.

Neither notion implies the other. A constant vector `c ≠ 0`, seen as a martingale, is strongly
orthogonal to itself although `E⟪c, c⟫ ≠ 0`. Conversely, for independent centered real variables
`ξ₁`, `ξ₂` of variance `1`, the martingales with successive values `0, ξ₁, ξ₁ + ξ₂` and
`0, ξ₁, ξ₁ - ξ₂` have orthogonal terminal values, but the expected value of their product is `1` at
time `1`. What strong orthogonality does say is that `E⟪M_τ, N_τ⟫` does not depend on the stopping
time `τ`, and this characterizes it.

The time set is a general linear order, and stopping times have countably many values, so that
neither regularity of the paths nor completeness or right-continuity of the filtration is needed.
If the time set is countable, this covers all stopping times.

## Main definitions

* `TauCeti.IsStronglyOrthogonal M N ℱ P`: the process `⟪M, N⟫` is a martingale.

## Main statements

* `TauCeti.isStronglyOrthogonal_iff_forall_integral_inner_stoppedValue_of_countable_range`: `M` and
  `N` are strongly orthogonal if and only if `E⟪M_τ, N_τ⟫ = E⟪M_{t₀}, N_{t₀}⟫` for all bounded
  stopping times `τ` with countably many values. Stopping times with two values suffice
  (`TauCeti.isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_piecewise`).
* `TauCeti.isStronglyOrthogonal_iff_martingale_norm_add_sq_sub_add`: if `‖M‖² - A` and `‖N‖² - B`
  are martingales, then `M` and `N` are strongly orthogonal if and only if `‖M + N‖² - (A + B)` is a
  martingale.
* `MeasureTheory.Martingale.isStronglyOrthogonal_stoppedProcess_sub_of_countable_range`: for
  square-integrable martingales `M` and `N`, the stopped martingale `M^τ` is strongly orthogonal to
  the part `N - N^τ` of `N` after `τ`.
* `TauCeti.IsStronglyOrthogonal.stoppedProcess_stoppedProcess_of_countable_range`: strongly
  orthogonal square-integrable martingales remain strongly orthogonal when they are stopped, even at
  two different stopping times.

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

open MeasureTheory Set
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
theorem isStronglyOrthogonal_iff_martingale_norm_add_sq_sub_add {A B : ι → Ω → ℝ}
    (hA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) ℱ P)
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
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_of_forall_stronglyMeasurable
    [CompleteSpace E] (hN : Martingale N ℱ P) {ξ : Ω → E} (hξ : ∀ t, StronglyMeasurable[ℱ t] ξ)
    (hint : ∀ t, Integrable (fun ω ↦ ⟪ξ ω, N t ω⟫) P) :
    IsStronglyOrthogonal (fun _ ↦ ξ) N ℱ P := by
  refine ⟨fun t ↦ (hξ t).inner (hN.stronglyAdapted t), fun {s t} hst ↦ ?_⟩
  filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hξ s) (hint t)
    (hN.integrable t), hN.condExp_ae_eq hst] with ω h₁ h₂
  exact h₁.trans (by rw [h₂, innerSL_apply_apply])

/-- A constant vector is strongly orthogonal to every martingale. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_const_left [CompleteSpace E]
    (hN : Martingale N ℱ P) (c : E) : IsStronglyOrthogonal (fun _ _ ↦ c) N ℱ P :=
  hN.isStronglyOrthogonal_of_forall_stronglyMeasurable (fun _ ↦ stronglyMeasurable_const)
    fun t ↦ (hN.integrable t).const_inner c

end Basic

section StoppingTimeCriterion

variable [Nonempty ι] {M N : ι → Ω → E} {τ : Ω → WithTop ι}

open scoped Classical in
/-- **Two-valued stopping times detect strong orthogonality**: if `E⟪M_τ, N_τ⟫` is the same constant
for all stopping times `τ` equal to `s` on an event `A` known at time `s` and to `t ≥ s` off `A`,
then `M` and `N` are strongly orthogonal. -/
theorem isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_piecewise [Preorder ι]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration P ℱ] (hM : StronglyAdapted ℱ M)
    (hN : StronglyAdapted ℱ N) (hint : ∀ t, Integrable (fun ω ↦ ⟪M t ω, N t ω⟫) P) {c : ℝ}
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
      ∫ ω, ⟪stoppedValue M (A.piecewise (fun _ ↦ (s : WithTop ι)) fun _ ↦ (t : WithTop ι)) ω,
        stoppedValue N (A.piecewise (fun _ ↦ (s : WithTop ι)) fun _ ↦ (t : WithTop ι)) ω⟫ ∂P = c) :
    IsStronglyOrthogonal M N ℱ P :=
  StronglyAdapted.martingale_of_forall_integral_stoppedValue_piecewise
    (fun t ↦ (hM t).inner (hN t)) hint h

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [IsFiniteMeasure P]
  {ℱ : Filtration ι m}

section FirstCountable

variable [FirstCountableTopology ι]

/-- If `M` and `N` are strongly orthogonal, then `E⟪M_τ, N_τ⟫` at a bounded stopping time `τ` with
countably many values is `E⟪M_t, N_t⟫` for any fixed time `t`. -/
theorem IsStronglyOrthogonal.integral_inner_stoppedValue_of_countable_range
    (h : IsStronglyOrthogonal M N ℱ P) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) {T : ι}
    (hT : ∀ ω, τ ω ≤ T) (t : ι) :
    ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = ∫ ω, ⟪M t ω, N t ω⟫ ∂P :=
  Martingale.integral_stoppedValue_eq_of_countable_range h hτ hc hT t

/-- **Stopping-time criterion for strong orthogonality**: adapted processes `M` and `N` with
integrable inner products are strongly orthogonal if and only if `E⟪M_τ, N_τ⟫ = E⟪M_{t₀}, N_{t₀}⟫`
for every bounded stopping time `τ` with countably many values, where `t₀` is any fixed time, for
instance the first one. -/
theorem isStronglyOrthogonal_iff_forall_integral_inner_stoppedValue_of_countable_range
    (hM : StronglyAdapted ℱ M) (hN : StronglyAdapted ℱ N)
    (hint : ∀ t, Integrable (fun ω ↦ ⟪M t ω, N t ω⟫) P) (t₀ : ι) :
    IsStronglyOrthogonal M N ℱ P ↔ ∀ τ : Ω → WithTop ι, IsStoppingTime ℱ τ →
      (range τ).Countable → (∃ T : ι, ∀ ω, τ ω ≤ T) →
      ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = ∫ ω, ⟪M t₀ ω, N t₀ ω⟫ ∂P :=
  StronglyAdapted.martingale_iff_forall_integral_stoppedValue_of_countable_range
    (fun t ↦ (hM t).inner (hN t)) hint t₀

end FirstCountable

variable [SecondCountableTopology ι]

/-- Strong orthogonality is preserved by stopping both processes at the same stopping time with
countably many values. No square-integrability is needed. -/
theorem IsStronglyOrthogonal.stoppedProcess_of_countable_range (h : IsStronglyOrthogonal M N ℱ P)
    (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    IsStronglyOrthogonal (stoppedProcess M τ) (stoppedProcess N τ) ℱ P :=
  Martingale.stoppedProcess_of_countable_range h hτ hc

end StoppingTimeCriterion

section SquareIntegrable

variable [Nonempty ι] [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompleteSpace E] [IsFiniteMeasure P] {ℱ : Filtration ι m}
  {M N : ι → Ω → E} {τ σ : Ω → WithTop ι}

/-- A process `M` stopped at `τ` is strongly orthogonal to the part `N - N^τ` of a martingale `N`
after `τ`, provided that `M` is adapted, that the inner products `⟪M^τ, N - N^τ⟫` are integrable,
and that `τ` has countably many values. The process `M` need not be a martingale. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_stoppedProcess_sub_of_integrable_inner
    (hN : Martingale N ℱ P) (hM : StronglyAdapted ℱ M) (hτ : IsStoppingTime ℱ τ)
    (hc : (range τ).Countable)
    (hint : ∀ t, Integrable
      (fun ω ↦ ⟪stoppedProcess M τ t ω, (N - stoppedProcess N τ) t ω⟫) P) :
    IsStronglyOrthogonal (stoppedProcess M τ) (N - stoppedProcess N τ) ℱ P := by
  classical
  refine isStronglyOrthogonal_of_forall_integral_inner_stoppedValue_piecewise
    (hM.stoppedProcess_of_countable_range hτ hc)
    (hN.stronglyAdapted.sub (hN.stronglyAdapted.stoppedProcess_of_countable_range hτ hc)) hint
    (c := 0) fun s t hst A hA ↦ ?_
  set σ : Ω → WithTop ι := A.piecewise (fun _ ↦ (s : WithTop ι)) fun _ ↦ (t : WithTop ι) with hσ_def
  have hσ : IsStoppingTime ℱ σ := isStoppingTime_piecewise_const hst hA
  have hσt (ω : Ω) : σ ω ≤ t := by by_cases hω : ω ∈ A <;> simp [hσ_def, hω, hst]
  have hcσ : (range σ).Countable :=
    ((toFinite {(s : WithTop ι), (t : WithTop ι)}).subset (range_subset_iff.2 fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [hσ_def, hω])).countable
  have hmin := hc.range_comp₂ hcσ min
  -- the value of `M^τ` at `σ` is `M_{τ ∧ σ}`, which is known at time `τ`
  have hξ : StronglyMeasurable[hτ.measurableSpace] (stoppedValue M fun ω ↦ min (τ ω) (σ ω)) :=
    (hM.stronglyMeasurable_stoppedValue_of_countable_range (hτ.min hσ) hmin).mono
      ((hτ.min hσ).measurableSpace_mono hτ fun _ ↦ min_le_left _ _)
  rw [← hN.integral_bilin_stoppedValue_sub_min_eq_zero_of_countable_range (innerSL ℝ) hτ hσ hc hcσ
    hσt hξ.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hσ_top : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσt ω)
  have hstop (X : ι → Ω → E) : stoppedValue (stoppedProcess X τ) σ ω =
      stoppedValue X (fun ω ↦ min (τ ω) (σ ω)) ω := by
    simp only [stoppedValue_stoppedProcess_apply hσ_top, min_comm]
  simp only [← hstop]
  -- a stopped value is a pointwise evaluation, so it commutes with differences by definition
  rfl

/-- **A stopped martingale is strongly orthogonal to what happens after the stopping time**: for
square-integrable martingales `M` and `N` and a stopping time `τ` with countably many values, `M^τ`
and `N - N^τ` are strongly orthogonal. -/
theorem _root_.MeasureTheory.Martingale.isStronglyOrthogonal_stoppedProcess_sub_of_countable_range
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) (hM2 : ∀ t, MemLp (M t) 2 P)
    (hN2 : ∀ t, MemLp (N t) 2 P) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    IsStronglyOrthogonal (stoppedProcess M τ) (N - stoppedProcess N τ) ℱ P :=
  hN.isStronglyOrthogonal_stoppedProcess_sub_of_integrable_inner hM.stronglyAdapted hτ hc fun t ↦
    MemLp.integrable_inner_of_holderConjugate
      (hM.memLp_stoppedProcess_of_countable_range hτ hc one_le_two (hM2 t))
      ((hN2 t).sub (hN.memLp_stoppedProcess_of_countable_range hτ hc one_le_two (hN2 t)))

namespace IsStronglyOrthogonal

/-- If the square-integrable martingales `M` and `N` are strongly orthogonal, then so are `M^τ` and
`N`, for a stopping time `τ` with countably many values. -/
theorem stoppedProcess_left_of_countable_range (h : IsStronglyOrthogonal M N ℱ P)
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) (hM2 : ∀ t, MemLp (M t) 2 P)
    (hN2 : ∀ t, MemLp (N t) 2 P) (hτ : IsStoppingTime ℱ τ) (hc : (range τ).Countable) :
    IsStronglyOrthogonal (stoppedProcess M τ) N ℱ P := by
  simpa only [add_sub_cancel] using (h.stoppedProcess_of_countable_range hτ hc).add_right
    (hM.isStronglyOrthogonal_stoppedProcess_sub_of_countable_range hN hM2 hN2 hτ hc)

/-- If the square-integrable martingales `M` and `N` are strongly orthogonal, then so are `M^τ` and
`N^σ`, for any two stopping times `τ` and `σ` with countably many values. -/
theorem stoppedProcess_stoppedProcess_of_countable_range (h : IsStronglyOrthogonal M N ℱ P)
    (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) (hM2 : ∀ t, MemLp (M t) 2 P)
    (hN2 : ∀ t, MemLp (N t) 2 P) (hτ : IsStoppingTime ℱ τ) (hcτ : (range τ).Countable)
    (hσ : IsStoppingTime ℱ σ) (hcσ : (range σ).Countable) :
    IsStronglyOrthogonal (stoppedProcess M τ) (stoppedProcess N σ) ℱ P :=
  ((h.stoppedProcess_left_of_countable_range hM hN hM2 hN2 hτ hcτ).symm
    |>.stoppedProcess_left_of_countable_range hN (hM.stoppedProcess_of_countable_range hτ hcτ) hN2
      (fun t ↦ hM.memLp_stoppedProcess_of_countable_range hτ hcτ one_le_two (hM2 t)) hσ hcσ).symm

end IsStronglyOrthogonal

end SquareIntegrable

end TauCeti
