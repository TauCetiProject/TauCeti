/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Kernel.Invariance

/-!
# Metropolis–Hastings kernels on measurable spaces

Given a proposal kernel and an acceptance function, `Kernel.metropolisHastings` uses
`Kernel.withDensity` for accepted proposals and puts the remaining mass at the current state.
The result is Markov exactly when the accepted mass is at most one at each state. Reversibility
is equivalent to reversibility of the accepted part for any measure. On disjoint source and
destination sets the rejection part contributes no mass.

For measurable target density `p` and jointly measurable proposal density `q` against a common
s-finite reference measure `lam`, `TauCeti.densityMetropolisAcceptance p q` gives the acceptance
probability `min 1 (p y * q y x / (p x * q x y))`. Whenever `Q x = lam.withDensity (q x)` holds
`lam`-almost everywhere, `p` is `lam`-almost everywhere finite, and `(x, y) ↦ q x y` is
`lam.prod lam`-almost everywhere finite, `Q.metropolisHastings (densityMetropolisAcceptance p q)`
is reversible with respect to `lam.withDensity p`.

For a deterministic proposal `f` with acceptance weight `a`,
`TauCeti.deterministicMetropolisHastings f a` moves from `x` to `f x` with weight `a x` and stays
at `x` with weight `1 - a x` (giving a Markov kernel with acceptance probability `a x` when
`a x ≤ 1` everywhere). When `f` is a measurable involution, reversibility with respect to `π` is
equivalent to `f`-invariance of `π.withDensity a`. When `lam.map f = lam.withDensity j` for
measurable `j`, and `p` is measurable and `lam`-almost everywhere finite, the acceptance weight
`min 1 (p (f x) * j x / p x)` makes the kernel reversible with respect to `lam.withDensity p`; in
particular, for a differentiable involution on a finite-dimensional real normed space with an
additive Haar measure `μ` and measurable, `μ`-almost everywhere finite `p`,
`j x = ENNReal.ofReal |(fderiv ℝ f x).det|`.

## Main definitions

* `ProbabilityTheory.Kernel.metropolisHastings`: Metropolis–Hastings kernel of a proposal and
  acceptance function.
* `TauCeti.densityMetropolisAcceptance`: acceptance ratio for densities against a reference
  measure.
* `TauCeti.deterministicMetropolisHastings`: Metropolis–Hastings kernel for a deterministic
  proposal.

## Main results

* `ProbabilityTheory.Kernel.isMarkovKernel_metropolisHastings`: Markov property when the proposal
  is Markov and the acceptance weight is at most `1`.
* `ProbabilityTheory.Kernel.isReversible_metropolisHastings_iff`: detailed balance reduces to
  detailed balance of the accepted proposal kernel.
* `TauCeti.isReversible_metropolisHastings_densityMetropolisAcceptance`: detailed balance for
  reference-density Metropolis–Hastings.
* `TauCeti.isReversible_deterministicMetropolisHastings_iff`: detailed balance for an involutive
  proposal is equivalent to `f`-invariance of `π.withDensity a`.
* `TauCeti.isReversible_deterministicMetropolisHastings_of_map_eq_withDensity`: Jacobian form of
  detailed balance for an involutive proposal.
* `TauCeti.isReversible_deterministicMetropolisHastings_of_measurePreserving`: measure-preserving
  form of detailed balance for an involutive proposal.
* `TauCeti.isReversible_deterministicMetropolisHastings_of_differentiable`: differentiable
  Haar-measure Jacobian form of detailed balance.

## References

* L. Tierney, *A note on Metropolis-Hastings kernels for general state spaces*,
  Ann. Appl. Probab. 8 (1998), §§1–2, equations (1)–(3).
* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numer. 27 (2018), §5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

section MetropolisHastings

variable {X : Type*} [MeasurableSpace X]

/-- Accept a proposal from `Q` with weight `a x y`, and put the remaining mass at `x`.
The remaining mass is `1 - Q.withDensity a x univ`, using truncated subtraction. -/
noncomputable def metropolisHastings (Q : Kernel X X) [IsSFiniteKernel Q] (a : X → X → ℝ≥0∞) :
    Kernel X X :=
  Q.withDensity a + Kernel.id.withDensity (fun x _ ↦ 1 - Q.withDensity a x univ)

/-- The Metropolis–Hastings kernel is the sum of the accepted proposal kernel and the
identity kernel weighted by the remaining mass at each state. -/
theorem metropolisHastings_def (Q : Kernel X X) [IsSFiniteKernel Q] (a : X → X → ℝ≥0∞) :
    Q.metropolisHastings a =
      Q.withDensity a + Kernel.id.withDensity (fun x _ ↦ 1 - Q.withDensity a x univ) := (rfl)

/-- The law at `x` is the accepted proposal measure plus a Dirac mass weighted by the
rejection probability. -/
theorem metropolisHastings_apply (Q : Kernel X X) [IsSFiniteKernel Q]
    (a : X → X → ℝ≥0∞) (x : X) :
    Q.metropolisHastings a x =
      Q.withDensity a x + (1 - Q.withDensity a x univ) • Measure.dirac x := by
  have hr : Measurable (Function.uncurry fun y (_ : X) ↦ 1 - Q.withDensity a y univ) :=
    (measurable_const.sub ((Q.withDensity a).measurable_coe .univ)).comp measurable_fst
  rw [metropolisHastings, add_apply, Kernel.withDensity_apply _ hr, id_apply,
    dirac_withDensity' measurable_const]

/-- Changing jointly measurable acceptance weights on proposal-null sets leaves the
Metropolis–Hastings kernel unchanged. -/
theorem metropolisHastings_congr_ae (Q : Kernel X X) [IsSFiniteKernel Q]
    {a b : X → X → ℝ≥0∞} (ha : Measurable (Function.uncurry a))
    (hb : Measurable (Function.uncurry b)) (hab : ∀ x, a x =ᵐ[Q x] b x) :
    Q.metropolisHastings a = Q.metropolisHastings b := by
  simp only [metropolisHastings_def, withDensity_congr_ae Q ha hb hab]

/-- Away from the current state, only accepted proposals contribute to a transition. -/
@[simp]
theorem metropolisHastings_apply_of_not_mem (Q : Kernel X X) [IsSFiniteKernel Q]
    (a : X → X → ℝ≥0∞) (x : X) {B : Set X} (hB : MeasurableSet B) (hxB : x ∉ B) :
    Q.metropolisHastings a x B = Q.withDensity a x B := by
  simp [metropolisHastings_apply, Measure.dirac_apply' _ hB, hxB]

/-- For jointly measurable `a`, the mass of a measurable set is the accepted proposal
integral over that set, plus the rejection probability if the set contains `x`. -/
theorem metropolisHastings_apply_of_measurable (Q : Kernel X X) [IsSFiniteKernel Q]
    {a : X → X → ℝ≥0∞} (ha : Measurable (Function.uncurry a)) (x : X)
    {B : Set X} (hB : MeasurableSet B) :
    Q.metropolisHastings a x B = (∫⁻ y in B, a x y ∂Q x) +
      (1 - ∫⁻ y, a x y ∂Q x) * B.indicator 1 x := by
  simp [metropolisHastings_apply, Measure.dirac_apply' _ hB,
    Kernel.withDensity_apply' _ ha x B, Kernel.withDensity_apply' _ ha x univ]

/-- If `a` is not jointly measurable, the accepted part is zero and the kernel stays at
the current state. -/
@[simp]
theorem metropolisHastings_of_not_measurable (Q : Kernel X X) [IsSFiniteKernel Q]
    {a : X → X → ℝ≥0∞} (ha : ¬ Measurable (Function.uncurry a)) :
    Q.metropolisHastings a = Kernel.id := by
  simp [metropolisHastings, withDensity_of_not_measurable _ ha]

/-- If every proposal is rejected, the chain stays at the current state. -/
@[simp]
theorem metropolisHastings_zero (Q : Kernel X X) [IsSFiniteKernel Q] :
    Q.metropolisHastings 0 = Kernel.id := by
  simp [metropolisHastings]

/-- Accepting every proposal from a Markov kernel recovers that kernel. -/
@[simp]
theorem metropolisHastings_one (Q : Kernel X X) [IsMarkovKernel Q] :
    Q.metropolisHastings 1 = Q := by
  simp [metropolisHastings]

/-- The Metropolis–Hastings kernel is Markov exactly when the accepted part has mass at most
one at every state. -/
theorem isMarkovKernel_metropolisHastings_iff (Q : Kernel X X) [IsSFiniteKernel Q]
    (a : X → X → ℝ≥0∞) :
    IsMarkovKernel (Q.metropolisHastings a) ↔ ∀ x, Q.withDensity a x univ ≤ 1 := by
  have hmass (x : X) : Q.metropolisHastings a x univ =
      Q.withDensity a x univ + (1 - Q.withDensity a x univ) := by
    simp [metropolisHastings_apply]
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨fun x ↦ ⟨?_⟩⟩⟩
  · calc
      Q.withDensity a x univ ≤ Q.metropolisHastings a x univ := by
        rw [hmass]
        exact le_self_add
      _ = 1 := (h.isProbabilityMeasure x).measure_univ
  · rw [hmass, add_tsub_cancel_of_le (h x)]

/-- A Markov proposal and acceptance weights at most one give a Markov kernel. -/
theorem isMarkovKernel_metropolisHastings (Q : Kernel X X) [IsMarkovKernel Q] {a : X → X → ℝ≥0∞}
    (ha : ∀ x y, a x y ≤ 1) : IsMarkovKernel (Q.metropolisHastings a) := by
  rw [isMarkovKernel_metropolisHastings_iff]
  intro x
  by_cases hmeas : Measurable (Function.uncurry a)
  · simpa [Kernel.withDensity_apply' _ hmeas] using
      (lintegral_mono (μ := Q x) (ha x) : (∫⁻ y, a x y ∂Q x) ≤ ∫⁻ _, 1 ∂Q x)
  · simp [withDensity_of_not_measurable _ hmeas]

/-- A Metropolis–Hastings kernel is reversible exactly when its accepted part is reversible. -/
theorem isReversible_metropolisHastings_iff (Q : Kernel X X) [IsSFiniteKernel Q]
    (a : X → X → ℝ≥0∞) (π : Measure X) :
    (Q.metropolisHastings a).IsReversible π ↔ (Q.withDensity a).IsReversible π := by
  have offDiagonal {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hAB : Disjoint A B) :
      ∫⁻ x in A, Q.metropolisHastings a x B ∂π = ∫⁻ x in A, Q.withDensity a x B ∂π := by
    refine setLIntegral_congr_fun hA fun x hx ↦ ?_
    exact metropolisHastings_apply_of_not_mem Q a x hB (Set.disjoint_left.mp hAB hx)
  simp_rw [isReversible_iff_on_disjoint]
  constructor <;> intro h A B hA hB hAB <;>
    simpa only [offDiagonal hA hB hAB, offDiagonal hB hA hAB.symm] using h hA hB hAB

end MetropolisHastings

end ProbabilityTheory.Kernel

namespace TauCeti

open ProbabilityTheory

section DensityMetropolisAcceptance

variable {X : Type*}

/-- The **Metropolis–Hastings acceptance probability** `min 1 (p y * q y x / (p x * q x y))`
for a target density `p` and proposal density `q` against a common reference measure. -/
noncomputable def densityMetropolisAcceptance (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) :
    ℝ≥0∞ :=
  min 1 (p y * q y x / (p x * q x y))

theorem densityMetropolisAcceptance_def (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) :
    densityMetropolisAcceptance p q x y = min 1 (p y * q y x / (p x * q x y)) := (rfl)

/-- The Metropolis acceptance probability is at most `1`. -/
@[simp]
theorem densityMetropolisAcceptance_le_one (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) :
    densityMetropolisAcceptance p q x y ≤ 1 :=
  min_le_left _ _

/-- Multiplying the forward flux `p x * q x y` by the Metropolis acceptance probability yields the
symmetric flux `min (p x * q x y) (p y * q y x)` whenever `p x * q x y ≠ ∞`. -/
theorem mul_densityMetropolisAcceptance_eq_min {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞} {x y : X}
    (hxy : p x * q x y ≠ ∞) :
    p x * q x y * densityMetropolisAcceptance p q x y = min (p x * q x y) (p y * q y x) :=
  ENNReal.mul_min_one_div_eq_min hxy

/-- Scaling the target density by a positive finite constant leaves the Metropolis acceptance
probability unchanged. -/
theorem densityMetropolisAcceptance_smul_left (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) (x y : X) :
    densityMetropolisAcceptance (c • p) q x y = densityMetropolisAcceptance p q x y := by
  simp only [densityMetropolisAcceptance, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ENNReal.mul_div_mul_left _ _ hc0 hc]

end DensityMetropolisAcceptance

section DensityMetropolisAcceptanceReversible

variable {X : Type*} [MeasurableSpace X]

/-- The Metropolis acceptance function is jointly measurable when `p` is measurable and `q` is
jointly measurable. -/
@[fun_prop]
theorem measurable_densityMetropolisAcceptance {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (densityMetropolisAcceptance p q)) := by
  refine measurable_const.min ?_
  have hnum : Measurable (fun z : X × X ↦ p z.2 * q z.2 z.1) :=
    (hp.comp measurable_snd).mul (hq.comp measurable_swap)
  have hden : Measurable (fun z : X × X ↦ p z.1 * q z.1 z.2) :=
    (hp.comp measurable_fst).mul hq
  exact hnum.div hden

/-- **Detailed balance for reference-density Metropolis–Hastings.** If `p` is measurable and
`lam`-almost everywhere finite, `q` is jointly measurable and `lam.prod lam`-almost everywhere
finite (for an s-finite reference measure `lam`), and `Q x = lam.withDensity (q x)`
`lam`-almost everywhere, then `Q.metropolisHastings (densityMetropolisAcceptance p q)` is
reversible with respect to the unnormalized target `lam.withDensity p`. -/
theorem isReversible_metropolisHastings_densityMetropolisAcceptance {lam : Measure X} [SFinite lam]
    {Q : Kernel X X} [IsSFiniteKernel Q] {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable (Function.uncurry q))
    (hp_top : ∀ᵐ x ∂lam, p x ≠ ∞) (hq_top : ∀ᵐ z ∂(lam.prod lam), q z.1 z.2 ≠ ∞)
    (hQ : ∀ᵐ x ∂lam, Q x = lam.withDensity (q x)) :
    (Q.metropolisHastings (densityMetropolisAcceptance p q)).IsReversible (lam.withDensity p) := by
  rw [Kernel.isReversible_metropolisHastings_iff]
  set a : X → X → ℝ≥0∞ := densityMetropolisAcceptance p q
  have ha : Measurable (Function.uncurry a) := measurable_densityMetropolisAcceptance hp hq
  have hq_top_ae : ∀ᵐ x ∂lam, ∀ᵐ y ∂lam, q x y ≠ ∞ := Measure.ae_ae_of_ae_prod hq_top
  have flow (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      ∫⁻ x in S, Q.withDensity a x T ∂(lam.withDensity p) =
        ∫⁻ x in S, ∫⁻ y in T, min (p x * q x y) (p y * q y x) ∂lam ∂lam := by
    rw [setLIntegral_withDensity_eq_lintegral_mul₀ hp.aemeasurable
      ((Q.withDensity a).measurable_coe hT).aemeasurable hS]
    refine setLIntegral_congr_fun_ae hS ?_
    filter_upwards [hp_top, hq_top_ae, hQ] with x hpx hqtopx hQx _
    have hqx : Measurable (q x) := hq.comp measurable_prodMk_left
    rw [Pi.mul_apply, Kernel.withDensity_apply' _ ha x T, hQx,
      setLIntegral_withDensity_eq_lintegral_mul₀ hqx.aemeasurable
        (ha.of_uncurry_left.aemeasurable) hT, ← lintegral_const_mul' _ _ hpx]
    refine setLIntegral_congr_fun_ae hT ?_
    filter_upwards [hqtopx] with y hqxy _
    rw [Pi.mul_apply, ← mul_assoc,
      mul_densityMetropolisAcceptance_eq_min (ENNReal.mul_ne_top hpx hqxy)]
  have hf_meas : Measurable (fun z : X × X ↦ min (p z.1 * q z.1 z.2) (p z.2 * q z.2 z.1)) :=
    ((hp.comp measurable_fst).mul hq).min ((hp.comp measurable_snd).mul (hq.comp measurable_swap))
  intro A B hA hB
  rw [flow A B hA hB, flow B A hB hA,
    ← MeasureTheory.setLIntegral_prod
      (fun z : X × X ↦ min (p z.1 * q z.1 z.2) (p z.2 * q z.2 z.1)) hf_meas.aemeasurable.restrict,
    MeasureTheory.setLIntegral_prod_symm _ hf_meas.aemeasurable.restrict]
  simp_rw [min_comm]

end DensityMetropolisAcceptanceReversible

section DeterministicMetropolisHastings

variable {X : Type*} [MeasurableSpace X]

/-- The Metropolis–Hastings kernel for the deterministic proposal `x ↦ f x` with acceptance
weight `a x`. When both `f` and `a` are measurable, it moves to `f x` with weight `a x` and stays
at `x` with remaining weight `1 - a x` (which gives a Markov kernel with acceptance probability
`a x` when `a x ≤ 1` everywhere). -/
noncomputable def deterministicMetropolisHastings (f : X → X) (a : X → ℝ≥0∞) : Kernel X X :=
  ((Kernel.id : Kernel X X).map f).metropolisHastings fun x _ ↦ a x

theorem deterministicMetropolisHastings_def (f : X → X) (a : X → ℝ≥0∞) :
    deterministicMetropolisHastings f a =
      ((Kernel.id : Kernel X X).map f).metropolisHastings fun x _ ↦ a x := (rfl)

@[simp]
theorem deterministicMetropolisHastings_of_not_measurable_left {f : X → X} (hf : ¬ Measurable f)
    (a : X → ℝ≥0∞) : deterministicMetropolisHastings f a = Kernel.id := by
  have hwd : ((0 : Kernel X X).withDensity fun x _ ↦ a x) = 0 := by
    by_cases ha : Measurable (Function.uncurry fun x (_ : X) ↦ a x)
    · ext x
      simp [Kernel.withDensity_apply _ ha]
    · exact Kernel.withDensity_of_not_measurable _ ha
  simp [deterministicMetropolisHastings, Kernel.map_of_not_measurable _ hf,
    Kernel.metropolisHastings, hwd]

@[simp]
theorem deterministicMetropolisHastings_of_not_measurable_right (f : X → X) {a : X → ℝ≥0∞}
    (ha : ¬ Measurable a) : deterministicMetropolisHastings f a = Kernel.id := by
  rw [deterministicMetropolisHastings, Kernel.metropolisHastings_of_not_measurable]
  rcases isEmpty_or_nonempty X with _ | _
  · exact fun _ ↦ absurd (measurable_of_finite a) ha
  · exact fun h ↦ ha (_root_.TauCeti.MeasureTheory.measurable_comp_fst_iff.mp h)

/-- Evaluation of `deterministicMetropolisHastings f a x` when both `f` and `a` are measurable. -/
theorem deterministicMetropolisHastings_apply {f : X → X} (hf : Measurable f) {a : X → ℝ≥0∞}
    (ha : Measurable a) (x : X) :
    deterministicMetropolisHastings f a x =
      a x • Measure.dirac (f x) + (1 - a x) • Measure.dirac x := by
  have hua : Measurable (Function.uncurry fun x (_ : X) ↦ a x) := ha.comp measurable_fst
  have hmap : ((Kernel.id : Kernel X X).map f) x = Measure.dirac (f x) := by
    rw [Kernel.map_apply _ hf, Kernel.id_apply, Measure.map_dirac' hf]
  have hwd : (((Kernel.id : Kernel X X).map f).withDensity fun x _ ↦ a x) x =
      a x • Measure.dirac (f x) := by
    rw [Kernel.withDensity_apply _ hua, hmap, dirac_withDensity' measurable_const]
  rw [deterministicMetropolisHastings, Kernel.metropolisHastings_apply, hwd]
  simp

@[simp]
theorem deterministicMetropolisHastings_zero (f : X → X) :
    deterministicMetropolisHastings f 0 = Kernel.id := by
  exact Kernel.metropolisHastings_zero ((Kernel.id : Kernel X X).map f)

@[simp]
theorem deterministicMetropolisHastings_one {f : X → X} (hf : Measurable f) :
    deterministicMetropolisHastings f 1 = (Kernel.id : Kernel X X).map f := by
  have : IsMarkovKernel ((Kernel.id : Kernel X X).map f) := Kernel.IsMarkovKernel.map _ hf
  exact Kernel.metropolisHastings_one _

/-- If `a x ≤ 1` everywhere, `deterministicMetropolisHastings f a` is a Markov kernel. -/
theorem isMarkovKernel_deterministicMetropolisHastings {f : X → X} {a : X → ℝ≥0∞}
    (ha : ∀ x, a x ≤ 1) : IsMarkovKernel (deterministicMetropolisHastings f a) := by
  by_cases hf : Measurable f
  · have : IsMarkovKernel ((Kernel.id : Kernel X X).map f) := Kernel.IsMarkovKernel.map _ hf
    exact Kernel.isMarkovKernel_metropolisHastings _ fun x _ ↦ ha x
  · rw [deterministicMetropolisHastings_of_not_measurable_left hf]
    infer_instance

/-- **Reversibility criterion for involutive proposals.** For a measurable involution `f` and
measurable acceptance weight `a`, `deterministicMetropolisHastings f a` is reversible with respect
to `π` if and only if `π.withDensity a` is invariant under `f`. -/
theorem isReversible_deterministicMetropolisHastings_iff {π : Measure X} {f : X → X}
    {a : X → ℝ≥0∞} (hf : Measurable f) (hff : Function.Involutive f) (ha : Measurable a) :
    (deterministicMetropolisHastings f a).IsReversible π ↔
      (π.withDensity a).map f = π.withDensity a := by
  rw [deterministicMetropolisHastings, Kernel.isReversible_metropolisHastings_iff]
  have hua : Measurable (Function.uncurry fun x (_ : X) ↦ a x) := ha.comp measurable_fst
  have flow (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫⁻ x in A, (((Kernel.id : Kernel X X).map f).withDensity fun x _ ↦ a x) x B ∂π =
        (π.withDensity a) (A ∩ f ⁻¹' B) := by
    have hpt (x : X) :
        (((Kernel.id : Kernel X X).map f).withDensity fun x _ ↦ a x) x B =
          (f ⁻¹' B).indicator a x := by
      rw [Kernel.withDensity_apply' _ hua x B, Kernel.map_apply _ hf, Kernel.id_apply,
        Measure.map_dirac' hf, ← lintegral_indicator hB,
        lintegral_dirac' _ (measurable_const.indicator hB)]
      by_cases hx : f x ∈ B <;> simp [hx]
    simp_rw [hpt, ← lintegral_indicator hA, Set.indicator_indicator,
      lintegral_indicator (hA.inter (hf hB)), withDensity_apply _ (hA.inter (hf hB))]
  have hrev_iff :
      (((Kernel.id : Kernel X X).map f).withDensity fun x _ ↦ a x).IsReversible π ↔
        ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
          (π.withDensity a) (A ∩ f ⁻¹' B) = (π.withDensity a) (B ∩ f ⁻¹' A) := by
    refine ⟨fun h A B hA hB ↦ ?_, fun h A B hA hB ↦ ?_⟩
    · simpa only [flow A B hA hB, flow B A hB hA] using h hA hB
    · simpa only [flow A B hA hB, flow B A hB hA] using h hA hB
  rw [hrev_iff]
  refine ⟨fun h ↦ Measure.ext fun B hB ↦ ?_, fun h A B hA hB ↦ ?_⟩
  · rw [Measure.map_apply hf hB]
    simpa only [univ_inter, preimage_univ, inter_univ] using h .univ hB
  · have hpre : f ⁻¹' (B ∩ f ⁻¹' A) = A ∩ f ⁻¹' B := by
      ext x
      simp [hff x, and_comm]
    calc
      (π.withDensity a) (A ∩ f ⁻¹' B)
        = ((π.withDensity a).map f) (B ∩ f ⁻¹' A) := by
          rw [Measure.map_apply hf (hB.inter (hf hA)), hpre]
      _ = (π.withDensity a) (B ∩ f ⁻¹' A) := by rw [h]

/-- **Jacobian form for involutive proposals.** If `f` is a measurable involution with
`lam.map f = lam.withDensity j` for measurable `j`, and `p` is measurable and `lam`-a.e. finite,
then `deterministicMetropolisHastings f fun x ↦ min 1 (p (f x) * j x / p x)` is reversible with
respect to `lam.withDensity p`. -/
theorem isReversible_deterministicMetropolisHastings_of_map_eq_withDensity {lam : Measure X}
    {f : X → X} {p j : X → ℝ≥0∞} (hf : Measurable f)
    (hff : Function.Involutive f) (hp : Measurable p) (hp_top : ∀ᵐ x ∂lam, p x ≠ ∞)
    (hj : Measurable j) (hlam : lam.map f = lam.withDensity j) :
    (deterministicMetropolisHastings f fun x ↦ min 1 (p (f x) * j x / p x)).IsReversible
      (lam.withDensity p) := by
  set a : X → ℝ≥0∞ := fun x ↦ min 1 (p (f x) * j x / p x)
  have ha : Measurable a := measurable_const.min (((hp.comp hf).mul hj).div hp)
  rw [isReversible_deterministicMetropolisHastings_iff hf hff ha,
    ← withDensity_mul₀ hp.aemeasurable ha.aemeasurable,
    Measure.map_withDensity_of_involutive_map_eq_withDensity hf hff hj.aemeasurable hlam
      (hp.mul ha).aemeasurable]
  have hf_qmp : QuasiMeasurePreserving f lam lam :=
    ⟨hf.aemeasurable, by rw [hlam]; exact MeasureTheory.withDensity_absolutelyContinuous _ _⟩
  have hj0 : ∀ᵐ x ∂lam, j x ≠ 0 :=
    Measure.ae_ne_zero_of_involutive_map_eq_withDensity hf hff hj.aemeasurable hlam
  obtain ⟨E, hE, hEc, hEzero⟩ :=
    Measure.exists_measurable_zero_or_top_partition_of_involutive_map_eq_withDensity
      hf hff hj.aemeasurable hlam
  ext B hB
  rw [withDensity_apply _ hB, withDensity_apply _ hB,
    ← lintegral_inter_add_sdiff (fun x ↦ (p * a) (f x) * j x) B hE,
    ← lintegral_inter_add_sdiff (p * a) B hE]
  congr 1
  · refine setLIntegral_eq_of_forall_lt_top_eq_zero_of_eq_zero_iff (hB.inter hE)
      (fun C hC hCBE hCt ↦ hEzero C hC (hCBE.trans Set.inter_subset_right) hCt)
      (((hp.mul ha).comp hf).mul hj).aemeasurable (hp.mul ha).aemeasurable ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hp_top, hf_qmp.ae hp_top, hj0, hf_qmp.ae hj0] with x hpx hpfx hjx hjfx
    simp only [Pi.mul_apply, a, hff x, ENNReal.mul_min_one_div_eq_min hpfx,
      ENNReal.mul_min_one_div_eq_min hpx, mul_eq_zero, hjx, or_false]
    rw [← not_iff_not]
    simp only [← pos_iff_ne_zero, lt_min_iff, ENNReal.mul_pos_iff]
    simp [pos_iff_ne_zero, hjx, hjfx, and_comm]
  · refine lintegral_congr_ae ?_
    have hEcB : ∀ᵐ x ∂(lam.restrict (B \ E)), j (f x) * j x = 1 :=
      ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.2) hEc
    filter_upwards [ae_restrict_of_ae hp_top, ae_restrict_of_ae (hf_qmp.ae hp_top), hEcB]
      with x hpx hpfx hjx
    simp only [Pi.mul_apply, a, hff x]
    rw [ENNReal.mul_min_one_div_eq_min hpfx, ENNReal.mul_min_one_div_eq_min hpx, min_mul,
      mul_assoc, hjx, mul_one, min_comm]

/-- **Measure-preserving form for involutive proposals.** If `f` is a measure-preserving
involution of `lam` and `p` is measurable and `lam`-a.e. finite, then
`deterministicMetropolisHastings f fun x ↦ min 1 (p (f x) / p x)` is reversible with respect to
`lam.withDensity p`. -/
theorem isReversible_deterministicMetropolisHastings_of_measurePreserving {lam : Measure X}
    {f : X → X} {p : X → ℝ≥0∞} (hf : MeasurePreserving f lam lam)
    (hff : Function.Involutive f) (hp : Measurable p) (hp_top : ∀ᵐ x ∂lam, p x ≠ ∞) :
    (deterministicMetropolisHastings f fun x ↦ min 1 (p (f x) / p x)).IsReversible
      (lam.withDensity p) := by
  have h := isReversible_deterministicMetropolisHastings_of_map_eq_withDensity
    hf.measurable hff hp hp_top measurable_const
    (hf.map_eq.trans MeasureTheory.withDensity_one.symm)
  convert h using 2
  simp [mul_one]

end DeterministicMetropolisHastings

section DifferentiableDeterministicMetropolisHastings

/-- **Differentiable Jacobian form for involutive proposals.** If `f` is a differentiable
involution on a finite-dimensional real normed space `E` with an additive Haar measure `μ`, and `p`
is measurable and `μ`-a.e. finite, then `deterministicMetropolisHastings` with acceptance weight
`min 1 (p (f x) * ENNReal.ofReal |(fderiv ℝ f x).det| / p x)` is reversible with respect to
`μ.withDensity p`. -/
theorem isReversible_deterministicMetropolisHastings_of_differentiable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ] {f : E → E} {p : E → ℝ≥0∞}
    (hf : Differentiable ℝ f) (hff : Function.Involutive f) (hp : Measurable p)
    (hp_top : ∀ᵐ x ∂μ, p x ≠ ∞) :
    (deterministicMetropolisHastings f fun x ↦
        min 1 (p (f x) * ENNReal.ofReal |(fderiv ℝ f x).det| / p x)).IsReversible
      (μ.withDensity p) := by
  have hj : Measurable fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)))
  have hpush : (μ.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|).map f = μ := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar μ (s := Set.univ) .univ
      (fun x _ ↦ (hf x).hasFDerivAt.hasFDerivWithinAt) hff.injective.injOn
    rwa [Measure.restrict_univ (μ := μ), Set.image_univ, hff.surjective.range_eq,
      Measure.restrict_univ (μ := μ)] at h
  have hlam : μ.map f = μ.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| := by
    calc
      μ.map f = ((μ.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|).map f).map f := by
        rw [hpush]
      _ = (μ.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|).map (f ∘ f) :=
        Measure.map_map hf.continuous.measurable hf.continuous.measurable
      _ = μ.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| := by
        rw [hff.comp_self, Measure.map_id]
  exact isReversible_deterministicMetropolisHastings_of_map_eq_withDensity
    hf.continuous.measurable hff hp hp_top hj hlam

end DifferentiableDeterministicMetropolisHastings

end TauCeti
