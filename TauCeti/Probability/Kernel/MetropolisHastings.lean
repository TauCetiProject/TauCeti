/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity
import TauCeti.Probability.Kernel.Invariance

/-!
# Metropolis–Hastings kernels on measurable spaces

Given a proposal kernel and an acceptance function, `Kernel.metropolisHastings` uses
`Kernel.withDensity` for accepted proposals and puts the remaining mass at the current state.
The result is Markov exactly when the accepted mass is at most one at each state. Reversibility
is equivalent to reversibility of the accepted part for any measure. On disjoint source and
destination sets the rejection part contributes no mass.

For target and proposal densities `p` and `q` against a common s-finite reference measure `lam`,
`Kernel.metropolisAcceptance p q` gives the acceptance ratio `min 1 (p y * q y x / (p x * q x y))`,
making `Q.metropolisHastings (metropolisAcceptance p q)` reversible with respect to
`lam.withDensity p` whenever `p` and `q` are almost everywhere finite.

For a deterministic proposal `f` with acceptance weight `a`,
`Kernel.involutiveMetropolisHastings f a` moves from `x` to `f x` with weight `a x` and stays at
`x` otherwise. When `f` is a measurable involution, reversibility with respect to `π` is
equivalent to `f`-invariance of `π.withDensity a`. When `lam.map f = lam.withDensity j`, the
acceptance weight `min 1 (p (f x) * j x / p x)` makes the kernel reversible with respect to
`lam.withDensity p`; in particular, for a differentiable involution on a finite-dimensional real
normed space with an additive Haar measure, `j x = ENNReal.ofReal |(fderiv ℝ f x).det|`.

## Main definitions

* `ProbabilityTheory.Kernel.metropolisHastings`: Metropolis–Hastings kernel of a proposal and
  acceptance function.
* `ProbabilityTheory.Kernel.metropolisAcceptance`: acceptance ratio for densities against a
  reference measure.
* `ProbabilityTheory.Kernel.involutiveMetropolisHastings`: Metropolis–Hastings kernel for a
  deterministic proposal.

## Main results

* `ProbabilityTheory.Kernel.isMarkovKernel_metropolisHastings`: Markov property when the proposal
  is Markov and the acceptance weight is at most `1`.
* `ProbabilityTheory.Kernel.isReversible_metropolisHastings_iff`: detailed balance reduces to
  detailed balance of the accepted proposal kernel.
* `ProbabilityTheory.Kernel.isReversible_metropolisHastings_metropolisAcceptance`: detailed balance
  for reference-density Metropolis–Hastings.
* `ProbabilityTheory.Kernel.isReversible_involutiveMetropolisHastings_iff`: detailed balance for an
  involutive proposal is equivalent to `f`-invariance of `π.withDensity a`.
* `ProbabilityTheory.Kernel.isReversible_involutiveMetropolisHastings_of_map_eq_withDensity`:
  Jacobian form of detailed balance for an involutive proposal.
* `ProbabilityTheory.Kernel.isReversible_involutiveMetropolisHastings_of_differentiable`:
  differentiable Haar-measure Jacobian form of detailed balance.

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

section MetropolisAcceptance

private theorem mul_min_one_div_eq_min {a b : ℝ≥0∞} (ha : a ≠ ∞) :
    a * min 1 (b / a) = min a b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · rw [mul_min, mul_one, ENNReal.mul_div_cancel ha0 ha]

variable {X : Type*}

/-- The **Metropolis–Hastings acceptance probability** `min 1 (p y * q y x / (p x * q x y))`
for a target density `p` and proposal density `q` against a common reference measure. -/
noncomputable def metropolisAcceptance (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  min 1 (p y * q y x / (p x * q x y))

theorem metropolisAcceptance_def (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) :
    metropolisAcceptance p q x y = min 1 (p y * q y x / (p x * q x y)) := (rfl)

/-- The Metropolis acceptance probability is at most `1`. -/
@[simp]
theorem metropolisAcceptance_le_one (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) (x y : X) :
    metropolisAcceptance p q x y ≤ 1 :=
  min_le_left _ _

/-- Multiplying the forward flux `p x * q x y` by the Metropolis acceptance probability yields the
symmetric flux `min (p x * q x y) (p y * q y x)` whenever `p x * q x y ≠ ∞`. -/
theorem metropolisAcceptance_mul_eq_min {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞} {x y : X}
    (hxy : p x * q x y ≠ ∞) :
    metropolisAcceptance p q x y * (p x * q x y) = min (p x * q x y) (p y * q y x) := by
  rw [mul_comm, metropolisAcceptance, mul_min_one_div_eq_min hxy]

/-- Multiplying the forward flux `p x * q x y` by the Metropolis acceptance probability yields the
symmetric flux `min (p x * q x y) (p y * q y x)` whenever `p x * q x y ≠ ∞`. -/
theorem mul_metropolisAcceptance_eq_min {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞} {x y : X}
    (hxy : p x * q x y ≠ ∞) :
    p x * q x y * metropolisAcceptance p q x y = min (p x * q x y) (p y * q y x) :=
  mul_min_one_div_eq_min hxy

/-- Scaling the target density by a positive finite constant leaves the Metropolis acceptance
probability unchanged. -/
theorem metropolisAcceptance_smul_left (p : X → ℝ≥0∞) (q : X → X → ℝ≥0∞) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) (x y : X) :
    metropolisAcceptance (fun z ↦ c * p z) q x y = metropolisAcceptance p q x y := by
  simp only [metropolisAcceptance, mul_assoc, ENNReal.mul_div_mul_left _ _ hc0 hc]

end MetropolisAcceptance

section MetropolisAcceptanceReversible

variable {X : Type*} [MeasurableSpace X]

/-- The Metropolis acceptance function is jointly measurable when `p` is measurable and `q` is
jointly measurable. -/
@[fun_prop]
theorem measurable_metropolisAcceptance {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (metropolisAcceptance p q)) := by
  refine measurable_const.min ?_
  have hnum : Measurable (fun z : X × X ↦ p z.2 * q z.2 z.1) :=
    (hp.comp measurable_snd).mul (hq.comp measurable_swap)
  have hden : Measurable (fun z : X × X ↦ p z.1 * q z.1 z.2) :=
    (hp.comp measurable_fst).mul hq
  exact hnum.div hden

private theorem setLIntegral_setLIntegral_symm {X : Type*} [MeasurableSpace X]
    {lam : Measure X} [SFinite lam] {f : X → X → ℝ≥0∞}
    (hf : AEMeasurable (Function.uncurry f) (lam.prod lam)) (hcomm : ∀ x y, f x y = f y x)
    (A B : Set X) :
    ∫⁻ x in A, ∫⁻ y in B, f x y ∂lam ∂lam = ∫⁻ x in B, ∫⁻ y in A, f x y ∂lam ∂lam := by
  have hAB : AEMeasurable (Function.uncurry f) ((lam.restrict A).prod (lam.restrict B)) := by
    rw [Measure.prod_restrict A B]
    exact hf.restrict
  have hBA : AEMeasurable (Function.uncurry f) ((lam.restrict B).prod (lam.restrict A)) := by
    rw [Measure.prod_restrict B A]
    exact hf.restrict
  rw [lintegral_lintegral_symm hAB]
  simp_rw [hcomm]
  exact (lintegral_lintegral hBA).symm

/-- **Detailed balance for reference-density Metropolis–Hastings.** If `p` and `q` are almost
everywhere finite against an s-finite reference measure `lam` and `Q x = lam.withDensity (q x)`
almost everywhere, then `Q.metropolisHastings (metropolisAcceptance p q)` is reversible with
respect to the unnormalized target `lam.withDensity p`. -/
theorem isReversible_metropolisHastings_metropolisAcceptance {lam : Measure X} [SFinite lam]
    {Q : Kernel X X} [IsSFiniteKernel Q] {p : X → ℝ≥0∞} {q : X → X → ℝ≥0∞}
    (hp : AEMeasurable p lam) (hq : AEMeasurable (Function.uncurry q) (lam.prod lam))
    (hp_top : ∀ᵐ x ∂lam, p x ≠ ∞) (hq_top : ∀ᵐ z ∂(lam.prod lam), q z.1 z.2 ≠ ∞)
    (hQ : ∀ᵐ x ∂lam, Q x = lam.withDensity (q x)) :
    (Q.metropolisHastings (metropolisAcceptance p q)).IsReversible (lam.withDensity p) := by
  rw [isReversible_metropolisHastings_iff]
  set a : X → X → ℝ≥0∞ := metropolisAcceptance p q
  by_cases ha : Measurable (Function.uncurry a)
  swap
  · rw [withDensity_of_not_measurable _ ha]
    intro A B _ _
    simp
  have hq_ae : ∀ᵐ x ∂lam, AEMeasurable (q x) lam := by
    filter_upwards [Measure.ae_ae_of_ae_prod hq.ae_eq_mk] with x hqx
    exact (hq.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr
      (hqx.mono fun _ hy ↦ hy.symm)
  have hq_top_ae : ∀ᵐ x ∂lam, ∀ᵐ y ∂lam, q x y ≠ ∞ := Measure.ae_ae_of_ae_prod hq_top
  have flow (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      ∫⁻ x in S, Q.withDensity a x T ∂(lam.withDensity p) =
        ∫⁻ x in S, ∫⁻ y in T, min (p x * q x y) (p y * q y x) ∂lam ∂lam := by
    rw [setLIntegral_withDensity_eq_lintegral_mul₀ hp
      ((Q.withDensity a).measurable_coe hT).aemeasurable hS]
    refine setLIntegral_congr_fun_ae hS ?_
    filter_upwards [hp_top, hq_ae, hq_top_ae, hQ] with x hpx hqaex hqtopx hQx _
    rw [Pi.mul_apply, Kernel.withDensity_apply' _ ha x T, hQx,
      setLIntegral_withDensity_eq_lintegral_mul₀ hqaex (ha.of_uncurry_left.aemeasurable) hT,
      ← lintegral_const_mul' _ _ hpx]
    refine setLIntegral_congr_fun_ae hT ?_
    filter_upwards [hqtopx] with y hqxy _
    rw [Pi.mul_apply, ← mul_assoc, mul_metropolisAcceptance_eq_min (ENNReal.mul_ne_top hpx hqxy)]
  have hf_meas : AEMeasurable (Function.uncurry fun x y ↦ min (p x * q x y) (p y * q y x))
      (lam.prod lam) :=
    (hp.comp_fst.mul hq).min (hp.comp_snd.mul hq.prod_swap)
  intro A B hA hB
  rw [flow A B hA hB, flow B A hB hA]
  exact setLIntegral_setLIntegral_symm hf_meas (fun _ _ ↦ min_comm _ _) A B

end MetropolisAcceptanceReversible

section InvolutiveMetropolisHastings

variable {X : Type*} [MeasurableSpace X]

/-- The Metropolis–Hastings kernel for the deterministic proposal `x ↦ f x` accepted with
probability `a x`. When both `f` and `a` are measurable, it moves to `f x` with weight `a x` and
stays at `x` with remaining weight `1 - a x`. -/
noncomputable def involutiveMetropolisHastings (f : X → X) (a : X → ℝ≥0∞) : Kernel X X :=
  ((Kernel.id : Kernel X X).map f).metropolisHastings fun x _ ↦ a x

theorem involutiveMetropolisHastings_def (f : X → X) (a : X → ℝ≥0∞) :
    involutiveMetropolisHastings f a =
      ((Kernel.id : Kernel X X).map f).metropolisHastings fun x _ ↦ a x := (rfl)

private theorem measurable_uncurry_fst_iff {a : X → ℝ≥0∞} :
    Measurable (Function.uncurry fun x (_ : X) ↦ a x) ↔ Measurable a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha.comp measurable_fst⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨y₀⟩⟩
  · exact measurable_of_finite a
  · exact h.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : X ↦ y₀))

@[simp]
theorem involutiveMetropolisHastings_of_not_measurable_left {f : X → X} (hf : ¬ Measurable f)
    (a : X → ℝ≥0∞) : involutiveMetropolisHastings f a = Kernel.id := by
  have hwd : ((0 : Kernel X X).withDensity fun x _ ↦ a x) = 0 := by
    by_cases ha : Measurable (Function.uncurry fun x (_ : X) ↦ a x)
    · ext x
      simp [Kernel.withDensity_apply _ ha]
    · exact withDensity_of_not_measurable _ ha
  simp [involutiveMetropolisHastings, map_of_not_measurable _ hf, metropolisHastings, hwd]

@[simp]
theorem involutiveMetropolisHastings_of_not_measurable_right (f : X → X) {a : X → ℝ≥0∞}
    (ha : ¬ Measurable a) : involutiveMetropolisHastings f a = Kernel.id := by
  rw [involutiveMetropolisHastings, metropolisHastings_of_not_measurable]
  rwa [measurable_uncurry_fst_iff]

/-- Evaluation of `involutiveMetropolisHastings f a x` when both `f` and `a` are measurable. -/
theorem involutiveMetropolisHastings_apply {f : X → X} (hf : Measurable f) {a : X → ℝ≥0∞}
    (ha : Measurable a) (x : X) :
    involutiveMetropolisHastings f a x =
      a x • Measure.dirac (f x) + (1 - a x) • Measure.dirac x := by
  have hua : Measurable (Function.uncurry fun x (_ : X) ↦ a x) := ha.comp measurable_fst
  have hmap : ((Kernel.id : Kernel X X).map f) x = Measure.dirac (f x) := by
    rw [Kernel.map_apply _ hf, id_apply, Measure.map_dirac' hf]
  have hwd : (((Kernel.id : Kernel X X).map f).withDensity fun x _ ↦ a x) x =
      a x • Measure.dirac (f x) := by
    rw [Kernel.withDensity_apply _ hua, hmap, dirac_withDensity' measurable_const]
  rw [involutiveMetropolisHastings, metropolisHastings_apply, hwd]
  simp

@[simp]
theorem involutiveMetropolisHastings_zero (f : X → X) :
    involutiveMetropolisHastings f 0 = Kernel.id := by
  exact metropolisHastings_zero ((Kernel.id : Kernel X X).map f)

@[simp]
theorem involutiveMetropolisHastings_one {f : X → X} (hf : Measurable f) :
    involutiveMetropolisHastings f 1 = (Kernel.id : Kernel X X).map f := by
  have : IsMarkovKernel ((Kernel.id : Kernel X X).map f) := IsMarkovKernel.map _ hf
  exact metropolisHastings_one _

/-- If `a x ≤ 1` everywhere, `involutiveMetropolisHastings f a` is a Markov kernel. -/
theorem isMarkovKernel_involutiveMetropolisHastings {f : X → X} {a : X → ℝ≥0∞}
    (ha : ∀ x, a x ≤ 1) : IsMarkovKernel (involutiveMetropolisHastings f a) := by
  by_cases hf : Measurable f
  · have : IsMarkovKernel ((Kernel.id : Kernel X X).map f) := IsMarkovKernel.map _ hf
    exact isMarkovKernel_metropolisHastings _ fun x _ ↦ ha x
  · rw [involutiveMetropolisHastings_of_not_measurable_left hf]
    infer_instance

/-- **Reversibility criterion for involutive proposals.** For a measurable involution `f` and
measurable acceptance probability `a`, `involutiveMetropolisHastings f a` is reversible with
respect to `π` if and only if `π.withDensity a` is invariant under `f`. -/
theorem isReversible_involutiveMetropolisHastings_iff {π : Measure X} {f : X → X} {a : X → ℝ≥0∞}
    (hf : Measurable f) (hff : Function.Involutive f) (ha : Measurable a) :
    (involutiveMetropolisHastings f a).IsReversible π ↔
      (π.withDensity a).map f = π.withDensity a := by
  rw [involutiveMetropolisHastings, isReversible_metropolisHastings_iff]
  have hua : Measurable (Function.uncurry fun x (_ : X) ↦ a x) := ha.comp measurable_fst
  have flow (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫⁻ x in A, (((Kernel.id : Kernel X X).map f).withDensity fun x _ ↦ a x) x B ∂π =
        (π.withDensity a) (A ∩ f ⁻¹' B) := by
    have hpt (x : X) :
        (((Kernel.id : Kernel X X).map f).withDensity fun x _ ↦ a x) x B =
          (f ⁻¹' B).indicator a x := by
      rw [Kernel.withDensity_apply' _ hua x B, Kernel.map_apply _ hf, id_apply,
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

private theorem map_withDensity_of_involutive_eq_withDensity {lam : Measure X} {f : X → X}
    {j g : X → ℝ≥0∞} (hf : Measurable f) (hff : Function.Involutive f)
    (hj : AEMeasurable j lam) (hlam : lam.map f = lam.withDensity j)
    (hg : AEMeasurable g lam) :
    (lam.withDensity g).map f = lam.withDensity fun x ↦ g (f x) * j x := by
  have h_ac : lam.map f ≪ lam := by
    rw [hlam]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hf_qmp : QuasiMeasurePreserving f lam lam := ⟨hf.aemeasurable, h_ac⟩
  have hgf : AEMeasurable (g ∘ f) lam := hg.comp_quasiMeasurePreserving hf_qmp
  ext B hB
  rw [Measure.map_apply hf hB, withDensity_apply _ (hf hB), withDensity_apply _ hB,
    ← lintegral_indicator (hf hB), ← lintegral_indicator hB]
  have hind : ∀ x, (f ⁻¹' B).indicator g x = B.indicator (g ∘ f) (f x) := fun x ↦ by
    by_cases hx : f x ∈ B <;> simp [hx, hff x]
  simp_rw [hind]
  rw [← lintegral_map' ((hgf.mono_ac h_ac).indicator hB) hf.aemeasurable, hlam,
    lintegral_indicator hB, setLIntegral_withDensity_eq_lintegral_mul₀ hj hgf hB]
  simp_rw [Pi.mul_apply, mul_comm, Function.comp_apply, lintegral_indicator hB]

private theorem ae_ne_zero_of_involutive_map_eq_withDensity {lam : Measure X} {f : X → X}
    {j : X → ℝ≥0∞} (hf : Measurable f) (hff : Function.Involutive f)
    (hj : AEMeasurable j lam) (hlam : lam.map f = lam.withDensity j) :
    ∀ᵐ x ∂lam, j x ≠ 0 := by
  let Z : Set X := {x | hj.mk j x = 0}
  have hZ : MeasurableSet Z := (hj.measurable_mk.eq measurable_const).setOf
  have hpre : lam (f ⁻¹' Z) = 0 := by
    rw [← Measure.map_apply hf hZ, hlam, withDensity_apply _ hZ]
    have hZ0 : ∀ᵐ x ∂(lam.restrict Z), hj.mk j x = 0 :=
      ae_restrict_of_forall_mem hZ fun _ hx ↦ hx
    rw [setLIntegral_congr_fun_ae hZ (hj.ae_eq_mk.mono fun _ hx _ ↦ hx),
      lintegral_congr_ae hZ0, lintegral_zero]
  have hZ0 : lam Z = 0 := by
    have hpre2 : f ⁻¹' (f ⁻¹' Z) = Z := by
      ext x
      simp [hff x]
    calc
      lam Z = lam.map f (f ⁻¹' Z) := by rw [Measure.map_apply hf (hf hZ), hpre2]
      _ = lam.withDensity j (f ⁻¹' Z) := by rw [hlam]
      _ = 0 := MeasureTheory.withDensity_absolutelyContinuous _ _ hpre
  have hmk : ∀ᵐ x ∂lam, hj.mk j x ≠ 0 := by
    rw [ae_iff]
    simpa [Z] using hZ0
  filter_upwards [hj.ae_eq_mk, hmk] with x hx hne
  rwa [hx]

private theorem setLIntegral_eq_ite_of_forall_lt_top_eq_zero {lam : Measure X} {S : Set X}
    (hS : MeasurableSet S) (hzero : ∀ C, MeasurableSet C → C ⊆ S → lam C < ∞ → lam C = 0)
    {g : X → ℝ≥0∞} (hg : AEMeasurable g lam) (hgpos : ∀ᵐ x ∂(lam.restrict S), 0 < g x) :
    ∫⁻ x in S, g x ∂lam = if lam S = 0 then 0 else ∞ := by
  by_cases hS0 : lam S = 0
  · simp [hS0, Measure.restrict_eq_zero.mpr hS0]
  simp only [hS0, ↓reduceIte]
  let C : ℕ → Set X := fun n ↦ S ∩ {x | (n : ℝ≥0∞)⁻¹ ≤ hg.mk g x}
  have hCm (n : ℕ) : MeasurableSet (C n) :=
    hS.inter (measurableSet_le measurable_const hg.measurable_mk)
  have hCsub : ∀ᵐ x ∂(lam.restrict S), x ∈ ⋃ n, C n := by
    filter_upwards [hgpos, ae_restrict_of_ae hg.ae_eq_mk, ae_restrict_mem hS] with x hpos hmk hxS
    rw [hmk] at hpos
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    exact Set.mem_iUnion.mpr ⟨n, hxS, hn.le⟩
  have hS_ne : ∃ n, lam (C n) ≠ 0 := by
    by_contra! hnull
    have hsub : S ≤ᵐ[lam] ⋃ n, C n := (ae_restrict_iff' hS).mp hCsub
    have hunion : lam (⋃ n, C n) = 0 := measure_iUnion_null hnull
    exact hS0 (le_antisymm ((measure_mono_ae hsub).trans hunion.le) bot_le)
  obtain ⟨n, hn⟩ := hS_ne
  have hn_top : lam (C n) = ∞ := by
    by_contra hlt
    exact hn (hzero (C n) (hCm n) Set.inter_subset_left (lt_top_iff_ne_top.mpr hlt))
  have hposc : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  refine top_unique ?_
  calc
    (∞ : ℝ≥0∞) = (n : ℝ≥0∞)⁻¹ * lam (C n) := by rw [hn_top, ENNReal.mul_top hposc]
    _ ≤ ∫⁻ x in C n, hg.mk g x ∂lam := by
      simpa only [MeasureTheory.setLIntegral_const, MeasurableSet.univ, Measure.restrict_apply,
        Set.univ_inter] using setLIntegral_mono' (hCm n) fun x hx ↦ hx.2
    _ ≤ ∫⁻ x in S, hg.mk g x ∂lam := lintegral_mono_set Set.inter_subset_left
    _ = ∫⁻ x in S, g x ∂lam := setLIntegral_congr_fun_ae hS (hg.ae_eq_mk.mono fun _ hx _ ↦ hx.symm)

private theorem exists_measurable_zero_or_top_partition {lam : Measure X} {f : X → X}
    {j : X → ℝ≥0∞} (hf : Measurable f) (hff : Function.Involutive f)
    (hj : AEMeasurable j lam) (hlam : lam.map f = lam.withDensity j) :
    ∃ E : Set X, MeasurableSet E ∧ (∀ᵐ x ∂(lam.restrict Eᶜ), j (f x) * j x = 1) ∧
      ∀ C, MeasurableSet C → C ⊆ E → lam C < ∞ → lam C = 0 := by
  have h_ac : lam.map f ≪ lam := by
    rw [hlam]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hf_qmp : QuasiMeasurePreserving f lam lam := ⟨hf.aemeasurable, h_ac⟩
  have hlam_id : lam = lam.withDensity fun x ↦ j (f x) * j x := by
    calc
      lam = lam.map (f ∘ f) := by rw [hff.comp_self, Measure.map_id]
      _ = (lam.map f).map f := (Measure.map_map hf hf).symm
      _ = (lam.withDensity j).map f := by rw [hlam]
      _ = lam.withDensity fun x ↦ j (f x) * j x :=
        map_withDensity_of_involutive_eq_withDensity hf hff hj hlam hj
  let E : Set X := {x | hj.mk j (f x) * hj.mk j x ≠ 1}
  have hE : MeasurableSet E :=
    (((hj.measurable_mk.comp hf).mul hj.measurable_mk).eq measurable_const).setOf.compl
  refine ⟨E, hE, ?_, fun C hC hCE hCtop ↦ ?_⟩
  · filter_upwards [ae_restrict_of_ae hj.ae_eq_mk, ae_restrict_of_ae (hf_qmp.ae hj.ae_eq_mk),
      ae_restrict_mem hE.compl] with x hx hfx hxE
    rw [hx, hfx]
    exact not_not.mp hxE
  · have : IsFiniteMeasure (lam.restrict C) := ⟨by simpa using hCtop⟩
    have hwd : (lam.restrict C).withDensity (fun _ ↦ (1 : ℝ≥0∞)) =
        (lam.restrict C).withDensity fun x ↦ j (f x) * j x := by
      ext D hD
      rw [withDensity_apply _ hD, withDensity_apply _ hD, MeasureTheory.setLIntegral_const,
        Measure.restrict_apply hD, one_mul, Measure.restrict_restrict hD,
        ← withDensity_apply _ (hD.inter hC), ← hlam_id]
    have h1 := (withDensity_eq_iff_of_sigmaFinite aemeasurable_const
      ((hj.comp_quasiMeasurePreserving hf_qmp).mul hj).restrict).mp hwd
    have hnull : ∀ᵐ _ ∂(lam.restrict C), False := by
      filter_upwards [h1, ae_restrict_of_ae hj.ae_eq_mk,
        ae_restrict_of_ae (hf_qmp.ae hj.ae_eq_mk), ae_restrict_mem hC] with _x hx1 hxj hxfj hxC
      exact hCE hxC (by rw [← hxfj, ← hxj]; exact hx1.symm)
    simpa [hC] using ae_iff.mp hnull

private theorem setLIntegral_involutive_eq_on_top_part {lam : Measure X} {f : X → X}
    {p j : X → ℝ≥0∞} (hf : Measurable f) (hff : Function.Involutive f)
    (hp : AEMeasurable p lam) (hp_top : ∀ᵐ x ∂lam, p x ≠ ∞) (hj : AEMeasurable j lam)
    (hlam : lam.map f = lam.withDensity j) {E B : Set X} (hE : MeasurableSet E)
    (hB : MeasurableSet B) (hEzero : ∀ C, MeasurableSet C → C ⊆ E → lam C < ∞ → lam C = 0)
    (ha : Measurable fun x ↦ min 1 (p (f x) * j x / p x)) :
    ∫⁻ x in B ∩ E, (p * fun x ↦ min 1 (p (f x) * j x / p x)) (f x) * j x ∂lam =
      ∫⁻ x in B ∩ E, p x * min 1 (p (f x) * j x / p x) ∂lam := by
  set a : X → ℝ≥0∞ := fun x ↦ min 1 (p (f x) * j x / p x)
  have hf_qmp : QuasiMeasurePreserving f lam lam :=
    ⟨hf.aemeasurable, by rw [hlam]; exact MeasureTheory.withDensity_absolutelyContinuous _ _⟩
  have hj0 : ∀ᵐ x ∂lam, j x ≠ 0 := ae_ne_zero_of_involutive_map_eq_withDensity hf hff hj hlam
  let S : Set X := {x | 0 < hp.mk p x ∧ 0 < hp.mk p (f x)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hp.measurable_mk).inter
      (measurableSet_lt measurable_const (hp.measurable_mk.comp hf))
  rw [← lintegral_inter_add_sdiff (fun x ↦ (p * a) (f x) * j x) (B ∩ E) hS,
    ← lintegral_inter_add_sdiff (fun x ↦ p x * a x) (B ∩ E) hS]
  congr 1
  · have hposL : ∀ᵐ x ∂(lam.restrict (B ∩ E ∩ S)), 0 < (p * a) (f x) * j x := by
      filter_upwards [ae_restrict_of_ae hp.ae_eq_mk, ae_restrict_of_ae (hf_qmp.ae hp.ae_eq_mk),
        ae_restrict_of_ae (hf_qmp.ae hp_top), ae_restrict_of_ae hj0,
        ae_restrict_of_ae (hf_qmp.ae hj0), ae_restrict_mem ((hB.inter hE).inter hS)]
        with x hpx hpfx hpft hjx hjfx hx
      have h1 : 0 < p x := by simpa [hpx] using hx.2.1
      have h2 : 0 < p (f x) := by simpa [hpfx] using hx.2.2
      simp only [Pi.mul_apply, a, hff x, mul_min_one_div_eq_min hpft]
      exact ENNReal.mul_pos (lt_min h2 (ENNReal.mul_pos h1.ne' hjfx)).ne' hjx
    have hposR : ∀ᵐ x ∂(lam.restrict (B ∩ E ∩ S)), 0 < p x * a x := by
      filter_upwards [ae_restrict_of_ae hp.ae_eq_mk, ae_restrict_of_ae (hf_qmp.ae hp.ae_eq_mk),
        ae_restrict_of_ae hp_top, ae_restrict_of_ae hj0,
        ae_restrict_mem ((hB.inter hE).inter hS)] with x hpx hpfx hpt hjx hx
      have h1 : 0 < p x := by simpa [hpx] using hx.2.1
      have h2 : 0 < p (f x) := by simpa [hpfx] using hx.2.2
      simp only [a, mul_min_one_div_eq_min hpt]
      exact lt_min h1 (ENNReal.mul_pos h2.ne' hjx)
    have hsub : ∀ C, MeasurableSet C → C ⊆ B ∩ E ∩ S → lam C < ∞ → lam C = 0 :=
      fun C hC hCS hCt ↦
        hEzero C hC (hCS.trans (Set.inter_subset_left.trans Set.inter_subset_right)) hCt
    have hL : AEMeasurable (fun x ↦ (p * a) (f x) * j x) lam :=
      ((hp.mul ha.aemeasurable).comp_quasiMeasurePreserving hf_qmp).mul hj
    have hR : AEMeasurable (fun x ↦ p x * a x) lam := hp.mul ha.aemeasurable
    rw [setLIntegral_eq_ite_of_forall_lt_top_eq_zero ((hB.inter hE).inter hS) hsub hL hposL,
      setLIntegral_eq_ite_of_forall_lt_top_eq_zero ((hB.inter hE).inter hS) hsub hR hposR]
  · refine setLIntegral_congr_fun_ae ((hB.inter hE).diff hS) ?_
    filter_upwards [hp.ae_eq_mk, hf_qmp.ae hp.ae_eq_mk] with x hpx hpfx hx
    by_cases hpx0 : p x = 0
    · simp [a, hff x, hpx0]
    · have hpfx0 : p (f x) = 0 := by
        simpa [S, ← hpx, ← hpfx, pos_iff_ne_zero, hpx0] using hx.2
      simp [a, hff x, hpfx0]

/-- **Jacobian form for involutive proposals.** If `f` is a measurable involution with
`lam.map f = lam.withDensity j`, and `p` is `lam`-a.e. finite, then
`involutiveMetropolisHastings f fun x ↦ min 1 (p (f x) * j x / p x)` is reversible with respect to
`lam.withDensity p`. -/
theorem isReversible_involutiveMetropolisHastings_of_map_eq_withDensity {lam : Measure X}
    {f : X → X} {p j : X → ℝ≥0∞} (hf : Measurable f)
    (hff : Function.Involutive f) (hp : AEMeasurable p lam) (hp_top : ∀ᵐ x ∂lam, p x ≠ ∞)
    (hj : AEMeasurable j lam) (hlam : lam.map f = lam.withDensity j) :
    (involutiveMetropolisHastings f fun x ↦ min 1 (p (f x) * j x / p x)).IsReversible
      (lam.withDensity p) := by
  set a : X → ℝ≥0∞ := fun x ↦ min 1 (p (f x) * j x / p x)
  by_cases ha : Measurable a
  swap
  · rw [involutiveMetropolisHastings_of_not_measurable_right _ ha]
    intro A B hA hB
    simp [id_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB,
      setLIntegral_indicator hA, setLIntegral_indicator hB, Set.inter_comm]
  rw [isReversible_involutiveMetropolisHastings_iff hf hff ha,
    ← withDensity_mul₀ hp ha.aemeasurable,
    map_withDensity_of_involutive_eq_withDensity hf hff hj hlam (hp.mul ha.aemeasurable)]
  have hf_qmp : QuasiMeasurePreserving f lam lam :=
    ⟨hf.aemeasurable, by rw [hlam]; exact MeasureTheory.withDensity_absolutelyContinuous _ _⟩
  obtain ⟨E, hE, hEc, hEzero⟩ := exists_measurable_zero_or_top_partition hf hff hj hlam
  ext B hB
  rw [withDensity_apply _ hB, withDensity_apply _ hB,
    ← lintegral_inter_add_sdiff (fun x ↦ (p * a) (f x) * j x) B hE,
    ← lintegral_inter_add_sdiff (p * a) B hE]
  congr 1
  · exact setLIntegral_involutive_eq_on_top_part hf hff hp hp_top hj hlam hE hB hEzero ha
  · refine lintegral_congr_ae ?_
    have hEcB : ∀ᵐ x ∂(lam.restrict (B \ E)), j (f x) * j x = 1 :=
      ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.2) hEc
    filter_upwards [ae_restrict_of_ae hp_top, ae_restrict_of_ae (hf_qmp.ae hp_top), hEcB]
      with x hpx hpfx hjx
    simp only [Pi.mul_apply, a, hff x]
    rw [mul_min_one_div_eq_min hpfx, mul_min_one_div_eq_min hpx, min_mul, mul_assoc, hjx, mul_one,
      min_comm]

/-- **Measure-preserving form for involutive proposals.** If `f` is a measure-preserving
involution of `lam` and `p` is `lam`-a.e. finite, then
`involutiveMetropolisHastings f fun x ↦ min 1 (p (f x) / p x)` is reversible with respect to
`lam.withDensity p`. -/
theorem isReversible_involutiveMetropolisHastings_of_measurePreserving {lam : Measure X}
    {f : X → X} {p : X → ℝ≥0∞} (hf : MeasurePreserving f lam lam)
    (hff : Function.Involutive f) (hp : AEMeasurable p lam) (hp_top : ∀ᵐ x ∂lam, p x ≠ ∞) :
    (involutiveMetropolisHastings f fun x ↦ min 1 (p (f x) / p x)).IsReversible
      (lam.withDensity p) := by
  have h := isReversible_involutiveMetropolisHastings_of_map_eq_withDensity
    hf.measurable hff hp hp_top aemeasurable_const
    (hf.map_eq.trans MeasureTheory.withDensity_one.symm)
  convert h using 2
  simp [mul_one]

end InvolutiveMetropolisHastings

section DifferentiableInvolutiveMetropolisHastings

/-- **Differentiable Jacobian form for involutive proposals.** If `f` is a differentiable
involution on a finite-dimensional real normed space `E` with an additive Haar measure `μ`, and `p`
is `μ`-a.e. finite, then the Metropolis–Hastings kernel with acceptance probability
`min 1 (p (f x) * ENNReal.ofReal |(fderiv ℝ f x).det| / p x)` is reversible with respect to
`μ.withDensity p`. -/
theorem isReversible_involutiveMetropolisHastings_of_differentiable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ] {f : E → E} {p : E → ℝ≥0∞}
    (hf : Differentiable ℝ f) (hff : Function.Involutive f) (hp : AEMeasurable p μ)
    (hp_top : ∀ᵐ x ∂μ, p x ≠ ∞) :
    (involutiveMetropolisHastings f fun x ↦
        min 1 (p (f x) * ENNReal.ofReal |(fderiv ℝ f x).det| / p x)).IsReversible
      (μ.withDensity p) := by
  have hj : AEMeasurable (fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|) μ := by
    simpa only [Measure.restrict_univ] using
      aemeasurable_ofReal_abs_det_fderivWithin μ .univ fun x _ ↦
        (hf x).hasFDerivAt.hasFDerivWithinAt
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
  exact isReversible_involutiveMetropolisHastings_of_map_eq_withDensity
    hf.continuous.measurable hff hp hp_top hj hlam

end DifferentiableInvolutiveMetropolisHastings

end ProbabilityTheory.Kernel
