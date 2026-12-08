/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Kernel.Invariance

/-!
# Metropolis–Hastings kernels on measurable spaces

Given a proposal kernel and an acceptance function, `Kernel.metropolisHastings` uses
`Kernel.withDensity` for accepted proposals and puts the remaining mass at the current state.
The result is Markov exactly when the accepted mass is at most one at each state. Reversibility
is equivalent to reversibility of the accepted part for any reference measure. On disjoint
source and destination sets the rejection part contributes no mass.

With a deterministic proposal, `Kernel.deterministicMetropolisHastings f a` moves from `x` to `f x`
with probability `a x` and otherwise stays at `x`. When `f` is a measurable involution, this kernel
is reversible with respect to `π` exactly when `π.withDensity a` is invariant under `f`. If `f`
maps a σ-finite reference measure `lam` to `lam.withDensity j`, the acceptance probability
`min 1 (p (f x) * j x / p x)` makes the kernel reversible with respect to `lam.withDensity p` for
every measurable `p` with finite values; no normalization of `p` is assumed. For a map preserving
`lam` the Jacobian factor `j` is `1`, and for a differentiable involution of a finite-dimensional
real normed space with an additive Haar measure it is the absolute value of the determinant of the
derivative. These are the kernels of samplers built from a
volume-preserving involution of phase space, such as Hamiltonian Monte Carlo.

## Main statements

* `ProbabilityTheory.Kernel.isReversible_metropolisHastings_iff`: a Metropolis–Hastings kernel
  is reversible exactly when its accepted part is.
* `ProbabilityTheory.Kernel.isReversible_deterministicMetropolisHastings_iff`: for an involutive
  proposal, reversibility is invariance of the target weighted by the acceptance probability.
* `ProbabilityTheory.Kernel.isReversible_deterministicMetropolisHastings_of_map_eq_withDensity`:
  the acceptance probability with a Jacobian factor makes the kernel reversible.
* `ProbabilityTheory.Kernel.isReversible_deterministicMetropolisHastings_of_measurePreserving` and
  `ProbabilityTheory.Kernel.isReversible_deterministicMetropolisHastings_of_differentiable`: the
  Jacobian factor for a measure-preserving involution and for a differentiable involution.

## References

* L. Tierney, *A note on Metropolis-Hastings kernels for general state spaces*,
  Ann. Appl. Probab. 8 (1998), §§1–2, equations (1)–(3), and §2, special case 2.
* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numer. 27 (2018), §5, equation (5.6) and Proposition 5.1.
* K. Neklyudov, M. Welling, E. Egorov and D. Vetrov, *Involutive MCMC: a unifying framework*,
  ICML 2020, Proposition 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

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

/-! ### Deterministic proposals -/

/-- The Metropolis–Hastings kernel with the deterministic proposal `f`: from `x` it proposes
`f x`, accepts it with weight `a x`, and otherwise stays at `x`. The intended proposals are
measurable involutions, as in Hamiltonian Monte Carlo. -/
noncomputable def deterministicMetropolisHastings (f : X → X) (a : X → ℝ≥0∞) : Kernel X X :=
  (Kernel.id.map f).metropolisHastings fun x _ ↦ a x

/-- The deterministic-proposal kernel is the Metropolis–Hastings kernel of the proposal
`Kernel.id.map f` with acceptance weight `a x` at `x`. -/
theorem deterministicMetropolisHastings_def (f : X → X) (a : X → ℝ≥0∞) :
    deterministicMetropolisHastings f a = (Kernel.id.map f).metropolisHastings fun x _ ↦ a x :=
  (rfl)

variable {f : X → X} {a : X → ℝ≥0∞}

/-- The accepted part of the deterministic-proposal kernel puts the mass `a x` at `f x`. -/
private theorem withDensity_id_map_apply (hf : Measurable f) (ha : Measurable a) (x : X) :
    (Kernel.id.map f).withDensity (fun x _ ↦ a x) x = a x • Measure.dirac (f x) := by
  rw [Kernel.withDensity_apply (f := fun x (_ : X) ↦ a x) _ (ha.comp measurable_fst),
    Kernel.id_map hf, deterministic_apply, withDensity_const]

/-- From `x`, the deterministic-proposal kernel moves to `f x` with weight `a x` and stays at `x`
with the truncated remaining weight `1 - a x`. -/
theorem deterministicMetropolisHastings_apply (hf : Measurable f) (ha : Measurable a) (x : X) :
    deterministicMetropolisHastings f a x =
      a x • Measure.dirac (f x) + (1 - a x) • Measure.dirac x := by
  simp [deterministicMetropolisHastings_def, metropolisHastings_apply,
    withDensity_id_map_apply hf ha]

/-- Acceptance weights at most one give a Markov kernel, for every proposal map. -/
theorem isMarkovKernel_deterministicMetropolisHastings (ha : ∀ x, a x ≤ 1) :
    IsMarkovKernel (deterministicMetropolisHastings f a) := by
  by_cases hf : Measurable f
  · have := IsMarkovKernel.map Kernel.id hf
    exact isMarkovKernel_metropolisHastings _ fun x _ ↦ ha x
  · rw [deterministicMetropolisHastings_def, isMarkovKernel_metropolisHastings_iff]
    intro x
    by_cases hmeas : Measurable (Function.uncurry fun x (_ : X) ↦ a x)
    · simp [Kernel.withDensity_apply _ hmeas, Kernel.map_of_not_measurable _ hf]
    · simp [withDensity_of_not_measurable _ hmeas]

/-- **Involutive Metropolis–Hastings.** For a measurable involution `f` and measurable
acceptance probabilities `a`, the deterministic-proposal kernel is reversible with respect to a
measure `π` exactly when `π` weighted by `a` is invariant under `f`. No finiteness of `π` is
needed. -/
theorem isReversible_deterministicMetropolisHastings_iff (hf : Measurable f)
    (hff : Function.Involutive f) (ha : Measurable a) (π : Measure X) :
    (deterministicMetropolisHastings f a).IsReversible π ↔
      (π.withDensity a).map f = π.withDensity a := by
  -- The accepted flow from `A` to `B` is the weighted mass of `A ∩ f ⁻¹' B`.
  have flow {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫⁻ x in A, (Kernel.id.map f).withDensity (fun x _ ↦ a x) x B ∂π =
        π.withDensity a (A ∩ f ⁻¹' B) := by
    rw [withDensity_apply _ (hA.inter (hf hB)), inter_comm, ← setLIntegral_indicator (hf hB)]
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    by_cases hx : f x ∈ B <;>
      simp [withDensity_id_map_apply hf ha, Measure.dirac_apply' _ hB, hx]
  rw [deterministicMetropolisHastings_def, isReversible_metropolisHastings_iff]
  constructor
  · intro h
    ext B hB
    have hflow := h MeasurableSet.univ hB
    rw [flow .univ hB, flow hB .univ] at hflow
    simpa [Measure.map_apply hf hB] using hflow
  · intro h A B hA hB
    have hpre : A ∩ f ⁻¹' B = f ⁻¹' (B ∩ f ⁻¹' A) := by
      rw [preimage_inter, hff.preimage A, inter_comm]
    rw [flow hA hB, flow hB hA, hpre, ← Measure.map_apply hf (hB.inter (hf hA)), h]

/-- Pushing a density forward along an involution `f` that maps `lam` to `lam.withDensity j`
composes the density with `f` and multiplies it by the Jacobian factor `j`. -/
private theorem map_withDensity_of_involutive {lam : Measure X} {j φ : X → ℝ≥0∞}
    (hf : Measurable f) (hff : Function.Involutive f) (hj : Measurable j)
    (hlam : lam.map f = lam.withDensity j) (hφ : Measurable φ) :
    (lam.withDensity φ).map f = lam.withDensity fun x ↦ j x * φ (f x) := by
  calc (lam.withDensity φ).map f = (lam.withDensity ((φ ∘ f) ∘ f)).map f := by
        rw [Function.comp_assoc, hff.comp_self, Function.comp_id]
    _ = (lam.withDensity j).withDensity (φ ∘ f) := by
        rw [Measure.map_withDensity_comp hf.aemeasurable (hφ.comp hf).aemeasurable, hlam]
    _ = lam.withDensity fun x ↦ j x * φ (f x) :=
        (MeasureTheory.withDensity_mul _ hj (hφ.comp hf)).symm

/-- The Jacobian form of involutive Metropolis–Hastings, assuming that the Jacobian factors at
`x` and `f x` multiply to one almost everywhere. -/
private theorem isReversible_deterministicMetropolisHastings_of_ae_mul_eq_one
    {lam : Measure X} {j p : X → ℝ≥0∞} (hf : Measurable f) (hff : Function.Involutive f)
    (hj : Measurable j) (hlam : lam.map f = lam.withDensity j)
    (hjj : ∀ᵐ x ∂lam, j x * j (f x) = 1) (hp : Measurable p) (hp_top : ∀ x, p x ≠ ∞) :
    (deterministicMetropolisHastings f fun x ↦ min 1 (p (f x) * j x / p x)).IsReversible
      (lam.withDensity p) := by
  have ha : Measurable fun x ↦ min 1 (p (f x) * j x / p x) := by fun_prop
  -- The weighted target has density `min (p x) (p (f x) * j x)`.
  have hpa (x : X) : p x * min 1 (p (f x) * j x / p x) = min (p x) (p (f x) * j x) := by
    rcases eq_or_ne (p x) 0 with h0 | h0
    · simp [h0]
    · rw [mul_min, mul_one, ENNReal.mul_div_cancel h0 (hp_top x)]
  rw [isReversible_deterministicMetropolisHastings_iff hf hff ha,
    ← MeasureTheory.withDensity_mul _ hp ha,
    map_withDensity_of_involutive hf hff hj hlam (hp.mul ha)]
  refine MeasureTheory.withDensity_congr_ae ?_
  filter_upwards [hjj] with x hx
  simp only [Pi.mul_apply, hpa]
  rw [hff x, mul_min, mul_left_comm (j x) (p x), hx, mul_one, mul_comm (j x), min_comm]

/-- **Involutive Metropolis–Hastings with a Jacobian factor.** Let a measurable involution `f`
map the σ-finite measure `lam` to `lam.withDensity j`. For a measurable density `p` with finite
values, accepting the proposal `f x` with probability `min 1 (p (f x) * j x / p x)` gives a kernel
that is reversible with respect to `lam.withDensity p`. The density `p` need not be
normalized. -/
theorem isReversible_deterministicMetropolisHastings_of_map_eq_withDensity {lam : Measure X}
    [SigmaFinite lam] {j p : X → ℝ≥0∞} (hf : Measurable f) (hff : Function.Involutive f)
    (hj : Measurable j) (hlam : lam.map f = lam.withDensity j) (hp : Measurable p)
    (hp_top : ∀ x, p x ≠ ∞) :
    (deterministicMetropolisHastings f fun x ↦ min 1 (p (f x) * j x / p x)).IsReversible
      (lam.withDensity p) := by
  refine isReversible_deterministicMetropolisHastings_of_ae_mul_eq_one hf hff hj hlam ?_ hp
    hp_top
  -- Applying `f` twice gives back `lam`, so `lam.withDensity (j * j ∘ f) = lam`.
  have h : lam.withDensity 1 = lam.withDensity fun x ↦ j x * j (f x) := by
    rw [MeasureTheory.withDensity_one, ← map_withDensity_of_involutive hf hff hj hlam hj, ← hlam,
      Measure.map_map hf hf, hff.comp_self, Measure.map_id]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite aemeasurable_const (by fun_prop)).1 h]
    with x hx
  exact hx.symm

/-- **Involutive Metropolis–Hastings for a measure-preserving involution.** If a measurable
involution `f` preserves `lam`, then for a measurable density `p` with finite values, accepting the
proposal `f x` with probability `min 1 (p (f x) / p x)` gives a kernel that is reversible with
respect to `lam.withDensity p`. -/
theorem isReversible_deterministicMetropolisHastings_of_measurePreserving {lam : Measure X}
    {p : X → ℝ≥0∞} (hf : MeasurePreserving f lam lam) (hff : Function.Involutive f)
    (hp : Measurable p) (hp_top : ∀ x, p x ≠ ∞) :
    (deterministicMetropolisHastings f fun x ↦ min 1 (p (f x) / p x)).IsReversible
      (lam.withDensity p) := by
  simpa using isReversible_deterministicMetropolisHastings_of_ae_mul_eq_one (j := 1)
    hf.measurable hff measurable_const (by rw [hf.map_eq, MeasureTheory.withDensity_one])
    (by simp) hp hp_top

section Differentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Involutive Metropolis–Hastings for a differentiable involution.** Let `f` be a
differentiable involution of a finite-dimensional real normed space and `μ` an additive Haar
measure. For a measurable density `p` with finite values, accepting the proposal `f x` with
probability `min 1 (p (f x) * |det (f' x)| / p x)`, where `f'` is the derivative of `f`, gives a
kernel that is reversible with respect to `μ.withDensity p`. -/
theorem isReversible_deterministicMetropolisHastings_of_differentiable (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → E} {p : E → ℝ≥0∞} (hfd : Differentiable ℝ f)
    (hff : Function.Involutive f) (hp : Measurable p) (hp_top : ∀ x, p x ≠ ∞) :
    (deterministicMetropolisHastings f fun x ↦
      min 1 (p (f x) * ENNReal.ofReal |(fderiv ℝ f x).det| / p x)).IsReversible
        (μ.withDensity p) := by
  have hf : Measurable f := hfd.continuous.measurable
  refine isReversible_deterministicMetropolisHastings_of_map_eq_withDensity hf hff
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)))) ?_ hp hp_top
  -- The change of variables formula gives `(μ.withDensity j).map f = μ`; apply `f` once more.
  have h := map_withDensity_abs_det_fderiv_eq_addHaar μ nullMeasurableSet_univ
    (fun x _ ↦ (hfd x).hasFDerivAt.hasFDerivWithinAt) hff.injective.injOn
  rw [Measure.restrict_univ, image_univ, hff.surjective.range_eq, Measure.restrict_univ] at h
  conv_lhs => rw [← h]
  rw [Measure.map_map hf hf, hff.comp_self, Measure.map_id]

end Differentiable

end ProbabilityTheory.Kernel
