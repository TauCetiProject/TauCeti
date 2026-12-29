/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Invariance
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Measure.WithDensity.Involutive
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.WithDensity

/-!
# Metropolis–Hastings kernels on measurable spaces

Given a proposal kernel and an acceptance function, `Kernel.metropolisHastings` uses
`Kernel.withDensity` for accepted proposals and puts the remaining mass at the current state.
The result is Markov exactly when the accepted mass is at most one at each state. Reversibility
is equivalent to reversibility of the accepted part for any reference measure. On disjoint
source and destination sets the rejection part contributes no mass.

With a deterministic proposal `f` and acceptance weights `a`, the kernel
`Kernel.deterministicMetropolisHastings f a` is the Metropolis–Hastings kernel of the proposal
`Kernel.id.map f`. For a measurable `f` and measurable `a`, it puts the mass `a x` at `f x` and
the truncated remaining mass `1 - a x` at `x`; if moreover `a ≤ 1`, it moves from `x` to `f x`
with probability `a x` and otherwise stays at `x`. When `f` is a measurable
involution and `a` is measurable, this kernel is reversible with respect to `π` exactly when
`π.withDensity a` is invariant under `f`. If `f` maps a σ-finite reference measure `lam` to
`lam.withDensity j`, the acceptance probability `min 1 (p (f x) * j x / p x)` makes the kernel
reversible with respect to `lam.withDensity p` for every measurable `p` with finite values; no
normalization of `p` is assumed. For a map preserving `lam` the Jacobian factor `j` is `1`; for a
differentiable involution of a finite-dimensional real normed space with an additive Haar measure
it is the absolute value of the determinant of the derivative, treated in
`TauCeti.Probability.Kernel.Metropolis.Hastings.Jacobian`. These are the kernels of samplers built
from a volume-preserving involution of phase space, such as Hamiltonian Monte Carlo.

## Main statements

* `ProbabilityTheory.Kernel.metropolisHastings_apply_of_eq_dirac`: the law of one step from a state
  with a deterministic proposal.
* `ProbabilityTheory.Kernel.isReversible_metropolisHastings_iff`: a Metropolis–Hastings kernel
  is reversible exactly when its accepted part is.
* `ProbabilityTheory.Kernel.isReversible_deterministicMetropolisHastings_iff`: for an involutive
  proposal, reversibility is invariance of the target weighted by the acceptance probability.
* `ProbabilityTheory.Kernel.isReversible_deterministicMetropolisHastings_of_map_eq_withDensity`:
  the acceptance probability with a Jacobian factor makes the kernel reversible.
* `ProbabilityTheory.Kernel.isReversible_deterministicMetropolisHastings_of_measurePreserving`:
  the Jacobian factor `1` for a measure-preserving involution.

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

/-- The integral of a measurable function against the Metropolis–Hastings kernel: the accepted
proposals, and the value at the current state weighted by the rejection probability. -/
theorem lintegral_metropolisHastings (Q : Kernel X X) [IsSFiniteKernel Q] {a : X → X → ℝ≥0∞}
    (ha : Measurable (Function.uncurry a)) (x : X) {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂Q.metropolisHastings a x =
      ∫⁻ y, a x y * F y ∂Q x + (1 - ∫⁻ y, a x y ∂Q x) * F x := by
  rw [metropolisHastings_apply, lintegral_add_measure, lintegral_withDensity _ ha _ hF,
    lintegral_smul_measure, lintegral_dirac' _ hF, Kernel.withDensity_apply' _ ha,
    setLIntegral_univ, smul_eq_mul]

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

/-- If nothing is proposed, the chain stays at the current state. -/
@[simp]
theorem zero_metropolisHastings (a : X → X → ℝ≥0∞) :
    (0 : Kernel X X).metropolisHastings a = Kernel.id := by
  by_cases ha : Measurable (Function.uncurry a)
  · ext x : 1
    simp [metropolisHastings_apply, Kernel.withDensity_apply _ ha, id_apply]
  · exact metropolisHastings_of_not_measurable _ ha

/-- If the proposal from `x` is the point `y`, the chain moves to `y` with weight `a x y` and stays
at `x` with the truncated remaining weight `1 - a x y`. -/
theorem metropolisHastings_apply_of_eq_dirac (Q : Kernel X X) [IsSFiniteKernel Q]
    {a : X → X → ℝ≥0∞} (ha : Measurable (Function.uncurry a)) {x y : X}
    (hQ : Q x = Measure.dirac y) :
    Q.metropolisHastings a x = a x y • Measure.dirac y + (1 - a x y) • Measure.dirac x := by
  simp [metropolisHastings_apply, Kernel.withDensity_apply _ ha, hQ,
    dirac_withDensity' ha.of_uncurry_left]

/-- If the current state is proposed, with acceptance weight at most one, the chain stays there. -/
theorem metropolisHastings_id {a : X → X → ℝ≥0∞} (ha : ∀ x, a x x ≤ 1) :
    (Kernel.id : Kernel X X).metropolisHastings a = Kernel.id := by
  by_cases hmeas : Measurable (Function.uncurry a)
  · ext x : 1
    rw [metropolisHastings_apply_of_eq_dirac _ hmeas (id_apply x), ← add_smul,
      add_tsub_cancel_of_le (ha x), one_smul, id_apply]
  · exact metropolisHastings_of_not_measurable _ hmeas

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

/-- A proposal kernel whose laws have mass at most one and acceptance weights at most one give a
Markov kernel. -/
theorem isMarkovKernel_metropolisHastings_of_apply_univ_le_one (Q : Kernel X X) [IsSFiniteKernel Q]
    (hQ : ∀ x, Q x univ ≤ 1) {a : X → X → ℝ≥0∞} (ha : ∀ x y, a x y ≤ 1) :
    IsMarkovKernel (Q.metropolisHastings a) := by
  rw [isMarkovKernel_metropolisHastings_iff]
  intro x
  by_cases hmeas : Measurable (Function.uncurry a)
  · rw [Kernel.withDensity_apply' _ hmeas, setLIntegral_univ]
    exact (lintegral_mono (ha x)).trans (by simpa using hQ x)
  · simp [withDensity_of_not_measurable _ hmeas]

/-- A proposal kernel that is Markov or zero and acceptance weights at most one give a Markov
kernel. -/
theorem isMarkovKernel_metropolisHastings (Q : Kernel X X) [IsZeroOrMarkovKernel Q]
    {a : X → X → ℝ≥0∞} (ha : ∀ x y, a x y ≤ 1) : IsMarkovKernel (Q.metropolisHastings a) :=
  Q.isMarkovKernel_metropolisHastings_of_apply_univ_le_one (fun _ ↦ prob_le_one) ha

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

/-- The Metropolis–Hastings kernel with the deterministic proposal `f` and acceptance weights `a`.
For a measurable `f` and measurable `a` with `a ≤ 1`, from `x` it proposes `f x`, accepts it with
probability `a x`, and otherwise stays at `x`. The intended proposals are measurable involutions, as
in Hamiltonian Monte Carlo. -/
noncomputable def deterministicMetropolisHastings (f : X → X) (a : X → ℝ≥0∞) : Kernel X X :=
  (Kernel.id.map f).metropolisHastings fun x _ ↦ a x

/-- The deterministic-proposal kernel is the Metropolis–Hastings kernel of the proposal
`Kernel.id.map f` with acceptance weight `a x` at `x`. -/
theorem deterministicMetropolisHastings_def (f : X → X) (a : X → ℝ≥0∞) :
    deterministicMetropolisHastings f a = (Kernel.id.map f).metropolisHastings fun x _ ↦ a x :=
  (rfl)

/-- If every proposal is rejected, the deterministic-proposal kernel stays at the current
state. -/
@[simp]
theorem deterministicMetropolisHastings_zero (f : X → X) :
    deterministicMetropolisHastings f 0 = Kernel.id := by
  rw [deterministicMetropolisHastings_def]
  exact metropolisHastings_zero _

variable {f : X → X} {a : X → ℝ≥0∞}

/-- If every proposal is accepted, the deterministic-proposal kernel moves to `f x`. -/
@[simp]
theorem deterministicMetropolisHastings_one (hf : Measurable f) :
    deterministicMetropolisHastings f 1 = Kernel.deterministic f hf := by
  have := IsMarkovKernel.map Kernel.id hf
  rw [deterministicMetropolisHastings_def, ← Kernel.id_map hf]
  exact metropolisHastings_one _

/-- The accepted part of the deterministic-proposal kernel puts the mass `a x` at `f x`. -/
private theorem withDensity_id_map_apply (hf : Measurable f) (ha : Measurable a) (x : X) :
    (Kernel.id.map f).withDensity (fun x _ ↦ a x) x = a x • Measure.dirac (f x) := by
  rw [withDensity_apply_eq_smul _ ha, Kernel.id_map hf, deterministic_apply]

/-- From `x`, the deterministic-proposal kernel moves to `f x` with weight `a x` and stays at `x`
with the truncated remaining weight `1 - a x`. -/
theorem deterministicMetropolisHastings_apply (hf : Measurable f) (ha : Measurable a) (x : X) :
    deterministicMetropolisHastings f a x =
      a x • Measure.dirac (f x) + (1 - a x) • Measure.dirac x := by
  rw [deterministicMetropolisHastings_def]
  exact metropolisHastings_apply_of_eq_dirac (a := fun x _ ↦ a x) _ (ha.comp measurable_fst)
    (by rw [Kernel.id_map hf, deterministic_apply])

/-- If the proposal map is not measurable, the chain stays at the current state. -/
@[simp]
theorem deterministicMetropolisHastings_of_not_measurable (hf : ¬ Measurable f) (a : X → ℝ≥0∞) :
    deterministicMetropolisHastings f a = Kernel.id := by
  rw [deterministicMetropolisHastings_def]
  simp only [Kernel.map_of_not_measurable _ hf, zero_metropolisHastings]

/-- If the acceptance weights are not measurable, the chain stays at the current state. -/
@[simp]
theorem deterministicMetropolisHastings_of_not_measurable_weight (f : X → X)
    (ha : ¬ Measurable a) : deterministicMetropolisHastings f a = Kernel.id := by
  rw [deterministicMetropolisHastings_def]
  exact metropolisHastings_of_not_measurable _ fun h ↦
    ha (h.comp (measurable_id.prodMk measurable_id))

/-- Acceptance weights at most one give a Markov kernel, for every proposal map. -/
theorem isMarkovKernel_deterministicMetropolisHastings (ha : ∀ x, a x ≤ 1) :
    IsMarkovKernel (deterministicMetropolisHastings f a) := by
  rw [deterministicMetropolisHastings_def]
  exact isMarkovKernel_metropolisHastings _ fun x _ ↦ ha x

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
  have hpa (x : X) : p x * min 1 (p (f x) * j x / p x) = min (p x) (p (f x) * j x) :=
    ENNReal.mul_min_one_div (hp_top x) _
  rw [isReversible_deterministicMetropolisHastings_iff hf hff ha,
    ← MeasureTheory.withDensity_mul _ hp ha,
    Measure.map_withDensity_of_involutive hf.aemeasurable hff hj.aemeasurable hlam
      (hp.mul ha).aemeasurable]
  refine MeasureTheory.withDensity_congr_ae ?_
  filter_upwards [hjj] with x hx
  -- The Jacobian factors cancel in the second argument of the minimum.
  have hcancel : j x * (p x * j (f x)) = p x := by
    rw [mul_left_comm, hx, mul_one]
  simp only [Pi.mul_apply, hpa]
  simp only [hff x, mul_min, hcancel]
  ac_rfl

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
      (lam.withDensity p) :=
  isReversible_deterministicMetropolisHastings_of_ae_mul_eq_one hf hff hj hlam
    (Measure.ae_mul_comp_eq_one_of_involutive hf.aemeasurable hff hj.aemeasurable hlam) hp hp_top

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

end ProbabilityTheory.Kernel
