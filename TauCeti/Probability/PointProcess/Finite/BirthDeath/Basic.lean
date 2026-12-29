/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.Kernel.Metropolis.Hastings
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
public import TauCeti.Probability.PointProcess.Finite.Stability
public import TauCeti.Probability.Process.EmpiricalMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Graph
import TauCeti.Probability.PointProcess.Finite.JointMeasurability

/-!
# The birth–death Metropolis–Hastings kernel on finite configurations

Let `W` be a window of a measure space `(S, μ)`, let `φ : S → ℝ≥0` have the integral `c` over `W`,
and let `0 ≤ p ≤ 1`. The birth–death proposal from a finite configuration `x` adds, with probability
`p`, a point with density `φ / c` on `W`; otherwise it removes a uniformly chosen point of `x`, or
stays at `∅`. For an unnormalised density `h` of the target against the Poisson reference law, a
birth `x → x ∪ {ξ}` is accepted with probability

  `min 1 (h (x ∪ {ξ}) (1 - p) c / (h x φ ξ p (n(x) + 1)))`,

a death `x → x ∖ {η}` with probability `min 1 (h (x ∖ {η}) φ η p n(x) / (h x (1 - p) c))`, and every
move from a configuration with `h x = 0`. In statistical mechanics this is the algorithm of
grand canonical Monte Carlo, with particle insertions and deletions.

`TauCeti.birthDeathKernel μ W φ p h Q` is the Metropolis–Hastings kernel
`ProbabilityTheory.Kernel.metropolisHastings` for this acceptance probability and a proposal
kernel `Q`. The results hold for every `Q` whose value at each `x` is
`birthDeathProposal μ W φ p x`; `TauCeti.birthDeathProposalKernel` is one. Both measurability
statements matter: a proposal which is not measurable in `x` is not a kernel, and if the acceptance
were not jointly measurable, the Metropolis–Hastings kernel would be the identity.

Configurations carry `TauCeti.configMeasurableSpace`. The point space is countably separated, for
example a Polish space with its Borel `σ`-algebra.

## Main definitions

* `TauCeti.birthDeathProposal μ W φ p x`: the law of the proposed configuration.
* `TauCeti.birthDeathAcceptance μ W φ p h x y`: the acceptance probability of the move `x → y`.
* `TauCeti.birthDeathKernel μ W φ p h Q`: the Metropolis–Hastings kernel.
* `TauCeti.IsBirthDeathSetting μ W φ p h`: the standing hypotheses on the window, the birth
  density, the target and the birth probability.
* `TauCeti.birthDeathProposalKernel`: the proposal as a kernel, Markov if `0 < ∫_W φ dμ < ∞` and
  `p ≤ 1` (`TauCeti.isMarkovKernel_birthDeathProposalKernel`).

## Main results

* `TauCeti.lintegral_birthDeathProposal`: integrals against the proposal, for a birth density that
  is almost everywhere measurable on the window.
* `TauCeti.birthDeathAcceptance_insert`, `TauCeti.birthDeathAcceptance_erase`: the acceptance
  probabilities of a birth and of a death.
* `TauCeti.isMarkovKernel_birthDeathKernel`: the kernel is Markov if the proposal kernel is Markov
  or zero. `TauCeti.isMarkovKernel_birthDeathKernel_of_apply_eq`: it is Markov for the birth–death
  proposal if `p ≤ 1`, without conditions on `∫_W φ dμ`.
* `TauCeti.birthDeathKernel_apply_of_eq_zero`: from a configuration of density zero the kernel
  moves by the proposal.
* `TauCeti.measurable_birthDeathProposal`, `TauCeti.isProbabilityMeasure_birthDeathProposal`,
  `TauCeti.measurable_birthDeathAcceptance`: the proposal is a measurable family of probability
  measures and the acceptance probability is jointly measurable. `TauCeti.birthDeath_measurable`
  collects the three statements under the standing hypotheses.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman and Hall/CRC, 2004, Algorithm 7.4 and Remark 7.6.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, Chapman and
  Hall/CRC, 2019, Theorem 4.5.

Counterparts for a real-valued transition operator, `birthDeath_irreducible` and
`birthDeath_aperiodic`, are proved in `MSSS/GibbsPointProcesses/BirthDeath.lean` of B. Braams,
`lean-MSSS` (https://github.com/bjbraams/lean-MSSS).
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] [DecidableEq S]

/-- The **birth–death proposal** from the configuration `x`: with probability `p` add a point with
density `φ / c` on `W`, where `c = ∫_W φ dμ`; otherwise remove a uniformly chosen point of `x`, or
stay at `∅`. -/
def birthDeathProposal (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0) (x : Finset S) :
    Measure (Finset S) :=
  (p : ℝ≥0∞) • ((μ.restrict W).weighted φ).map (fun ξ ↦ insert ξ x) +
    ((1 - p : ℝ≥0) : ℝ≥0∞) • if x = ∅ then Measure.dirac ∅
      else (empiricalFiniteMeasure fun η : x ↦ x.erase η : Measure (Finset S))

/-- Unfolds `TauCeti.birthDeathProposal`. -/
theorem birthDeathProposal_def (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0)
    (x : Finset S) :
    birthDeathProposal μ W φ p x =
      (p : ℝ≥0∞) • ((μ.restrict W).weighted φ).map (fun ξ ↦ insert ξ x) +
        ((1 - p : ℝ≥0) : ℝ≥0∞) • if x = ∅ then Measure.dirac ∅
          else (empiricalFiniteMeasure fun η : x ↦ x.erase η : Measure (Finset S)) :=
  (rfl)

/-- The **birth–death acceptance probability** of the move `x → y`: the minimum of `1` and the
ratio `h y (1 - p) c / (h x φ ξ p (n(x) + 1))` if `y` is `x` with a point `ξ` added, and of `1` and
`h y φ η p n(x) / (h x (1 - p) c)` if `y` is `x` with a point `η` removed, where `c = ∫_W φ dμ`.
All other moves are accepted, and so are all moves from a configuration with `h x = 0`. The only
other move that is ever proposed is to stay at `x`: at `∅`, or when the proposed point already lies
in `x`, which has probability zero if `μ` has no atoms in `W`. -/
def birthDeathAcceptance (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0)
    (h : Finset S → ℝ≥0) (x y : Finset S) : ℝ≥0∞ :=
  if h x = 0 then 1
  else if x ⊆ y ∧ (y \ x).card = 1 then
    min 1 (∑ ξ ∈ y \ x, (h y : ℝ≥0∞) * ((1 - p : ℝ≥0) : ℝ≥0∞) * (∫⁻ u in W, φ u ∂μ) /
      ((h x : ℝ≥0∞) * φ ξ * p * (x.card + 1)))
  else if y ⊆ x ∧ (x \ y).card = 1 then
    min 1 (∑ η ∈ x \ y, (h y : ℝ≥0∞) * φ η * p * x.card /
      ((h x : ℝ≥0∞) * ((1 - p : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in W, φ u ∂μ))
  else 1

/-- Unfolds `TauCeti.birthDeathAcceptance`. -/
theorem birthDeathAcceptance_def (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0)
    (h : Finset S → ℝ≥0) (x y : Finset S) :
    birthDeathAcceptance μ W φ p h x y =
      if h x = 0 then 1
      else if x ⊆ y ∧ (y \ x).card = 1 then
        min 1 (∑ ξ ∈ y \ x, (h y : ℝ≥0∞) * ((1 - p : ℝ≥0) : ℝ≥0∞) * (∫⁻ u in W, φ u ∂μ) /
          ((h x : ℝ≥0∞) * φ ξ * p * (x.card + 1)))
      else if y ⊆ x ∧ (x \ y).card = 1 then
        min 1 (∑ η ∈ x \ y, (h y : ℝ≥0∞) * φ η * p * x.card /
          ((h x : ℝ≥0∞) * ((1 - p : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in W, φ u ∂μ))
      else 1 :=
  (rfl)

/-- The **birth–death Metropolis–Hastings kernel** for the unnormalised density `h`: the
Metropolis–Hastings kernel of a proposal kernel `Q` with the acceptance probability
`birthDeathAcceptance μ W φ p h`. It is used for `Q` with `Q x = birthDeathProposal μ W φ p x`. -/
def birthDeathKernel (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0) (h : Finset S → ℝ≥0)
    (Q : Kernel (Finset S) (Finset S)) [IsSFiniteKernel Q] : Kernel (Finset S) (Finset S) :=
  Q.metropolisHastings (birthDeathAcceptance μ W φ p h)

/-- Unfolds `TauCeti.birthDeathKernel`. -/
theorem birthDeathKernel_def (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0)
    (h : Finset S → ℝ≥0) (Q : Kernel (Finset S) (Finset S)) [IsSFiniteKernel Q] :
    birthDeathKernel μ W φ p h Q = Q.metropolisHastings (birthDeathAcceptance μ W φ p h) :=
  (rfl)

/-- The standing hypotheses of the birth–death algorithm: `W` is a measurable window of finite
measure, the birth density `φ` is measurable with a positive finite integral over `W`, the
unnormalised target density `h` is measurable, locally stable with bound `φ`, nonzero at `∅` and
zero off the configurations in `W`, and the birth probability `p` is strictly between `0` and `1`.
Measurability of `W`, `μ W ≠ ∞` and `h ∅ ≠ 0` only concern normalising the target and are not needed
for the results on the kernel. -/
structure IsBirthDeathSetting (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0)
    (h : Finset S → ℝ≥0) : Prop where
  /-- The window is measurable. -/
  measurableSet : MeasurableSet W
  /-- The window has finite measure. -/
  measure_ne_top : μ W ≠ ∞
  /-- The birth density is measurable. -/
  measurable_φ : Measurable φ
  /-- The birth density has a positive integral over the window. -/
  lintegral_ne_zero : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ 0
  /-- The birth density has a finite integral over the window. -/
  lintegral_ne_top : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ ∞
  /-- The unnormalised target density is measurable. -/
  measurable_h : Measurable h
  /-- The target is locally stable, with the birth density as the bound. -/
  isLocallyStable : IsLocallyStable W φ h
  /-- The empty configuration has positive density. -/
  empty_ne_zero : h ∅ ≠ 0
  /-- The target is concentrated on the configurations in the window. -/
  subset_of_ne_zero : ∀ x, h x ≠ 0 → (x : Set S) ⊆ W
  /-- Births are proposed with positive probability. -/
  pos : 0 < p
  /-- Deaths are proposed with positive probability. -/
  lt_one : p < 1

variable {μ : Measure S} {W : Set S} {φ : S → ℝ≥0} {p : ℝ≥0} {h : Finset S → ℝ≥0}

/-! ### The proposal -/

/-- Integrals against the birth–death proposal, with the birth law as a weighted measure. -/
private theorem lintegral_birthDeathProposal_weighted (μ : Measure S) (W : Set S) (φ : S → ℝ≥0)
    (p : ℝ≥0) (x : Finset S) {F : Finset S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂birthDeathProposal μ W φ p x =
      p * ∫⁻ ξ, F (insert ξ x) ∂(μ.restrict W).weighted φ + ((1 - p : ℝ≥0) : ℝ≥0∞) *
        if x = ∅ then F ∅ else (x.card : ℝ≥0∞)⁻¹ * ∑ η ∈ x, F (x.erase η) := by
  rw [birthDeathProposal_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure,
    lintegral_map hF (measurable_apply_insert (F := fun y ↦ y) measurable_id x)]
  simp only [smul_eq_mul]
  split_ifs with hx
  · rw [lintegral_dirac' _ hF]
  · rw [lintegral_empiricalFiniteMeasure hF, Fintype.card_coe,
      Finset.sum_coe_sort x fun η ↦ F (x.erase η)]

/-- **Integrals against the birth–death proposal**, for a birth density that is almost everywhere
measurable on the window. -/
theorem lintegral_birthDeathProposal (hφ : AEMeasurable φ (μ.restrict W)) (p : ℝ≥0) (x : Finset S)
    {F : Finset S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂birthDeathProposal μ W φ p x =
      p * ((∫⁻ u in W, φ u ∂μ)⁻¹ * ∫⁻ ξ in W, φ ξ * F (insert ξ x) ∂μ) +
        ((1 - p : ℝ≥0) : ℝ≥0∞) *
          if x = ∅ then F ∅ else (x.card : ℝ≥0∞)⁻¹ * ∑ η ∈ x, F (x.erase η) := by
  rw [lintegral_birthDeathProposal_weighted μ W φ p x hF, Measure.lintegral_weighted hφ]

/-- The death part of the proposal has mass `1`. -/
private theorem ite_dirac_erase_univ (x : Finset S) :
    (if x = ∅ then Measure.dirac ∅
      else (empiricalFiniteMeasure fun η : x ↦ x.erase η : Measure (Finset S))) Set.univ = 1 := by
  split_ifs with hx
  · exact measure_univ
  · have : Nonempty x := (Finset.ne_empty_iff_nonempty.1 hx).to_subtype
    exact measure_univ

/-- For `p ≤ 1` the birth–death proposal has mass at most `1`, for every birth density. If
`∫_W φ dμ` is `0` or `∞`, no birth is proposed and the mass is `1 - p`. -/
theorem birthDeathProposal_univ_le_one (hp : p ≤ 1) (x : Finset S) :
    birthDeathProposal μ W φ p x Set.univ ≤ 1 := by
  rw [birthDeathProposal_def, add_apply, smul_apply, smul_apply, ite_dirac_erase_univ,
    Measure.map_apply (measurable_apply_insert (F := fun y ↦ y) measurable_id x) .univ,
    Set.preimage_univ, smul_eq_mul, smul_eq_mul, mul_one]
  refine (add_le_add_left (mul_le_of_le_one_right' prob_le_one) _).trans_eq ?_
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]

/-- If `φ` has a positive finite integral over `W` and `p ≤ 1`, the birth–death proposal is a
probability measure. -/
theorem isProbabilityMeasure_birthDeathProposal (hc : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ 0)
    (hc' : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ ∞) (hp : p ≤ 1)
    (x : Finset S) : IsProbabilityMeasure (birthDeathProposal μ W φ p x) := by
  have : IsProbabilityMeasure ((μ.restrict W).weighted φ) :=
    Measure.isProbabilityMeasure_weighted_iff.2 ⟨pos_iff_ne_zero.2 hc, hc'⟩
  constructor
  rw [birthDeathProposal_def, add_apply, smul_apply, smul_apply, ite_dirac_erase_univ,
    Measure.map_apply (measurable_apply_insert (F := fun y ↦ y) measurable_id x) .univ,
    Set.preimage_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.coe_add, add_tsub_cancel_of_le hp,
    ENNReal.coe_one]

/-- The birth–death proposal depends measurably on the configuration, for every birth density. -/
theorem measurable_birthDeathProposal [MeasurableEq S] (μ : Measure S) (W : Set S) (φ : S → ℝ≥0)
    (p : ℝ≥0) :
    Measurable (birthDeathProposal μ W φ p) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hF : Measurable (B.indicator (1 : Finset S → ℝ≥0∞)) := measurable_one.indicator hB
  have hbirth : Measurable fun x : Finset S ↦
      ∫⁻ ξ, B.indicator (1 : Finset S → ℝ≥0∞) (insert ξ x) ∂(μ.restrict W).weighted φ :=
    (measurable_iff_measurable_comp_toConfig _).mpr fun n ↦
      Measurable.lintegral_prod_left' (measurable_insert_toConfig hF n)
  have hdeath : Measurable fun x : Finset S ↦
      ∑ η ∈ x, B.indicator (1 : Finset S → ℝ≥0∞) (x.erase η) :=
    measurable_sum_erase (g := fun _ y ↦ B.indicator 1 y) (hF.comp measurable_snd)
  have hcard : Measurable fun x : Finset S ↦ (x.card : ℝ≥0∞)⁻¹ :=
    (measurable_from_top.comp measurable_card).inv
  have hval (x : Finset S) := lintegral_birthDeathProposal_weighted μ W φ p x hF
  simp only [lintegral_indicator_one hB] at hval
  simp only [hval]
  exact (hbirth.const_mul _).add
    ((Measurable.ite measurableSet_singleton_empty measurable_const (hcard.mul hdeath)).const_mul _)

/-- The **birth–death proposal kernel**: the proposal as a kernel, for every birth density. -/
def birthDeathProposalKernel [MeasurableEq S] (μ : Measure S) (W : Set S) (φ : S → ℝ≥0)
    (p : ℝ≥0) : Kernel (Finset S) (Finset S) :=
  ⟨birthDeathProposal μ W φ p, measurable_birthDeathProposal μ W φ p⟩

/-- The birth–death proposal kernel at `x` is the birth–death proposal from `x`. -/
@[simp]
theorem birthDeathProposalKernel_apply [MeasurableEq S] (μ : Measure S) (W : Set S) (φ : S → ℝ≥0)
    (p : ℝ≥0) (x : Finset S) : birthDeathProposalKernel μ W φ p x = birthDeathProposal μ W φ p x :=
  (rfl)

/-- The birth–death proposal kernel is finite, without conditions on `∫_W φ dμ` and `p`: its total
mass is at most `p + 1`. -/
instance isFiniteKernel_birthDeathProposalKernel [MeasurableEq S] :
    IsFiniteKernel (birthDeathProposalKernel μ W φ p) := by
  refine ⟨⟨p + 1, by finiteness, fun x ↦ ?_⟩⟩
  rw [birthDeathProposalKernel_apply, birthDeathProposal_def, add_apply, smul_apply, smul_apply,
    ite_dirac_erase_univ,
    Measure.map_apply (measurable_apply_insert (F := fun y ↦ y) measurable_id x) .univ,
    Set.preimage_univ, smul_eq_mul, smul_eq_mul, mul_one]
  exact add_le_add (mul_le_of_le_one_right' prob_le_one) (by exact_mod_cast tsub_le_self)

/-- If `φ` has a positive finite integral over `W` and `p ≤ 1`, the birth–death proposal kernel is
a Markov kernel. -/
theorem isMarkovKernel_birthDeathProposalKernel [MeasurableEq S]
    (hc : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ 0) (hc' : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ ∞) (hp : p ≤ 1) :
    IsMarkovKernel (birthDeathProposalKernel μ W φ p) :=
  ⟨isProbabilityMeasure_birthDeathProposal hc hc' hp⟩

/-! ### The acceptance probability -/

/-- Every move from a configuration of density zero is accepted. -/
theorem birthDeathAcceptance_of_eq_zero {x : Finset S} (hx : h x = 0) (y : Finset S) :
    birthDeathAcceptance μ W φ p h x y = 1 := by
  simp [birthDeathAcceptance, hx]

/-- Staying at a configuration is accepted. -/
@[simp]
theorem birthDeathAcceptance_self (x : Finset S) : birthDeathAcceptance μ W φ p h x x = 1 := by
  simp [birthDeathAcceptance]

/-- The acceptance probability of the birth of a point `ξ ∉ x`. -/
theorem birthDeathAcceptance_insert {x : Finset S} (hx : h x ≠ 0) {ξ : S} (hξ : ξ ∉ x) :
    birthDeathAcceptance μ W φ p h x (insert ξ x) =
      min 1 ((h (insert ξ x) : ℝ≥0∞) * ((1 - p : ℝ≥0) : ℝ≥0∞) * (∫⁻ u in W, φ u ∂μ) /
        ((h x : ℝ≥0∞) * φ ξ * p * (x.card + 1))) := by
  simp [birthDeathAcceptance, hx, Finset.insert_sdiff_cancel hξ]

/-- The acceptance probability of the death of a point `η ∈ x`. -/
theorem birthDeathAcceptance_erase {x : Finset S} (hx : h x ≠ 0) {η : S} (hη : η ∈ x) :
    birthDeathAcceptance μ W φ p h x (x.erase η) =
      min 1 ((h (x.erase η) : ℝ≥0∞) * φ η * p * x.card /
        ((h x : ℝ≥0∞) * ((1 - p : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in W, φ u ∂μ)) := by
  simp [birthDeathAcceptance, hx, Finset.sdiff_erase_self hη, (Finset.erase_ssubset hη).2,
    Finset.erase_subset]

/-- The birth–death acceptance probability is at most `1`. -/
theorem birthDeathAcceptance_le_one (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0)
    (h : Finset S → ℝ≥0) (x y : Finset S) : birthDeathAcceptance μ W φ p h x y ≤ 1 := by
  rw [birthDeathAcceptance]
  split_ifs <;> simp

/-- The birth–death acceptance probability is jointly measurable in the two configurations. -/
theorem measurable_birthDeathAcceptance [MeasurableSpace.CountablySeparated S] (μ : Measure S)
    (W : Set S) (hφ : Measurable φ) (p : ℝ≥0) (hh : Measurable h) :
    Measurable (uncurry (birthDeathAcceptance μ W φ p h)) := by
  have hx : Measurable fun z : (Finset S × Finset S) × S ↦ (h z.1.1 : ℝ≥0∞) := by fun_prop
  have hy : Measurable fun z : (Finset S × Finset S) × S ↦ (h z.1.2 : ℝ≥0∞) := by fun_prop
  have hφ' : Measurable fun z : (Finset S × Finset S) × S ↦ (φ z.2 : ℝ≥0∞) := by fun_prop
  have hn : Measurable fun z : (Finset S × Finset S) × S ↦ (z.1.1.card : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_card.comp (measurable_fst.comp measurable_fst))
  have hbirth : MeasurableSet {z : Finset S × Finset S | z.1 ⊆ z.2 ∧ (z.2 \ z.1).card = 1} :=
    measurableSet_setOf_config_subset.inter
      ((measurable_card_config_sdiff.comp measurable_swap) (measurableSet_singleton 1))
  have hdeath : MeasurableSet {z : Finset S × Finset S | z.2 ⊆ z.1 ∧ (z.1 \ z.2).card = 1} :=
    (measurable_swap measurableSet_setOf_config_subset).inter
      (measurable_card_config_sdiff (measurableSet_singleton 1))
  refine Measurable.ite ((hh.comp measurable_fst) (measurableSet_singleton 0)) measurable_const
    (Measurable.ite hbirth (measurable_const.min ?_)
      (Measurable.ite hdeath (measurable_const.min ?_) measurable_const))
  · exact measurable_sum_comp_config_sdiff measurable_fst measurable_snd
      (((hy.mul_const _).mul_const _).div (((hx.mul hφ').mul_const _).mul (hn.add_const _)))
  · exact measurable_sum_comp_config_sdiff measurable_snd measurable_fst
      ((((hy.mul hφ').mul_const _).mul hn).div ((hx.mul_const _).mul_const _))

/-- The birth–death Metropolis–Hastings kernel of a proposal kernel that is Markov or zero is a
Markov kernel. -/
instance isMarkovKernel_birthDeathKernel (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0)
    (h : Finset S → ℝ≥0) (Q : Kernel (Finset S) (Finset S)) [IsZeroOrMarkovKernel Q] :
    IsMarkovKernel (birthDeathKernel μ W φ p h Q) := by
  rw [birthDeathKernel_def]
  exact Kernel.isMarkovKernel_metropolisHastings Q (birthDeathAcceptance_le_one μ W φ p h)

/-- For `p ≤ 1` the birth–death Metropolis–Hastings kernel of the birth–death proposal is a Markov
kernel, also if `∫_W φ dμ` is `0` or `∞`. -/
theorem isMarkovKernel_birthDeathKernel_of_apply_eq {Q : Kernel (Finset S) (Finset S)}
    [IsSFiniteKernel Q] (hp : p ≤ 1) (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) :
    IsMarkovKernel (birthDeathKernel μ W φ p h Q) := by
  rw [birthDeathKernel_def]
  exact Q.isMarkovKernel_metropolisHastings_of_apply_univ_le_one
    (fun x ↦ hQ x ▸ birthDeathProposal_univ_le_one hp x) (birthDeathAcceptance_le_one μ W φ p h)

/-- From a configuration of density zero every proposal is accepted, so the birth–death
Metropolis–Hastings kernel moves by the proposal kernel. -/
theorem birthDeathKernel_apply_of_eq_zero [MeasurableSpace.CountablySeparated S]
    (hφ : Measurable φ) (hh : Measurable h) (Q : Kernel (Finset S) (Finset S)) [IsMarkovKernel Q]
    {x : Finset S} (hx : h x = 0) : birthDeathKernel μ W φ p h Q x = Q x := by
  have ha : birthDeathAcceptance μ W φ p h x = 1 :=
    funext (birthDeathAcceptance_of_eq_zero hx)
  have hQ : Q.withDensity (birthDeathAcceptance μ W φ p h) x = Q x := by
    rw [Kernel.withDensity_apply _ (measurable_birthDeathAcceptance μ W hφ p hh), ha,
      withDensity_one]
  simp [birthDeathKernel_def, Kernel.metropolisHastings_apply, hQ]

/-- **Measurability of the birth–death algorithm.** The proposal is a measurable family of
probability measures and the acceptance probability is jointly measurable. -/
theorem birthDeath_measurable [MeasurableSpace.CountablySeparated S]
    (hs : IsBirthDeathSetting μ W φ p h) :
    Measurable (birthDeathProposal μ W φ p) ∧
      (∀ x, IsProbabilityMeasure (birthDeathProposal μ W φ p x)) ∧
      Measurable (uncurry (birthDeathAcceptance μ W φ p h)) :=
  ⟨measurable_birthDeathProposal μ W φ p,
    isProbabilityMeasure_birthDeathProposal hs.lintegral_ne_zero hs.lintegral_ne_top hs.lt_one.le,
    measurable_birthDeathAcceptance μ W hs.measurable_φ p hs.measurable_h⟩

end TauCeti
