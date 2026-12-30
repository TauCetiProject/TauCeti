/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Lazy
public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import Mathlib.Probability.Kernel.Irreducible
public import Mathlib.Probability.Martingale.Convergence
public import TauCeti.Probability.Process.Tail.ShiftInvariant
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.MeasureTheory.Measure.ZeroOne
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Invariant
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.MarkovChain.Returns
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Harmonic functions of a Markov chain

Let `κ` be a Markov kernel on a measurable space `α` and write `ℙₓ` for the law
`markovChainLaw (dirac x) κ` of the chain started at `x`, on path space `ℕ → α` with coordinate
process `X`. A function `u : α → ℝ` is *harmonic* for `κ` (`ProbabilityTheory.Kernel.IsHarmonic`)
when `u x = ∫ u dκ(x)` at every `x`, and `κ` has the *Liouville property*
(`ProbabilityTheory.Kernel.HasLiouvilleProperty`) when every bounded measurable harmonic function is
constant.

This file sets up the correspondence between harmonic functions and functions on path space that
are measurable for the invariant σ-algebra `MeasurableSpace.invariants (shift α)`
of the shift. It also proves that the harmonic functions of an irreducible chain are constant when
they are bounded and the chain has a recurrent state, or when they are integrable for a nonzero
finite invariant measure; as a consequence, solutions of the Poisson equation integrable for such a
measure are unique up to a constant.

* For an invariant `f` integrable from every start, the function `x ↦ 𝔼ₓ f` is harmonic
  (`ProbabilityTheory.Kernel.isHarmonic_integral_of_measurable_invariants`), and for every finite
  initial measure for which `f` is integrable, `𝔼_{X n} f → f` almost surely
  (`ProbabilityTheory.Kernel.ae_tendsto_integral_markovChainLaw_of_measurable_invariants`): by the
  Markov property `𝔼_{X n} f` is the conditional expectation of `f` given `X 0, …, X n`, so this is
  Lévy's upward theorem. More generally, if for every `n` a tail function `f` is the function `F n`
  of the path seen from time `n`, then `𝔼_{X n} (F n) → f` almost surely
  (`ProbabilityTheory.Kernel.ae_tendsto_integral_markovChainLaw_of_comp_shift_iterate_eq`).
* For a measurable harmonic `u`, the process `u (X n)` is a martingale as soon as it is integrable
  (`ProbabilityTheory.Kernel.IsHarmonic.martingale`). If `u` is bounded, it converges almost surely
  to `limsup u (X n)` (`ProbabilityTheory.Kernel.IsHarmonic.ae_tendsto_limsup`), an invariant
  function (`TauCeti.Probability.measurable_invariants_shift_limsup`), and
  `u x = 𝔼ₓ limsup u (X n)` (`ProbabilityTheory.Kernel.IsHarmonic.integral_limsup`).
* For a kernel irreducible with respect to a measure `φ`, an invariant event that is `ℙₒ`-null is
  `ℙₓ`-null for `φ`-almost every `x`
  (`ProbabilityTheory.Kernel.ae_markovChainLaw_eq_zero_of_eq_zero`). Hence invariant functions that
  agree `ℙₒ`-almost surely agree `ℙₓ`-almost surely for `φ`-almost every `x`
  (`ProbabilityTheory.Kernel.ae_ae_eq_markovChainLaw_of_ae_eq`), and, for the counting measure,
  real ones have equal expectations from every start
  (`ProbabilityTheory.Kernel.integral_markovChainLaw_eq_of_ae_eq`). The key step does not need
  irreducibility: by the Markov property an invariant event null from `o` is null from almost every
  state reached from `o` in `n` steps
  (`ProbabilityTheory.Kernel.ae_pow_apply_markovChainLaw_eq_zero_of_eq_zero`). Similarly, a
  nonnegative harmonic function vanishing at a state `o`, and integrable for every
  `n`-step law from `o`, vanishes `φ`-almost everywhere
  (`ProbabilityTheory.Kernel.IsHarmonic.ae_eq_zero_of_nonneg_of_eq_zero`).
* Consequently, for a kernel irreducible with respect to the counting measure, the invariant
  σ-algebra is trivial for `ℙₒ` exactly when `κ` has the Liouville property
  (`ProbabilityTheory.Kernel.hasLiouvilleProperty_iff_invariants_trivial`). The Liouville property
  always makes the invariant σ-algebra trivial, for every initial probability measure
  (`ProbabilityTheory.Kernel.invariants_trivial_of_hasLiouvilleProperty`); irreducibility is needed
  for the converse, as the identity kernel shows: its invariant σ-algebra is trivial
  (`ProbabilityTheory.Kernel.markovChainLaw_id_eq_zero_or_eq_one`), but it does not have the
  Liouville property (`ProbabilityTheory.Kernel.not_hasLiouvilleProperty_id`).
* Without irreducibility, triviality of the invariant σ-algebra for `ℙₓ` still gives `u y = u x` for
  every bounded harmonic `u`, every `n` and almost every state `y` reached from `x` in `n` steps
  (`ProbabilityTheory.Kernel.IsHarmonic.ae_eq_of_invariants_trivial`). This property of the bounded
  harmonic functions characterizes triviality of the invariant σ-algebra for `ℙₓ`
  (`ProbabilityTheory.Kernel.invariants_trivial_iff_forall_isHarmonic_ae_eq`), which therefore
  holds for `κ` exactly when it holds for its lazy version
  (`ProbabilityTheory.Kernel.invariants_trivial_lazyKernel_iff`).
* For a kernel irreducible with respect to the counting measure and with an invariant probability
  `π` (or, after normalizing, a nonzero finite invariant measure), every `π`-integrable harmonic
  function is constant (`ProbabilityTheory.Kernel.Invariant.exists_eq_const_of_isHarmonic`).
  Started from `π`, the martingale `u (X n)` has the law of `u` under `π` at every time, so it is
  bounded in `L¹` and converges almost surely; the chain visits every state infinitely often, so
  the limit is the value of `u` at every state. Two `π`-integrable solutions of the same Poisson
  equation `g y - ∫ g ∂(κ y) = f y` therefore differ by a constant
  (`ProbabilityTheory.Kernel.Invariant.exists_eq_add_const_of_sub_integral_eq`). For bounded
  harmonic functions the same argument works from any starting state, so a kernel irreducible with
  respect to the counting measure and with one recurrent state has the Liouville property
  (`ProbabilityTheory.Kernel.IsRecurrent.hasLiouvilleProperty`); in particular, so does one with a
  nonzero finite invariant measure (`ProbabilityTheory.Kernel.Invariant.hasLiouvilleProperty`).
  Since the Liouville property makes the invariant σ-algebra trivial, the stationary chain of such
  a kernel, started from an invariant probability, is ergodic for the shift
  (`ProbabilityTheory.Kernel.Invariant.ergodic_shift_markovChainLaw`).
* Without irreducibility, on a space with measurable singletons, the Liouville property holds for a
  chain with a recurrent state `y` exactly when the chain almost surely visits `y` infinitely often
  from every start
  (`ProbabilityTheory.Kernel.IsRecurrent.hasLiouvilleProperty_iff_forall_ae_infinite_setOf_eq`). On
  a finite nonempty space with measurable singletons, the harmonic functions are the vectors fixed
  by the transition matrix (`ProbabilityTheory.Kernel.isHarmonic_iff_transitionMatrix_mulVec_eq`),
  and the Liouville property holds exactly when some state is reached from every state
  (`ProbabilityTheory.Kernel.hasLiouvilleProperty_iff_exists_forall_reaches`), by the maximum
  principle (`ProbabilityTheory.Kernel.IsHarmonic.apply_eq_of_forall_le_of_reaches`).
* A kernel and its lazy version `lazyKernel κ` have the same measurable harmonic functions
  (`ProbabilityTheory.Kernel.isHarmonic_lazyKernel_iff`), so one has the Liouville property exactly
  when the other does (`ProbabilityTheory.Kernel.hasLiouvilleProperty_lazyKernel_iff`).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.12 and Corollary 14.13, pp. 478–479.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open TauCeti.Probability
open scoped ENNReal Matrix

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- A function `u : α → ℝ` is *harmonic* for the kernel `κ` when `u x = ∫ u dκ(x)` at every
state `x`: it is its own average one step ahead. Integrability is not assumed: where `u` is not
integrable for `κ x`, the integral is `0` by convention and the condition reads `u x = 0`. The
notion is intended for functions integrable for every `κ x`, such as bounded measurable ones. -/
def IsHarmonic (κ : Kernel α α) (u : α → ℝ) : Prop :=
  ∀ x, u x = ∫ y, u y ∂κ x

/-- The kernel `κ` has the *Liouville property* when every bounded measurable harmonic function is
constant. On a countable space with measurable singletons every function is measurable. -/
def HasLiouvilleProperty (κ : Kernel α α) : Prop :=
  ∀ u : α → ℝ, Measurable u → (∃ C, ∀ x, |u x| ≤ C) → κ.IsHarmonic u → ∀ x y, u x = u y

variable {κ : Kernel α α} {u : α → ℝ}

/-- Unfolding `ProbabilityTheory.Kernel.IsHarmonic`. -/
theorem isHarmonic_iff : κ.IsHarmonic u ↔ ∀ x, u x = ∫ y, u y ∂κ x := Iff.rfl

/-- Unfolding `ProbabilityTheory.Kernel.HasLiouvilleProperty`. -/
theorem hasLiouvilleProperty_iff : κ.HasLiouvilleProperty ↔
    ∀ u : α → ℝ, Measurable u → (∃ C, ∀ x, |u x| ≤ C) → κ.IsHarmonic u → ∀ x y, u x = u y :=
  Iff.rfl

/-- Constants are harmonic for a Markov kernel. -/
@[simp]
theorem isHarmonic_const [IsMarkovKernel κ] (c : ℝ) : κ.IsHarmonic fun _ => c := fun x => by
  simp

/-- Every function is harmonic for the identity kernel on a space with measurable singletons. -/
@[simp]
theorem isHarmonic_id [MeasurableSingletonClass α] (u : α → ℝ) :
    (Kernel.id : Kernel α α).IsHarmonic u := fun x => by
  rw [Kernel.id_apply, integral_dirac]

/-- The sum of two harmonic functions, each integrable for every `κ x`, is harmonic. -/
theorem IsHarmonic.add {v : α → ℝ} (hu : κ.IsHarmonic u) (hv : κ.IsHarmonic v)
    (hui : ∀ x, Integrable u (κ x)) (hvi : ∀ x, Integrable v (κ x)) : κ.IsHarmonic (u + v) :=
  fun x => by rw [integral_add' (hui x) (hvi x), Pi.add_apply, ← hu x, ← hv x]

/-- The difference of two harmonic functions, each integrable for every `κ x`, is harmonic. -/
theorem IsHarmonic.sub {v : α → ℝ} (hu : κ.IsHarmonic u) (hv : κ.IsHarmonic v)
    (hui : ∀ x, Integrable u (κ x)) (hvi : ∀ x, Integrable v (κ x)) : κ.IsHarmonic (u - v) :=
  fun x => by rw [integral_sub' (hui x) (hvi x), Pi.sub_apply, ← hu x, ← hv x]

/-- The negation of a harmonic function is harmonic. -/
theorem IsHarmonic.neg (hu : κ.IsHarmonic u) : κ.IsHarmonic (-u) :=
  fun x => by rw [integral_neg', Pi.neg_apply, ← hu x]

/-- A scalar multiple of a harmonic function is harmonic. -/
theorem IsHarmonic.const_smul (hu : κ.IsHarmonic u) (c : ℝ) : κ.IsHarmonic (c • u) :=
  fun x => by simp only [Pi.smul_apply, integral_smul, ← hu x]

/-- **A kernel and its lazy version have the same measurable harmonic functions**: averaging `u`
with its one-step mean gives `u` back exactly when the one-step mean is `u`. -/
@[simp]
theorem isHarmonic_lazyKernel_iff (hu : Measurable u) :
    (lazyKernel κ).IsHarmonic u ↔ κ.IsHarmonic u := by
  simp only [isHarmonic_iff]
  refine forall_congr' fun x => ?_
  have hd : Integrable u (Measure.dirac x) := integrable_dirac' hu.stronglyMeasurable (by simp)
  rw [lazyKernel_apply, integral_smul_measure]
  by_cases hi : Integrable u (κ x)
  · rw [integral_add_measure hd hi, integral_dirac' _ _ hu.stronglyMeasurable]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    constructor <;> intro h <;> linarith
  · -- Where `u` is not integrable, both conditions read `u x = 0`.
    rw [integral_undef hi, integral_undef fun h => hi (integrable_add_measure.1 h).2, smul_zero]

/-- A kernel has the Liouville property exactly when its lazy version does. -/
@[simp]
theorem hasLiouvilleProperty_lazyKernel_iff :
    (lazyKernel κ).HasLiouvilleProperty ↔ κ.HasLiouvilleProperty := by
  simp only [hasLiouvilleProperty_iff]
  exact forall₃_congr fun _ hu _ => by rw [isHarmonic_lazyKernel_iff hu]

/-- A harmonic function, integrable for every `n`-step law from a state `x`, is its own average `n`
steps ahead from `x`. -/
theorem IsHarmonic.integral_pow_apply (hu : κ.IsHarmonic u) {x : α}
    (hui : ∀ n, Integrable u ((κ ^ n) x)) (n : ℕ) :
    ∫ y, u y ∂(κ ^ n) x = u x := by
  induction n with
  | zero =>
    have h := hui 0
    rw [pow_zero, Kernel.one_def, Kernel.id_apply] at h ⊢
    rw [integral_congr_ae (ae_eq_dirac₀ h.aemeasurable (measurableSet_singleton _))]
    simp
  | succ n ih =>
    have h := hui (n + 1)
    rw [pow_succ', Kernel.mul_def] at h ⊢
    rw [Kernel.integral_comp h]
    exact (integral_congr_ae (ae_of_all _ fun y => (hu y).symm)).trans ih

/-- **A nonnegative harmonic function vanishing at one state vanishes almost everywhere** for a
measure `φ` with respect to which `κ` is irreducible (every `φ`-positive set of states is reached
from every state with positive probability), provided the function is integrable for every `n`-step
law from that state, as bounded measurable functions are. -/
theorem IsHarmonic.ae_eq_zero_of_nonneg_of_eq_zero {φ : Measure α}
    [IsIrreducible φ κ] (hu : κ.IsHarmonic u) {o : α}
    (hui : ∀ n, Integrable u ((κ ^ n) o)) (hnn : ∀ x, 0 ≤ u x) (ho : u o = 0) :
    u =ᵐ[φ] 0 :=
  -- The average of the nonnegative `u` over the `n`-step law from `o` is `u o = 0`.
  ae_of_forall_ae_pow_apply fun n =>
    (integral_eq_zero_iff_of_nonneg hnn (hui n)).1 ((hu.integral_pow_apply hui n).trans ho)

variable [IsMarkovKernel κ]

/-- **Maximum principle.** If a harmonic function attains its maximum at `x`, then it takes the same
value at every state reached from `x`, provided it is integrable for every `n`-step law from `x`, as
bounded measurable functions are. -/
theorem IsHarmonic.apply_eq_of_forall_le_of_reaches (hu : κ.IsHarmonic u) {x y : α}
    (hui : ∀ n, Integrable u ((κ ^ n) x)) (hmax : ∀ z, u z ≤ u x) (hxy : κ.Reaches x y) :
    u y = u x := by
  obtain ⟨n, hn⟩ := (reaches_def x y).1 hxy
  -- `u` is at most `u x` and has mean `u x` for the `n`-step law from `x`, which charges `y`.
  have h : u =ᵐ[(κ ^ n) x] fun _ => u x :=
    (integral_eq_iff_of_ae_le (hui n) (integrable_const _) (ae_of_all _ hmax)).1 (by
      rw [hu.integral_pow_apply hui n]
      simp)
  exact h.self_of_ae_of_measure_singleton_ne_zero hn.ne'

/-- **Invariant functions give harmonic functions.** For a function `f` on path space that is
measurable for the shift-invariant σ-algebra and integrable for the chain started at every state,
the expectation `x ↦ 𝔼ₓ f` of `f` for the chain started at `x` is harmonic. -/
theorem isHarmonic_integral_of_measurable_invariants {f : (ℕ → α) → ℝ}
    (hf : Measurable[MeasurableSpace.invariants (shift α)] f)
    (hfi : ∀ x, Integrable f (markovChainLaw (Measure.dirac x) κ)) :
    κ.IsHarmonic fun x => ∫ ω, f ω ∂markovChainLaw (Measure.dirac x) κ := by
  intro x
  have hfm : Measurable f := hf.mono (MeasurableSpace.invariants_le _) le_rfl
  have hfs : f ∘ shift α = f := MeasurableSpace.comp_eq_of_measurable_invariants hf
  have h := integral_markovChainLaw_dirac_comp_shift_iterate κ 1 x (f := f) (by
    rw [← markovChainLaw_dirac_map_shift_iterate, integrable_map_measure
      hfm.aestronglyMeasurable (measurable_shift_iterate 1).aemeasurable,
      Function.iterate_invariant hfs]
    exact hfi x)
  simp only [Function.iterate_one, pow_one] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun ω => (congrFun hfs ω).symm)

/-- **Invariant events give harmonic functions.** For an event `A` of path space, measurable for
the shift-invariant σ-algebra, the probability `x ↦ ℙₓ(A)` that the chain started at `x` lies in
`A` is harmonic. -/
theorem isHarmonic_measureReal_of_measurableSet_invariants {A : Set (ℕ → α)}
    (hA : MeasurableSet[MeasurableSpace.invariants (shift α)] A) :
    κ.IsHarmonic fun x => (markovChainLaw (Measure.dirac x) κ).real A := by
  have hAm : MeasurableSet A := MeasurableSpace.invariants_le _ _ hA
  simpa only [integral_indicator_one hAm] using
    isHarmonic_integral_of_measurable_invariants (κ := κ) (f := A.indicator 1)
      (measurable_const.indicator hA) fun x => (integrable_const 1).indicator hAm

/-- **Lévy's upward theorem for tail functions.** Let `f` be a function on path space which for
every `n` is a measurable function `F n` of the path seen from time `n`, and which is integrable
for the chain with finite initial measure `ν`. Then the expectation `𝔼_{X n} (F n)` of `F n` for the
chain restarted at the time-`n` state converges to `f` almost surely for the chain with initial
measure `ν`. By `TauCeti.Probability.measurable_pathTail_iff_exists_comp_shift_iterate_eq` the
functions `f` of this form are those measurable for the tail σ-algebra. -/
theorem ae_tendsto_integral_markovChainLaw_of_comp_shift_iterate_eq {f : (ℕ → α) → ℝ}
    {F : ℕ → (ℕ → α) → ℝ} (hF : ∀ n, Measurable (F n)) (hFf : ∀ n, F n ∘ (shift α)^[n] = f)
    (ν : Measure α) [IsFiniteMeasure ν] (hfi : Integrable f (markovChainLaw ν κ)) :
    ∀ᵐ ω ∂markovChainLaw ν κ, Tendsto
      (fun n => ∫ ω', F n ω' ∂markovChainLaw (Measure.dirac (ω n)) κ) atTop (𝓝 (f ω)) := by
  set P := markovChainLaw ν κ
  have hfm : Measurable f := hFf 0 ▸ hF 0
  -- By the Markov property `𝔼_{X n} (F n)` is the conditional expectation of
  -- `F n ∘ shift^[n] = f` given `X 0, …, X n`.
  have hce : ∀ n, P[f | Filtration.piLE n] =ᵐ[P]
      fun ω => ∫ ω', F n ω' ∂markovChainLaw (Measure.dirac (ω n)) κ := fun n => by
    have h := Measure.condExp_shift_iterate_markovChainLaw ν κ n (f := F n) (by
      rw [← Measure.markovChainLaw_map_shift_iterate, integrable_map_measure
        (hF n).aestronglyMeasurable (measurable_shift_iterate n).aemeasurable, hFf n]
      exact hfi)
    rwa [← Function.comp_def (F n), hFf n] at h
  have hlevy := hfi.tendsto_ae_condExp (ℱ := Filtration.piLE) (by
    rw [Filtration.iSup_piLE]
    exact hfm.stronglyMeasurable)
  filter_upwards [ae_all_iff.2 hce, hlevy] with ω hω htends
  exact htends.congr hω

/-- **Lévy's upward theorem for invariant functions.** For a function `f` on path space that is
measurable for the shift-invariant σ-algebra and integrable for the chain with finite initial
measure `ν`, the expectation `𝔼_{X n} f` of `f` for the chain restarted at the time-`n` state
converges to `f` almost surely for the chain with initial measure `ν`. -/
theorem ae_tendsto_integral_markovChainLaw_of_measurable_invariants {f : (ℕ → α) → ℝ}
    (hf : Measurable[MeasurableSpace.invariants (shift α)] f) (ν : Measure α) [IsFiniteMeasure ν]
    (hfi : Integrable f (markovChainLaw ν κ)) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n => ∫ ω', f ω' ∂markovChainLaw (Measure.dirac (ω n)) κ) atTop (𝓝 (f ω)) :=
  ae_tendsto_integral_markovChainLaw_of_comp_shift_iterate_eq (F := fun _ => f)
    (fun _ => hf.mono (MeasurableSpace.invariants_le _) le_rfl)
    (Function.iterate_invariant (MeasurableSpace.comp_eq_of_measurable_invariants hf)) ν hfi

namespace IsHarmonic

variable (hu : κ.IsHarmonic u) (hum : Measurable u)
include hu hum

/-- **A harmonic function along the chain is a martingale.** For a measurable harmonic function
`u`, any finite initial measure, and `u (X n)` integrable for every `n`, the process `u (X n)` is a
martingale for the natural filtration of path space. -/
theorem martingale (ν : Measure α) [IsFiniteMeasure ν]
    (hui : ∀ n, Integrable (fun ω => u (ω n)) (markovChainLaw ν κ)) :
    Martingale (fun n ω => u (ω n)) Filtration.piLE (markovChainLaw ν κ) := by
  refine martingale_nat (fun n => (hum.comp (Filtration.adapted_piLE n)).stronglyMeasurable)
    hui fun n => ?_
  have h := Measure.condExp_comp_eval_eval_succ_markovChainLaw ν κ n (F := fun _ b => u b)
    (hum.comp measurable_snd) (hui (n + 1))
  exact (h.trans (ae_of_all _ fun ω => (hu (ω n)).symm)).symm

/-- **A bounded harmonic function converges along the chain.** For a bounded measurable harmonic
function `u` and any finite initial measure, `u (X n)` converges almost surely, necessarily to
its upper limit. -/
theorem ae_tendsto_limsup (hub : ∃ C, ∀ x, |u x| ≤ C) (ν : Measure α) [IsFiniteMeasure ν] :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n => u (ω n)) atTop (𝓝 (limsup (fun n => u (ω n)) atTop)) := by
  obtain ⟨C, hC⟩ := hub
  have hbdd : ⨆ n, eLpNorm (fun ω : ℕ → α => u (ω n)) 1 (markovChainLaw ν κ) < ∞ := by
    refine (iSup_le fun n => eLpNorm_le_of_ae_bound (C := C)
      (hum.comp (measurable_pi_apply n)).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hC _))).trans_lt ?_
    exact ENNReal.mul_lt_top (by finiteness) ENNReal.ofReal_lt_top
  filter_upwards [(hu.martingale hum ν fun n => .of_mem_Icc _ _
    (hum.comp (measurable_pi_apply n)).aemeasurable (ae_of_all _ fun ω => abs_le.1 (hC _))
    ).submartingale.ae_tendsto_limitProcess hbdd]
    with ω hω
  rwa [hω.limsup_eq]

/-- **A bounded harmonic function is recovered from its limit along the chain.** For a bounded
measurable harmonic function `u`, `u x` is the expectation, for the chain started at `x`, of the
upper limit of `u (X n)`. -/
theorem integral_limsup (hub : ∃ C, ∀ x, |u x| ≤ C) (x : α) :
    ∫ ω, limsup (fun n => u (ω n)) atTop ∂markovChainLaw (Measure.dirac x) κ = u x := by
  obtain ⟨C, hC⟩ := hub
  set P := markovChainLaw (Measure.dirac x) κ
  -- The expectations of `u (X n)` are all `u x`, and they converge to the expectation of the
  -- limit by dominated convergence.
  have hconst : ∀ n, ∫ ω, u (ω n) ∂P = u x := fun n => by
    rw [← integral_map (measurable_pi_apply n).aemeasurable hum.aestronglyMeasurable,
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    exact hu.integral_pow_apply (fun n => .of_mem_Icc _ _ hum.aemeasurable
      (ae_of_all _ fun z => abs_le.1 (hC z))) n
  have htends := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => C)
    (fun n => (hum.comp (measurable_pi_apply n)).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hC _))
    (hu.ae_tendsto_limsup hum ⟨C, hC⟩ _)
  exact tendsto_nhds_unique ((tendsto_congr hconst).1 htends) tendsto_const_nhds

end IsHarmonic

/-- **Invariant events null from one start stay null along the chain.** If an event of path space,
measurable for the shift-invariant σ-algebra, has probability `0` for the chain started at `x`, then
for every `n` it has probability `0` for the chain started at `y`, for almost every state `y`
reached from `x` in `n` steps. -/
theorem ae_pow_apply_markovChainLaw_eq_zero_of_eq_zero {A : Set (ℕ → α)}
    (hA : MeasurableSet[MeasurableSpace.invariants (shift α)] A) {x : α}
    (hAx : markovChainLaw (Measure.dirac x) κ A = 0) (n : ℕ) :
    ∀ᵐ y ∂(κ ^ n) x, markovChainLaw (Measure.dirac y) κ A = 0 := by
  have hAm : MeasurableSet A := MeasurableSpace.invariants_le _ _ hA
  -- By the Markov property and invariance, `ℙₓ(A)` is the average of `ℙ_y(A)`.
  have h := markovChainLaw_dirac_preimage_shift_iterate κ n hAm x
  rw [Set.preimage_iterate_eq, Function.iterate_fixed hA.2 n, hAx] at h
  exact (lintegral_eq_zero_iff
    ((Measure.measurable_coe hAm).comp κ.measurable_markovChainLaw_dirac)).1 h.symm

/-- **Invariant events null from one start are null from almost every start.** If `κ` is
irreducible with respect to `φ` and an event of path space, measurable for the shift-invariant
σ-algebra, has probability `0` for the chain started at `o`, then it has probability `0` for the
chain started at `x` for `φ`-almost every `x`. -/
theorem ae_markovChainLaw_eq_zero_of_eq_zero {φ : Measure α} [IsIrreducible φ κ]
    {A : Set (ℕ → α)} (hA : MeasurableSet[MeasurableSpace.invariants (shift α)] A) {o : α}
    (hAo : markovChainLaw (Measure.dirac o) κ A = 0) :
    ∀ᵐ x ∂φ, markovChainLaw (Measure.dirac x) κ A = 0 :=
  ae_of_forall_ae_pow_apply (ae_pow_apply_markovChainLaw_eq_zero_of_eq_zero hA hAo)

/-- **Invariant functions agreeing from one start agree from almost every start.** If `κ` is
irreducible with respect to `φ` and two functions on path space, measurable for the shift-invariant
σ-algebra, agree almost surely for the chain started at `o`, then they agree almost surely for the
chain started at `x`, for `φ`-almost every `x`. -/
theorem ae_ae_eq_markovChainLaw_of_ae_eq {φ : Measure α} [IsIrreducible φ κ] {β : Type*}
    [MeasurableSpace β] [MeasurableEq β] {f g : (ℕ → α) → β}
    (hf : Measurable[MeasurableSpace.invariants (shift α)] f)
    (hg : Measurable[MeasurableSpace.invariants (shift α)] g) {o : α}
    (hfg : f =ᵐ[markovChainLaw (Measure.dirac o) κ] g) :
    ∀ᵐ x ∂φ, f =ᵐ[markovChainLaw (Measure.dirac x) κ] g := by
  -- `f =ᵐ g` says that the invariant event `{f ≠ g}` is null.
  rw [EventuallyEq, ae_iff] at hfg
  filter_upwards [ae_markovChainLaw_eq_zero_of_eq_zero (measurableSet_eq_fun hf hg).compl hfg]
    with x hx
  rwa [EventuallyEq, ae_iff]

/-- **Invariant functions agreeing from one start agree in mean from every start.** If `κ` is
irreducible with respect to the counting measure, two real invariant functions on path space
that agree almost surely for the chain started at `o` have the same expectation for the chain
started at any `x`. -/
theorem integral_markovChainLaw_eq_of_ae_eq [IsIrreducible Measure.count κ] {f g : (ℕ → α) → ℝ}
    (hf : Measurable[MeasurableSpace.invariants (shift α)] f)
    (hg : Measurable[MeasurableSpace.invariants (shift α)] g) {o : α}
    (hfg : f =ᵐ[markovChainLaw (Measure.dirac o) κ] g) (x : α) :
    ∫ ω, f ω ∂markovChainLaw (Measure.dirac x) κ = ∫ ω, g ω ∂markovChainLaw (Measure.dirac x) κ :=
  integral_congr_ae (Measure.ae_count_iff.1 (ae_ae_eq_markovChainLaw_of_ae_eq hf hg hfg) x)

/-- If the probability `ℙ_{X n}(A)` of an invariant event `A`, for the chain restarted at time `n`,
is almost surely a constant `c` for every `n`, then `A` has probability `0` or `1`. -/
private theorem markovChainLaw_eq_zero_or_one_of_ae_eq_const (ν : Measure α)
    [IsProbabilityMeasure ν] {A : Set (ℕ → α)}
    (hA : MeasurableSet[MeasurableSpace.invariants (shift α)] A) {c : ℝ}
    (hc : ∀ᵐ ω ∂markovChainLaw ν κ, ∀ n, (markovChainLaw (Measure.dirac (ω n)) κ).real A = c) :
    markovChainLaw ν κ A = 0 ∨ markovChainLaw ν κ A = 1 := by
  set P := markovChainLaw ν κ
  set f : (ℕ → α) → ℝ := A.indicator 1
  have hf : Measurable[MeasurableSpace.invariants (shift α)] f :=
    Measurable.indicator measurable_const hA
  have hAm : MeasurableSet A := MeasurableSpace.invariants_le _ _ hA
  -- By Lévy's upward theorem `f = c` almost surely, and `f` takes only the values `0` and `1`.
  have hfc : f =ᵐ[P] fun _ => c := by
    filter_upwards [ae_tendsto_integral_markovChainLaw_of_measurable_invariants hf ν
      ((integrable_const 1).indicator hAm), hc] with ω hω hcω
    refine tendsto_nhds_unique (hω.congr fun n => ?_) tendsto_const_nhds
    rw [integral_indicator_one hAm, hcω n]
  -- Integrating, `c` is also the probability of `A` for the initial measure `ν`.
  have hPc : P.real A = c := by
    rw [← integral_indicator_one hAm, integral_congr_ae hfc]
    simp
  obtain ⟨ω, hω⟩ := hfc.exists
  by_cases hωA : ω ∈ A
  · right
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, hPc]
    simpa [f, hωA] using hω.symm
  · left
    exact (measureReal_eq_zero_iff (by finiteness)).1 (hPc.trans (by simpa [f, hωA] using hω.symm))

/-- **The Liouville property makes the invariant σ-algebra trivial.** If every bounded measurable
harmonic function of `κ` is constant, then for every initial probability measure `ν` each
shift-invariant event has probability `0` or `1`. -/
theorem invariants_trivial_of_hasLiouvilleProperty (hκ : κ.HasLiouvilleProperty)
    (ν : Measure α) [IsProbabilityMeasure ν] {A : Set (ℕ → α)}
    (hA : MeasurableSet[MeasurableSpace.invariants (shift α)] A) :
    markovChainLaw ν κ A = 0 ∨ markovChainLaw ν κ A = 1 := by
  obtain ⟨o⟩ : Nonempty α := ν.nonempty_of_neZero
  -- The bounded measurable harmonic function `x ↦ ℙₓ(A)` is constant.
  exact markovChainLaw_eq_zero_or_one_of_ae_eq_const ν hA (ae_of_all _ fun ω n =>
    hκ _ (measurable_measureReal_markovChainLaw_dirac (MeasurableSpace.invariants_le _ _ hA))
      ⟨1, fun y => (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one⟩
      (isHarmonic_measureReal_of_measurableSet_invariants hA) (ω n) o)

/-- **Trivial invariant events make the limit of a harmonic function constant.** If every
shift-invariant event has probability `0` or `1` for the chain started at `x`, then for a bounded
measurable harmonic function `u` the upper limit of `u (X n)` is almost surely `u x`. -/
theorem IsHarmonic.limsup_ae_eq_of_invariants_trivial (hu : κ.IsHarmonic u) (hum : Measurable u)
    (hub : ∃ C, ∀ x, |u x| ≤ C) {x : α}
    (htriv : ∀ A : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] A →
      markovChainLaw (Measure.dirac x) κ A = 0 ∨ markovChainLaw (Measure.dirac x) κ A = 1) :
    (fun ω : ℕ → α => limsup (fun n => u (ω n)) atTop) =ᵐ[markovChainLaw (Measure.dirac x) κ]
      fun _ => u x := by
  obtain ⟨c, hc⟩ := TauCeti.MeasureTheory.exists_ae_eq_const_of_forall_zero_or_one
    (MeasurableSpace.invariants_le _) htriv (measurable_invariants_shift_limsup hum)
  -- The constant is the expectation of the upper limit, which is `u x`.
  have hcx : u x = c := by
    rw [← hu.integral_limsup hum hub x, integral_congr_ae hc]
    simp
  rwa [hcx]

/-- **Trivial invariant events make harmonic functions constant along the chain.** If every
shift-invariant event has probability `0` or `1` for the chain started at `x`, then a bounded
measurable harmonic function `u` takes the value `u x` at almost every state reached from `x` in
`n` steps, for every `n`. Irreducibility is not assumed. -/
theorem IsHarmonic.ae_eq_of_invariants_trivial (hu : κ.IsHarmonic u) (hum : Measurable u)
    (hub : ∃ C, ∀ x, |u x| ≤ C) {x : α}
    (htriv : ∀ A : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] A →
      markovChainLaw (Measure.dirac x) κ A = 0 ∨ markovChainLaw (Measure.dirac x) κ A = 1)
    (n : ℕ) : ∀ᵐ y ∂(κ ^ n) x, u y = u x := by
  -- The invariant event that the upper limit differs from `u x` stays null `n` steps ahead.
  filter_upwards [ae_pow_apply_markovChainLaw_eq_zero_of_eq_zero
    (measurable_invariants_shift_limsup hum (measurableSet_singleton (u x))).compl
    (ae_iff.1 (hu.limsup_ae_eq_of_invariants_trivial hum hub htriv)) n] with y hy
  rw [← hu.integral_limsup hum hub y, integral_congr_ae (ae_iff.2 hy)]
  simp

/-- **Triviality of the invariant σ-algebra in terms of harmonic functions.** For the chain started
at `x`, every shift-invariant event has probability `0` or `1` exactly when every bounded measurable
harmonic function `u` is constant along the chain: `u y = u x` for almost every state `y` reached
from `x` in `n` steps, for every `n`. Without irreducibility this is weaker than the Liouville
property. -/
theorem invariants_trivial_iff_forall_isHarmonic_ae_eq {x : α} :
    (∀ A : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] A →
        markovChainLaw (Measure.dirac x) κ A = 0 ∨ markovChainLaw (Measure.dirac x) κ A = 1) ↔
      ∀ u : α → ℝ, Measurable u → (∃ C, ∀ x, |u x| ≤ C) → κ.IsHarmonic u →
        ∀ n, ∀ᵐ y ∂(κ ^ n) x, u y = u x := by
  refine ⟨fun h u hum hub hu => hu.ae_eq_of_invariants_trivial hum hub h, fun h A hA => ?_⟩
  -- Apply the hypothesis to the bounded harmonic function `v y = ℙ_y(A)`.
  set v : α → ℝ := fun y => (markovChainLaw (Measure.dirac y) κ).real A
  have hv := h v
    (measurable_measureReal_markovChainLaw_dirac (MeasurableSpace.invariants_le _ _ hA))
    ⟨1, fun y => (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one⟩
    (isHarmonic_measureReal_of_measurableSet_invariants hA)
  refine markovChainLaw_eq_zero_or_one_of_ae_eq_const (c := v x) _ hA
    (ae_all_iff.2 fun n => ?_)
  refine ae_of_ae_map (f := fun ω : ℕ → α => ω n) (measurable_pi_apply n).aemeasurable
    (p := fun y => v y = v x) ?_
  rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
  exact hv n

/-- For the chain started at `x`, every shift-invariant event has probability `0` or `1` for the
lazy version of `κ` exactly when this holds for `κ`. -/
theorem invariants_trivial_lazyKernel_iff {x : α} :
    (∀ A : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] A →
        markovChainLaw (Measure.dirac x) (lazyKernel κ) A = 0 ∨
          markovChainLaw (Measure.dirac x) (lazyKernel κ) A = 1) ↔
      ∀ A : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] A →
        markovChainLaw (Measure.dirac x) κ A = 0 ∨ markovChainLaw (Measure.dirac x) κ A = 1 := by
  simp only [invariants_trivial_iff_forall_isHarmonic_ae_eq]
  refine forall₃_congr fun u hum _ => ?_
  rw [isHarmonic_lazyKernel_iff hum]
  -- The two kernels have the same harmonic functions, and reach the same sets from `x`.
  simp only [ae_iff]
  exact forall_congr' fun _ => forall_pow_apply_eq_zero_iff_of_apply_eq_smul_dirac_add_smul
    (a := 2⁻¹) (b := 2⁻¹) (by simp) (fun y => by rw [lazyKernel_apply, smul_add]) x _

/-- **Triviality of the invariant σ-algebra gives the Liouville property.** If `κ` is irreducible
with respect to the counting measure and every shift-invariant event has probability `0` or `1`
for the chain started at `o`, then every bounded measurable harmonic function of `κ` is
constant. -/
theorem hasLiouvilleProperty_of_invariants_trivial [IsIrreducible Measure.count κ] (o : α)
    (htriv : ∀ A : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] A →
      markovChainLaw (Measure.dirac o) κ A = 0 ∨ markovChainLaw (Measure.dirac o) κ A = 1) :
    κ.HasLiouvilleProperty := by
  intro u hum hub hu x y
  -- The upper limit of `u (X n)` is `u o` from the start `o`, so its mean is `u o` from any start.
  have hval (z : α) : u z = u o := by
    rw [← hu.integral_limsup hum hub z,
      integral_markovChainLaw_eq_of_ae_eq (measurable_invariants_shift_limsup hum) measurable_const
        (hu.limsup_ae_eq_of_invariants_trivial hum hub htriv) z]
    simp
  rw [hval x, hval y]

/-- **Liouville property and the invariant σ-algebra.** If `κ` is irreducible with respect to the
counting measure and `o` is any state, then `κ` has the Liouville property exactly when every
shift-invariant event has probability `0` or `1` for the chain started at `o`. -/
theorem hasLiouvilleProperty_iff_invariants_trivial [IsIrreducible Measure.count κ] (o : α) :
    κ.HasLiouvilleProperty ↔
      ∀ A : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] A →
        markovChainLaw (Measure.dirac o) κ A = 0 ∨ markovChainLaw (Measure.dirac o) κ A = 1 :=
  ⟨fun hκ _ hA => invariants_trivial_of_hasLiouvilleProperty hκ (Measure.dirac o) hA,
    hasLiouvilleProperty_of_invariants_trivial o⟩

omit [IsMarkovKernel κ] in
/-- **The chain of the identity kernel is trivial.** It stays at its starting point, so from every
start each event of path space, in particular each shift-invariant event, has probability `0` or
`1`. -/
theorem markovChainLaw_id_eq_zero_or_eq_one (o : α) {A : Set (ℕ → α)} (hA : MeasurableSet A) :
    markovChainLaw (Measure.dirac o) Kernel.id A = 0 ∨
      markovChainLaw (Measure.dirac o) Kernel.id A = 1 := by
  rw [markovChainLaw_dirac_of_apply_eq_dirac (Kernel.id_apply o), Measure.dirac_apply' _ hA]
  by_cases h : (fun _ : ℕ => o) ∈ A <;> simp [h]

omit [IsMarkovKernel κ] in
/-- **The identity kernel does not have the Liouville property** on a space with two points and
measurable singletons: every function is harmonic for it
(`ProbabilityTheory.Kernel.isHarmonic_id`). Since its invariant σ-algebra is trivial
from every start (`ProbabilityTheory.Kernel.markovChainLaw_id_eq_zero_or_eq_one`), irreducibility
cannot be dropped from `ProbabilityTheory.Kernel.hasLiouvilleProperty_iff_invariants_trivial`. -/
theorem not_hasLiouvilleProperty_id [MeasurableSingletonClass α] [Nontrivial α] :
    ¬ (Kernel.id : Kernel α α).HasLiouvilleProperty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  intro h
  have hu : Measurable (({a} : Set α).indicator (1 : α → ℝ)) :=
    measurable_one.indicator (measurableSet_singleton a)
  have := h _ hu ⟨1, fun x => by by_cases hx : x = a <;> simp [hx]⟩ (isHarmonic_id _) a b
  simp [Ne.symm hab] at this

/-! ### Recurrent states and the Liouville property -/

section Recurrent

/-- A Markov chain that, from every start, almost surely visits a fixed state `y` infinitely often
has the Liouville property: a bounded measurable harmonic function `u` converges along the chain, so
its limit is `u y` from every start. The chain need not be irreducible: it may be absorbed
at `y`. -/
theorem hasLiouvilleProperty_of_forall_ae_infinite_setOf_eq {y : α}
    (h : ∀ x, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, {n | ω n = y}.Infinite) :
    κ.HasLiouvilleProperty := by
  intro u hum hub hu
  suffices key : ∀ x, u x = u y from fun x z => (key x).trans (key z).symm
  intro x
  have hlim : (fun ω : ℕ → α => limsup (fun n => u (ω n)) atTop)
      =ᵐ[markovChainLaw (Measure.dirac x) κ] fun _ => u y := by
    filter_upwards [hu.ae_tendsto_limsup hum hub (Measure.dirac x), h x] with ω hω hinf
    exact (tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hω
      ((Nat.frequently_atTop_iff_infinite.2 hinf).mono fun n hn => by rw [hn])).symm
  rw [← hu.integral_limsup hum hub x, integral_congr_ae hlim]
  simp

variable [MeasurableSingletonClass α]

/-- **The Liouville property of a chain with a recurrent state.** Let `y` be a recurrent state of a
Markov chain on a space with measurable singletons; the chain need not be irreducible. Every bounded
measurable harmonic function is constant exactly when, from every start, the chain almost surely
visits `y` infinitely often.

Recurrence of `y` cannot be dropped: a chain can have the Liouville property without a recurrent
state, as the deterministic chain `n ↦ n + 1` on `ℤ` does. -/
theorem IsRecurrent.hasLiouvilleProperty_iff_forall_ae_infinite_setOf_eq {y : α}
    (hy : κ.IsRecurrent y) :
    κ.HasLiouvilleProperty ↔
      ∀ x, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, {n | ω n = y}.Infinite := by
  refine ⟨fun hκ x => ?_, hasLiouvilleProperty_of_forall_ae_infinite_setOf_eq⟩
  -- The probability of visiting `y` infinitely often is harmonic in the start, and is `1` at `y`.
  set A : Set (ℕ → α) := {ω | {n | ω n = y}.Infinite}
  have hAm : MeasurableSet A := measurableSet_setOf_infinite_setOf_eq
    (fun n => measurable_pi_apply n) (measurableSet_singleton y)
  have hA : MeasurableSet[MeasurableSpace.invariants (shift α)] A := by
    refine MeasurableSpace.measurableSet_invariants.2 ⟨hAm, Set.ext fun ω => ?_⟩
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, ← Nat.frequently_atTop_iff_infinite,
      shift_apply]
    rw [← frequently_map (m := (· + 1)) (P := fun n => ω n = y), map_add_atTop_eq_nat]
  have h := hκ _ (measurable_measureReal_markovChainLaw_dirac hAm)
    ⟨1, fun z => by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩
    (isHarmonic_measureReal_of_measurableSet_invariants hA) x y
  have hy1 : markovChainLaw (Measure.dirac y) κ A = 1 := (mem_ae_iff_prob_eq_one hAm).1
    ((κ.ae_infinite_setOf_eq_markovChainLaw_dirac_iff y).2 (isRecurrent_iff.1 hy))
  exact (mem_ae_iff_prob_eq_one hAm).2
    (hy1 ▸ (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h)

/-- If a chain with the Liouville property, on a space with measurable singletons, has a recurrent
state `y`, then every state reaches `y`. -/
theorem IsRecurrent.reaches_of_hasLiouvilleProperty {y : α} (hy : κ.IsRecurrent y)
    (hκ : κ.HasLiouvilleProperty) (x : α) : κ.Reaches x y := by
  by_contra hxy
  obtain ⟨ω, hω, hinf⟩ := ((ae_forall_ne_iff_not_reaches.2 hxy).and
    (hy.hasLiouvilleProperty_iff_forall_ae_infinite_setOf_eq.1 hκ x)).exists
  obtain ⟨n, hn⟩ := hinf.nonempty
  exact hω n hn

end Recurrent

/-! ### Finite state spaces -/

section Finite

variable [MeasurableSingletonClass α]

omit [IsMarkovKernel κ] in
/-- On a finite state space with measurable singletons, the harmonic functions are the vectors fixed
by the transition matrix. -/
theorem isHarmonic_iff_transitionMatrix_mulVec_eq [Fintype α] [IsFiniteKernel κ] :
    κ.IsHarmonic u ↔ κ.transitionMatrix *ᵥ u = u := by
  rw [transitionMatrix_mulVec, isHarmonic_iff, funext_iff]
  exact forall_congr' fun x => eq_comm

/-- **The Liouville property of a finite chain.** On a finite nonempty state space with
measurable singletons, every harmonic function of a Markov chain is constant exactly when some state
is reached from every state. An irreducible chain satisfies this, and so does a chain with a single
absorbing state reached from everywhere; the identity kernel on two points does not.

On the empty space the Liouville property holds vacuously and there is no state to reach. -/
theorem hasLiouvilleProperty_iff_exists_forall_reaches [Finite α] [Nonempty α] :
    κ.HasLiouvilleProperty ↔ ∃ y, ∀ x, κ.Reaches x y := by
  constructor
  · intro hκ
    obtain ⟨y, hy⟩ := exists_isRecurrent (κ := κ)
    exact ⟨y, hy.reaches_of_hasLiouvilleProperty hκ⟩
  · rintro ⟨y, hy⟩ u - - hu
    -- Both the maximum and the minimum of `u` are its value at `y`.
    obtain ⟨a, ha⟩ := Finite.exists_max u
    obtain ⟨b, hb⟩ := Finite.exists_min u
    have hya : u y = u a :=
      hu.apply_eq_of_forall_le_of_reaches (fun _ => .of_finite) ha (hy a)
    have hyb : u y = u b := neg_injective <|
      hu.neg.apply_eq_of_forall_le_of_reaches (fun _ => .of_finite)
        (fun z => neg_le_neg (hb z)) (hy b)
    have key : ∀ x, u x = u y := fun x => le_antisymm (hya ▸ ha x) (hyb ▸ hb x)
    exact fun x z => (key x).trans (key z).symm

end Finite

section InvariantProbability

variable [MeasurableSingletonClass α] [IsIrreducible Measure.count κ] {μ : Measure α}

/-- **Integrable harmonic functions are constant.** Let `κ` be irreducible with respect to the
counting measure, with a nonzero finite invariant measure `μ`, for instance an invariant
probability. Every `μ`-integrable harmonic function of `κ` is constant.

Aperiodicity is not needed, and boundedness is not assumed. For the simple symmetric random walk on
`ℤ`, which has no nonzero finite invariant measure, the identity is harmonic and not constant. -/
theorem Invariant.exists_eq_const_of_isHarmonic [IsFiniteMeasure μ] [NeZero μ]
    (hμ : κ.Invariant μ) (hu : κ.IsHarmonic u) (hui : Integrable u μ) : ∃ c, u = fun _ => c := by
  have := countable_of_isIrreducible_count (κ := κ)
  have hum : Measurable u := measurable_of_countable u
  -- Normalize `μ` to an invariant probability `π`.
  set π := (μ Set.univ)⁻¹ • μ
  have hπ : κ.Invariant π := hμ.smul _
  replace hui : Integrable u π := hui.smul_measure (ENNReal.inv_ne_top.2 (NeZero.ne _))
  set P := markovChainLaw π κ
  -- Started from `π`, the chain has law `π` at every time, so `u (X n)` has the law of `u`.
  have hid : ∀ n, IdentDistrib (fun ω : ℕ → α => u (ω n)) u P π := fun n =>
    ⟨(hum.comp (measurable_pi_apply n)).aemeasurable, hum.aemeasurable, by
      rw [← hπ.markovChainLaw_map_eval_of_stationary n, Measure.map_map hum (measurable_pi_apply n)]
      rfl⟩
  have hint : ∀ n, Integrable (fun ω : ℕ → α => u (ω n)) P := fun n => (hid n).integrable_iff.2 hui
  have hnorm : ∀ n, eLpNorm (fun ω : ℕ → α => u (ω n)) 1 P = eLpNorm u 1 π := fun n =>
    (hid n).eLpNorm_eq 1
  -- So the martingale `u (X n)` is bounded in `L¹`, and converges almost surely.
  have hbdd : ⨆ n, eLpNorm (fun ω : ℕ → α => u (ω n)) 1 P < ∞ := by
    simpa only [hnorm, ciSup_const] using (memLp_one_iff_integrable.2 hui).eLpNorm_lt_top
  have hconv := (hu.martingale hum π hint).submartingale.ae_tendsto_limitProcess hbdd
  obtain ⟨ω₀, -⟩ := hconv.exists
  -- Every state is recurrent, so almost every path visits every state infinitely often.
  have hrec := (hπ.isPositiveRecurrent (ω₀ 0)).isRecurrent.ae_forall_infinite_setOf_eq π
  obtain ⟨ω, hlim, hinf⟩ := (hconv.and hrec).exists
  exact ⟨_, funext fun y => tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hlim
    ((Nat.frequently_atTop_iff_infinite.2 (hinf y)).mono fun n hn => by rw [hn])⟩

/-- **An irreducible recurrent chain has the Liouville property.** A kernel irreducible with
respect to the counting measure and with a recurrent state has only constant bounded measurable
harmonic functions. Started from any state, `u (X n)` converges almost surely, and the chain visits
every state infinitely often, so the limit is the value of `u` at every state. -/
theorem IsRecurrent.hasLiouvilleProperty {x : α} (hx : κ.IsRecurrent x) :
    κ.HasLiouvilleProperty :=
  hasLiouvilleProperty_of_forall_ae_infinite_setOf_eq (y := x) fun z =>
    (hx.ae_forall_infinite_setOf_eq (Measure.dirac z)).mono fun _ h => h x

/-- **A chain irreducible with respect to the counting measure, with a nonzero finite invariant
measure, has the Liouville property**: its bounded measurable harmonic functions are constant. -/
theorem Invariant.hasLiouvilleProperty [IsFiniteMeasure μ] [NeZero μ] (hμ : κ.Invariant μ) :
    κ.HasLiouvilleProperty := by
  rintro u hum hub hu x
  exact (hμ.isPositiveRecurrent x).isRecurrent.hasLiouvilleProperty u hum hub hu x

/-- **The stationary chain is ergodic.** Let `κ` be irreducible with respect to the counting
measure, with an invariant probability `μ`. Started from `μ`, the chain has a shift-invariant law
(`ProbabilityTheory.Kernel.Invariant.measurePreserving_shift_markovChainLaw`), and every
shift-invariant event has probability `0` or `1`: the shift is ergodic for `markovChainLaw μ κ`.

Aperiodicity is not needed. Irreducibility is: for the identity kernel on two states and `μ`
uniform, the event that the path is eventually at the first state is shift-invariant, of
probability `1 / 2`. -/
theorem Invariant.ergodic_shift_markovChainLaw [IsProbabilityMeasure μ] (hμ : κ.Invariant μ) :
    Ergodic (shift α) (markovChainLaw μ κ) := by
  have hmp := hμ.measurePreserving_shift_markovChainLaw
  refine ⟨hmp, PreErgodic.of_preimage_eq_of_measurable measurable_shift
    hmp.quasiMeasurePreserving fun s hs hss => ?_⟩
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  exact (invariants_trivial_of_hasLiouvilleProperty hμ.hasLiouvilleProperty μ
    (MeasurableSpace.measurableSet_invariants.2 ⟨hs, hss⟩)).imp_right (prob_compl_eq_zero_iff hs).2

/-- **Integrable solutions of the Poisson equation are unique up to a constant.** Let `κ` be
irreducible with respect to the counting measure, with a nonzero finite invariant measure `μ`, for
instance an invariant probability. If two `μ`-integrable functions `g₁` and `g₂` satisfy
`g₁ y - ∫ g₁ ∂(κ y) = g₂ y - ∫ g₂ ∂(κ y)` at every state `y`, as two solutions of the same Poisson
equation do, then they differ by a constant. -/
theorem Invariant.exists_eq_add_const_of_sub_integral_eq [IsFiniteMeasure μ] [NeZero μ]
    (hμ : κ.Invariant μ) {g₁ g₂ : α → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ)
    (h : ∀ y, g₁ y - ∫ z, g₁ z ∂κ y = g₂ y - ∫ z, g₂ z ∂κ y) :
    ∃ c, g₁ = fun y => g₂ y + c := by
  -- Both are integrable for every row, so their difference is harmonic.
  have hi : ∀ {g : α → ℝ}, Integrable g μ → ∀ y, Integrable g (κ y) := fun hg y =>
    hμ.integrable_apply (hμ.apply_singleton_pos_of_ne_zero (NeZero.ne μ) y).ne' hg
  obtain ⟨c, hc⟩ := hμ.exists_eq_const_of_isHarmonic (u := g₁ - g₂) (fun y => by
    rw [integral_sub' (hi h₁ y) (hi h₂ y), Pi.sub_apply]
    linarith [h y]) (h₁.sub h₂)
  exact ⟨c, funext fun y => by linarith [congrFun hc y, Pi.sub_apply g₁ g₂ y]⟩

end InvariantProbability

end ProbabilityTheory.Kernel
