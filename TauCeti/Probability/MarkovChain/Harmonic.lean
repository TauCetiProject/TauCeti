/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MarkovProperty
public import Mathlib.Probability.Kernel.Irreducible
public import Mathlib.Probability.Martingale.Convergence
public import TauCeti.Probability.Process.Tail.ShiftInvariant
import Mathlib.Order.Filter.CountableSeparatingOn

/-!
# Bounded harmonic functions and shift-invariant functions of a Markov chain

Let `κ` be a Markov kernel on a measurable space `α` and write `ℙₓ` for the law
`markovChainLaw (dirac x) κ` of the chain started at `x`, on path space `ℕ → α` with coordinate
process `X`. A function `u : α → ℝ` is *harmonic* for `κ` (`ProbabilityTheory.Kernel.IsHarmonic`)
when `u x = ∫ u dκ(x)` at every `x`, and `κ` has the *Liouville property*
(`ProbabilityTheory.Kernel.HasLiouvilleProperty`) when every bounded measurable harmonic function is
constant.

This file sets up the correspondence between bounded harmonic functions and bounded functions on
path space that are measurable for the invariant σ-algebra `MeasurableSpace.invariants (shift α)`
of the shift.

* For a bounded invariant `f`, the function `x ↦ 𝔼ₓ f` is harmonic
  (`ProbabilityTheory.Kernel.isHarmonic_integral_of_measurable_invariants`), and from every start
  `𝔼_{X n} f → f` almost surely
  (`ProbabilityTheory.Kernel.ae_tendsto_integral_markovChainLaw_of_measurable_invariants`): by the
  Markov property `𝔼_{X n} f` is the conditional expectation of `f` given `X 0, …, X n`, so this is
  Lévy's upward theorem.
* For a bounded measurable harmonic `u`, the process `u (X n)` is a bounded martingale
  (`ProbabilityTheory.Kernel.IsHarmonic.martingale`), so it converges almost surely to
  `limsup u (X n)` (`ProbabilityTheory.Kernel.IsHarmonic.ae_tendsto_limsup`), an invariant function
  (`TauCeti.Probability.measurable_invariants_shift_limsup`), and `u x = 𝔼ₓ limsup u (X n)`
  (`ProbabilityTheory.Kernel.IsHarmonic.integral_limsup`).
* For a kernel irreducible with respect to a measure `φ`, bounded invariant functions that agree
  `ℙₒ`-almost surely have equal expectations from `φ`-almost every start
  (`ProbabilityTheory.Kernel.ae_integral_markovChainLaw_eq_of_ae_eq`), and from every start for the
  counting measure (`ProbabilityTheory.Kernel.integral_markovChainLaw_eq_of_ae_eq`). The key step
  is that a bounded nonnegative harmonic function vanishing at one state vanishes `φ`-almost
  everywhere (`ProbabilityTheory.Kernel.IsHarmonic.ae_eq_zero_of_nonneg_of_eq_zero`).
* Consequently, for a kernel irreducible with respect to the counting measure, the invariant
  σ-algebra is trivial for `ℙₒ` exactly when `κ` has the Liouville property
  (`ProbabilityTheory.Kernel.hasLiouvilleProperty_iff_invariants_trivial`). The Liouville property
  always makes the invariant σ-algebra trivial
  (`ProbabilityTheory.Kernel.invariants_trivial_of_hasLiouvilleProperty`); irreducibility is needed
  for the converse, as the identity kernel shows: its invariant σ-algebra is trivial
  (`ProbabilityTheory.Kernel.markovChainLaw_id_eq_zero_or_eq_one`), but it does not have the
  Liouville property (`ProbabilityTheory.Kernel.not_hasLiouvilleProperty_id`).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.12 and Corollary 14.13, pp. 478–479.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- A function `u : α → ℝ` is *harmonic* for the kernel `κ` when `u x = ∫ u dκ(x)` at every
state `x`: it is its own average one step ahead. -/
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
theorem isHarmonic_const [IsMarkovKernel κ] (c : ℝ) : κ.IsHarmonic fun _ => c := fun x => by
  simp

/-- A bounded measurable harmonic function is its own average `n` steps ahead. -/
theorem IsHarmonic.integral_pow_apply [IsMarkovKernel κ] (hu : κ.IsHarmonic u)
    (hum : Measurable u) (hub : ∃ C, ∀ x, |u x| ≤ C) (n : ℕ) (x : α) :
    ∫ y, u y ∂(κ ^ n) x = u x := by
  obtain ⟨C, hC⟩ := hub
  induction n generalizing x with
  | zero => simp [Kernel.one_def, Kernel.id_apply, integral_dirac' _ _ hum.stronglyMeasurable]
  | succ n ih =>
    rw [pow_succ, Kernel.mul_def, Kernel.integral_comp
      (.of_mem_Icc _ _ hum.aemeasurable (ae_of_all _ fun y => abs_le.1 (hC y)))]
    simp_rw [ih]
    exact (hu x).symm

/-- **A nonnegative harmonic function vanishing at one state vanishes almost everywhere** for a
measure `φ` with respect to which `κ` is irreducible: every `φ`-positive set of states is reached
from that state with positive probability. -/
theorem IsHarmonic.ae_eq_zero_of_nonneg_of_eq_zero [IsMarkovKernel κ] {φ : Measure α}
    [IsIrreducible φ κ] (hu : κ.IsHarmonic u) (hum : Measurable u) (hub : ∃ C, ∀ x, |u x| ≤ C)
    (hnn : ∀ x, 0 ≤ u x) {o : α} (ho : u o = 0) : u =ᵐ[φ] 0 := by
  obtain ⟨C, hC⟩ := hub
  have hA : MeasurableSet {x | u x ≠ 0} := measurableSet_eq_fun hum measurable_const |>.compl
  rw [EventuallyEq, ae_iff]
  by_contra hφ
  obtain ⟨n, hn⟩ := ‹IsIrreducible φ κ›.irreducible hA (pos_iff_ne_zero.2 hφ) o
  -- The average of `u` over the `n`-step law from `o` is `u o = 0`, so `u = 0` almost surely
  -- for that law, which charges `{u ≠ 0}`.
  have h0 : u =ᵐ[(κ ^ n) o] 0 := (integral_eq_zero_iff_of_nonneg hnn
    (.of_mem_Icc _ _ hum.aemeasurable (ae_of_all _ fun y => abs_le.1 (hC y)))).1
    ((hu.integral_pow_apply hum ⟨C, hC⟩ n o).trans ho)
  rw [EventuallyEq, ae_iff] at h0
  exact hn.ne' h0

variable [IsMarkovKernel κ]

/-- **Invariant functions give harmonic functions.** For a bounded function `f` on path space that
is measurable for the shift-invariant σ-algebra, the expectation `x ↦ 𝔼ₓ f` of `f` for the chain
started at `x` is harmonic. -/
theorem isHarmonic_integral_of_measurable_invariants {f : (ℕ → α) → ℝ}
    (hf : Measurable[MeasurableSpace.invariants (shift α)] f) (hfb : ∃ C, ∀ ω, |f ω| ≤ C) :
    κ.IsHarmonic fun x => ∫ ω, f ω ∂markovChainLaw (Measure.dirac x) κ := by
  intro x
  obtain ⟨C, hC⟩ := hfb
  have hfm : Measurable f := hf.mono (MeasurableSpace.invariants_le _) le_rfl
  have hfs : f ∘ shift α = f := MeasurableSpace.comp_eq_of_measurable_invariants hf
  have h := integral_markovChainLaw_dirac_comp_shift_iterate κ 1 x
    (.of_mem_Icc _ _ hfm.aemeasurable (ae_of_all _ fun ω => abs_le.1 (hC ω)))
  simp only [Function.iterate_one, pow_one] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun ω => (congrFun hfs ω).symm)

/-- **Lévy's upward theorem for invariant functions.** For a bounded function `f` on path space
that is measurable for the shift-invariant σ-algebra, and the chain started at any `x`, the
expectation `𝔼_{X n} f` of `f` for the chain restarted at the time-`n` state converges to `f`
almost surely. -/
theorem ae_tendsto_integral_markovChainLaw_of_measurable_invariants {f : (ℕ → α) → ℝ}
    (hf : Measurable[MeasurableSpace.invariants (shift α)] f) (hfb : ∃ C, ∀ ω, |f ω| ≤ C)
    (x : α) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      Tendsto (fun n => ∫ ω', f ω' ∂markovChainLaw (Measure.dirac (ω n)) κ) atTop (𝓝 (f ω)) := by
  set P := markovChainLaw (Measure.dirac x) κ
  obtain ⟨C, hC⟩ := hfb
  have hfm : Measurable f := hf.mono (MeasurableSpace.invariants_le _) le_rfl
  -- By the Markov property `𝔼_{X n} f` is the conditional expectation of `f ∘ shift^[n] = f`
  -- given `X 0, …, X n`.
  have hiter : ∀ n, f ∘ (shift α)^[n] = f := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ, ← Function.comp_assoc, ih,
        MeasurableSpace.comp_eq_of_measurable_invariants hf]
  have hce : ∀ n, P[f | Filtration.piLE n] =ᵐ[P]
      fun ω => ∫ ω', f ω' ∂markovChainLaw (Measure.dirac (ω n)) κ := fun n => by
    have h := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac x) κ n
      (.of_mem_Icc _ _ hfm.aemeasurable (ae_of_all _ fun ω => abs_le.1 (hC ω)))
    rwa [← Function.comp_def f, hiter n] at h
  have hlim : P[f | ⨆ n, Filtration.piLE (X := fun _ : ℕ => α) n] = f := by
    rw [Filtration.iSup_piLE]
    exact condExp_of_stronglyMeasurable le_rfl hfm.stronglyMeasurable
      (.of_mem_Icc _ _ hfm.aemeasurable (ae_of_all _ fun ω => abs_le.1 (hC ω)))
  filter_upwards [ae_all_iff.2 hce, tendsto_ae_condExp (μ := P) (ℱ := Filtration.piLE) f]
    with ω hω htends
  rw [hlim] at htends
  exact htends.congr hω

namespace IsHarmonic

variable (hu : κ.IsHarmonic u) (hum : Measurable u) (hub : ∃ C, ∀ x, |u x| ≤ C)
include hu hum hub

/-- **A bounded harmonic function along the chain is a martingale.** For a bounded measurable
harmonic function `u` and any finite initial measure, `u (X n)` is a martingale for the natural
filtration of path space. -/
theorem martingale (ν : Measure α) [IsFiniteMeasure ν] :
    Martingale (fun n ω => u (ω n)) Filtration.piLE (markovChainLaw ν κ) := by
  obtain ⟨C, hC⟩ := hub
  refine martingale_nat (fun n => (hum.comp (Filtration.adapted_piLE n)).stronglyMeasurable)
    (fun n => .of_mem_Icc _ _ (hum.comp (measurable_pi_apply n)).aemeasurable
      (ae_of_all _ fun ω => abs_le.1 (hC _)))
    fun n => ?_
  have h := Measure.condExp_comp_eval_eval_succ_markovChainLaw ν κ n (F := fun _ b => u b)
    (hum.comp measurable_snd) (.of_mem_Icc _ _ (hum.comp (measurable_pi_apply _)).aemeasurable
      (ae_of_all _ fun ω => abs_le.1 (hC _)))
  exact (h.trans (ae_of_all _ fun ω => (hu (ω n)).symm)).symm

/-- **A bounded harmonic function converges along the chain.** For a bounded measurable harmonic
function `u` and any finite initial measure, `u (X n)` converges almost surely, necessarily to
its upper limit. -/
theorem ae_tendsto_limsup (ν : Measure α) [IsFiniteMeasure ν] :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n => u (ω n)) atTop (𝓝 (limsup (fun n => u (ω n)) atTop)) := by
  obtain ⟨C, hC⟩ := hub
  have hbdd : ⨆ n, eLpNorm (fun ω : ℕ → α => u (ω n)) 1 (markovChainLaw ν κ) < ∞ := by
    refine (iSup_le fun n => eLpNorm_le_of_ae_bound (C := C)
      (hum.comp (measurable_pi_apply n)).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hC _))).trans_lt ?_
    exact ENNReal.mul_lt_top (by finiteness) ENNReal.ofReal_lt_top
  filter_upwards [(hu.martingale hum ⟨C, hC⟩ ν).submartingale.ae_tendsto_limitProcess hbdd]
    with ω hω
  rwa [hω.limsup_eq]

/-- **A bounded harmonic function is recovered from its limit along the chain.** For a bounded
measurable harmonic function `u`, `u x` is the expectation, for the chain started at `x`, of the
upper limit of `u (X n)`. -/
theorem integral_limsup (x : α) :
    ∫ ω, limsup (fun n => u (ω n)) atTop ∂markovChainLaw (Measure.dirac x) κ = u x := by
  obtain ⟨C, hC⟩ := hub
  set P := markovChainLaw (Measure.dirac x) κ
  -- The expectations of `u (X n)` are all `u x`, and they converge to the expectation of the
  -- limit by dominated convergence.
  have hconst : ∀ n, ∫ ω, u (ω n) ∂P = u x := fun n => by
    rw [← integral_map (measurable_pi_apply n).aemeasurable hum.aestronglyMeasurable,
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    exact hu.integral_pow_apply hum ⟨C, hC⟩ n x
  have htends := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => C)
    (fun n => (hum.comp (measurable_pi_apply n)).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hC _))
    (hu.ae_tendsto_limsup hum ⟨C, hC⟩ _)
  exact tendsto_nhds_unique ((tendsto_congr hconst).1 htends) tendsto_const_nhds

end IsHarmonic

/-- **Invariant functions agreeing from one start agree in mean from almost every start.** If `κ`
is irreducible with respect to `φ` and two bounded invariant functions on path space agree almost
surely for the chain started at `o`, then their expectations for the chain started at `x` agree for
`φ`-almost every `x`. -/
theorem ae_integral_markovChainLaw_eq_of_ae_eq {φ : Measure α} [IsIrreducible φ κ]
    {f g : (ℕ → α) → ℝ} (hf : Measurable[MeasurableSpace.invariants (shift α)] f)
    (hg : Measurable[MeasurableSpace.invariants (shift α)] g) (hfb : ∃ C, ∀ ω, |f ω| ≤ C)
    (hgb : ∃ C, ∀ ω, |g ω| ≤ C) {o : α} (hfg : f =ᵐ[markovChainLaw (Measure.dirac o) κ] g) :
    ∀ᵐ x ∂φ, ∫ ω, f ω ∂markovChainLaw (Measure.dirac x) κ =
      ∫ ω, g ω ∂markovChainLaw (Measure.dirac x) κ := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  have hfm : Measurable f := hf.mono (MeasurableSpace.invariants_le _) le_rfl
  have hgm : Measurable g := hg.mono (MeasurableSpace.invariants_le _) le_rfl
  -- `x ↦ 𝔼ₓ |f - g|` is a bounded nonnegative harmonic function vanishing at `o`.
  set h : (ℕ → α) → ℝ := fun ω => |f ω - g ω|
  have hh : Measurable[MeasurableSpace.invariants (shift α)] h :=
    continuous_abs.measurable.comp (hf.sub hg)
  have hhm : Measurable h := hh.mono (MeasurableSpace.invariants_le _) le_rfl
  have hhC : ∀ ω, |h ω| ≤ C + D := fun ω => by
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hC ω) (hD ω))
  set v : α → ℝ := fun x => ∫ ω, h ω ∂markovChainLaw (Measure.dirac x) κ
  have hvC : ∀ x, |v x| ≤ C + D := fun x => by
    rw [abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
    calc v x ≤ ∫ _, C + D ∂markovChainLaw (Measure.dirac x) κ :=
          integral_mono (.of_mem_Icc _ _ hhm.aemeasurable (ae_of_all _ fun ω => abs_le.1 (hhC ω)))
            (integrable_const _)
            fun ω => (le_abs_self _).trans (hhC ω)
      _ = C + D := by simp
  have hvm : Measurable v := (hhm.stronglyMeasurable.integral_markovChainLaw_dirac κ).measurable
  have hv0 : v o = 0 := integral_eq_zero_of_ae (hfg.mono fun ω hω => by simp [h, hω])
  have hvh : κ.IsHarmonic v := isHarmonic_integral_of_measurable_invariants hh ⟨C + D, hhC⟩
  filter_upwards [hvh.ae_eq_zero_of_nonneg_of_eq_zero hvm ⟨C + D, hvC⟩
    (fun x => integral_nonneg fun ω => abs_nonneg _) hv0] with x hx
  have hfi : Integrable f (markovChainLaw (Measure.dirac x) κ) :=
    .of_mem_Icc _ _ hfm.aemeasurable (ae_of_all _ fun ω => abs_le.1 (hC ω))
  have hgi : Integrable g (markovChainLaw (Measure.dirac x) κ) :=
    .of_mem_Icc _ _ hgm.aemeasurable (ae_of_all _ fun ω => abs_le.1 (hD ω))
  rw [← sub_eq_zero, ← integral_sub hfi hgi]
  refine abs_nonpos_iff.1 ((abs_integral_le_integral_abs).trans_eq hx)

/-- **Invariant functions agreeing from one start agree in mean from every start.** If `κ` is
irreducible with respect to the counting measure, two bounded invariant functions on path space
that agree almost surely for the chain started at `o` have the same expectation for the chain
started at any `x`. -/
theorem integral_markovChainLaw_eq_of_ae_eq [IsIrreducible Measure.count κ] {f g : (ℕ → α) → ℝ}
    (hf : Measurable[MeasurableSpace.invariants (shift α)] f)
    (hg : Measurable[MeasurableSpace.invariants (shift α)] g) (hfb : ∃ C, ∀ ω, |f ω| ≤ C)
    (hgb : ∃ C, ∀ ω, |g ω| ≤ C) {o : α} (hfg : f =ᵐ[markovChainLaw (Measure.dirac o) κ] g)
    (x : α) :
    ∫ ω, f ω ∂markovChainLaw (Measure.dirac x) κ = ∫ ω, g ω ∂markovChainLaw (Measure.dirac x) κ :=
  Measure.ae_count_iff.1 (ae_integral_markovChainLaw_eq_of_ae_eq hf hg hfb hgb hfg) x

/-- **The Liouville property makes the invariant σ-algebra trivial.** If every bounded measurable
harmonic function of `κ` is constant, then from every start each shift-invariant event has
probability `0` or `1`. -/
theorem invariants_trivial_of_hasLiouvilleProperty (hκ : κ.HasLiouvilleProperty) (o : α)
    {A : Set (ℕ → α)} (hA : MeasurableSet[MeasurableSpace.invariants (shift α)] A) :
    markovChainLaw (Measure.dirac o) κ A = 0 ∨ markovChainLaw (Measure.dirac o) κ A = 1 := by
  set P := markovChainLaw (Measure.dirac o) κ
  set f : (ℕ → α) → ℝ := A.indicator 1
  have hf : Measurable[MeasurableSpace.invariants (shift α)] f :=
    Measurable.indicator measurable_const hA
  have hfC : ∀ ω, |f ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ A <;> simp [f, hω]
  have hAm : MeasurableSet A := MeasurableSpace.invariants_le _ _ hA
  have hfm : Measurable f := hf.mono (MeasurableSpace.invariants_le _) le_rfl
  -- The harmonic function `x ↦ ℙₓ(A)` is constant, equal to `c = ℙₒ(A)`.
  set c := P.real A
  have hconst : ∀ x, ∫ ω, f ω ∂markovChainLaw (Measure.dirac x) κ = c := fun x => by
    have hv := isHarmonic_integral_of_measurable_invariants (κ := κ) hf ⟨1, hfC⟩
    have hvm : Measurable fun x => ∫ ω, f ω ∂markovChainLaw (Measure.dirac x) κ :=
      (hfm.stronglyMeasurable.integral_markovChainLaw_dirac κ).measurable
    have hvC : ∀ x, |∫ ω, f ω ∂markovChainLaw (Measure.dirac x) κ| ≤ 1 := fun x => by
      rw [integral_indicator_one hAm, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    rw [hκ _ hvm ⟨1, hvC⟩ hv x o, integral_indicator_one hAm]
  -- By Lévy's upward theorem `f = c` almost surely, and `f` takes only the values `0` and `1`.
  have hfc : f =ᵐ[P] fun _ => c := by
    filter_upwards [ae_tendsto_integral_markovChainLaw_of_measurable_invariants hf ⟨1, hfC⟩ o]
      with ω hω
    exact tendsto_nhds_unique ((tendsto_congr fun n => hconst (ω n)).1 hω) tendsto_const_nhds
  obtain ⟨ω, hω⟩ := hfc.exists
  by_cases hωA : ω ∈ A
  · right
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def]
    simpa [f, hωA] using hω.symm
  · left
    exact (measureReal_eq_zero_iff (by finiteness)).1 (by simpa [f, hωA] using hω.symm)

/-- **Triviality of the invariant σ-algebra gives the Liouville property.** If `κ` is irreducible
with respect to the counting measure and every shift-invariant event has probability `0` or `1`
for the chain started at `o`, then every bounded measurable harmonic function of `κ` is
constant. -/
theorem hasLiouvilleProperty_of_invariants_trivial [IsIrreducible Measure.count κ] (o : α)
    (htriv : ∀ A : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] A →
      markovChainLaw (Measure.dirac o) κ A = 0 ∨ markovChainLaw (Measure.dirac o) κ A = 1) :
    κ.HasLiouvilleProperty := by
  intro u hum hub hu x y
  obtain ⟨C, hC⟩ := hub
  set P := markovChainLaw (Measure.dirac o) κ
  set F : (ℕ → α) → ℝ := fun ω => limsup (fun n => u (ω n)) atTop
  have hF : Measurable[MeasurableSpace.invariants (shift α)] F :=
    measurable_invariants_shift_limsup hum
  have hFC : ∀ ω, |F ω| ≤ C := fun ω => by
    have hlo : ∀ n, -C ≤ u (ω n) := fun n => (abs_le.1 (hC _)).1
    have hhi : ∀ n, u (ω n) ≤ C := fun n => (abs_le.1 (hC _)).2
    exact abs_le.2
      ⟨le_limsup_of_frequently_le (Frequently.of_forall hlo)
        (isBoundedUnder_of_eventually_le (Eventually.of_forall hhi)),
      limsup_le_of_le
        (isBoundedUnder_of_eventually_ge (Eventually.of_forall hlo)).isCoboundedUnder_le
        (Eventually.of_forall hhi)⟩
  -- The invariant function `F` is almost surely constant for the chain started at `o`.
  obtain ⟨c, hc⟩ : ∃ c, F =ᵐ[P] fun _ => c := by
    refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    rcases htriv _ (hF hU) with h | h
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
    · refine Or.inl ?_
      rw [Filter.Eventually, mem_ae_iff]
      exact (prob_compl_eq_zero_iff (MeasurableSpace.invariants_le _ _ (hF hU))).2 h
  -- Hence `u = 𝔼 F` is constant.
  have hval : ∀ z, u z = c := fun z => by
    rw [← hu.integral_limsup hum ⟨C, hC⟩ z,
      integral_markovChainLaw_eq_of_ae_eq hF measurable_const ⟨C, hFC⟩ ⟨|c|, fun _ => le_rfl⟩ hc z]
    simp
  rw [hval x, hval y]

/-- **Liouville property and the invariant σ-algebra.** If `κ` is irreducible with respect to the
counting measure and `o` is any state, then `κ` has the Liouville property exactly when every
shift-invariant event has probability `0` or `1` for the chain started at `o`. -/
theorem hasLiouvilleProperty_iff_invariants_trivial [IsIrreducible Measure.count κ] (o : α) :
    κ.HasLiouvilleProperty ↔
      ∀ A : Set (ℕ → α), MeasurableSet[MeasurableSpace.invariants (shift α)] A →
        markovChainLaw (Measure.dirac o) κ A = 0 ∨ markovChainLaw (Measure.dirac o) κ A = 1 :=
  ⟨fun hκ _ hA => invariants_trivial_of_hasLiouvilleProperty hκ o hA,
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
measurable singletons: every function is harmonic for it. Since its invariant σ-algebra is trivial
from every start (`ProbabilityTheory.Kernel.markovChainLaw_id_eq_zero_or_eq_one`), irreducibility
cannot be dropped from `ProbabilityTheory.Kernel.hasLiouvilleProperty_iff_invariants_trivial`. -/
theorem not_hasLiouvilleProperty_id [MeasurableSingletonClass α] [Nontrivial α] :
    ¬ (Kernel.id : Kernel α α).HasLiouvilleProperty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  intro h
  have hu : Measurable (({a} : Set α).indicator (1 : α → ℝ)) :=
    measurable_one.indicator (measurableSet_singleton a)
  have := h _ hu ⟨1, fun x => by by_cases hx : x = a <;> simp [hx]⟩
    (fun x => by rw [Kernel.id_apply, integral_dirac' _ _ hu.stronglyMeasurable]) a b
  simp [Ne.symm hab] at this

end ProbabilityTheory.Kernel
