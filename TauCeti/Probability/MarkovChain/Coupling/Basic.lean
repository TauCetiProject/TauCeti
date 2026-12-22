/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.HittingTime.Meeting
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Markovian couplings and the meeting-time coupling inequality

A *Markovian coupling* of a transition kernel `κ` on `α` with itself
(`ProbabilityTheory.Kernel.IsMarkovCoupling`) is a transition kernel `η` on `α × α` such that every
`η (a, b)` is a coupling of `κ a` and `κ b`, in the sense of `TauCeti.IsCoupling`. The independent
product `κ ∥ₖ κ` is the basic example. The powers of a Markovian coupling are Markovian couplings
of the powers of `κ`, so `(η ^ n) (a, b)` couples `(κ ^ n) a` and `(κ ^ n) b`, and the total
variation distance between these rows is at most twice the probability `(η ^ n) (a, b)` gives to
the coordinates being different.

Run the chain of `η` from an initial coupling `ρ` of two laws `ν` and `ν'`, and write
`ω n = (X n, Y n)` for its path. Then `X` is a `κ`-chain started from `ν` and `Y` is a `κ`-chain
started from `ν'`.

The *meeting-time coupling* follows `X` until the first time `X` and `Y` meet and follows `Y` from
then on: `spliceAtMeeting ω n` is `Y n` if `X k = Y k` for some `k ≤ n`, and `X n` otherwise. In
terms of the first meeting time `τ ω := Function.hittingAfter (fun n ↦ ω n) (Set.diagonal α) 0`,
which is a stopping time of the natural filtration of path space
(`MeasureTheory.Adapted.isStoppingTime_hittingAfter`), the splice is `X n` for `n < τ` and `Y n`
for `τ ≤ n`. Since both coordinates move according to `κ` and they agree at the switching time, the
spliced path is again a `κ`-chain started from `ν`. Comparing it with `Y` at time `n` gives the
**coupling inequality**

```text
tvDist ((κ ^ n) ∘ₘ ν) ((κ ^ n) ∘ₘ ν') ≤ 2 * ℙ(X k ≠ Y k for every k ≤ n) = 2 * ℙ(n < τ),
```

and its form for events, `|ℙ(X n ∈ B) - ℙ(Y n ∈ B)| ≤ ℙ(n < τ)`.

The factor two comes from Mathlib's normalization of `MeasureTheory.tvDist`, under which the
distance between probability measures lies in `[0, 2]`. This inequality reduces convergence to
equilibrium to the almost sure meeting of two independent copies of the chain.

The coordinate laws are instances of a general fact
(`MeasureTheory.Measure.markovChainLaw_map_comp`): if the law of `f` under every transition `η s`
is `κ (f s)`, then the image of an `η`-chain under `f` is a `κ`-chain. No countability is
assumed on the state space; the meeting events only need a measurable diagonal
(`MeasurableEq α`).

## Main definitions

* `ProbabilityTheory.Kernel.IsMarkovCoupling κ η`: every transition `η p` couples `κ p.1` and
  `κ p.2`.
* `TauCeti.Probability.spliceAtMeeting ω`: the path following the first coordinate of `ω` until
  the coordinates first agree, and the second coordinate from then on.

## Main statements

* `ProbabilityTheory.Kernel.IsMarkovCoupling.pow`: the powers of a Markovian coupling are Markovian
  couplings of the powers of the kernel.
* `ProbabilityTheory.Kernel.tvDist_pow_apply_div_two_le_of_isMarkovCoupling`: the coupling
  inequality for the rows of the powers, with the probability that the coordinates differ at
  time `n`.
* `MeasureTheory.Measure.markovChainLaw_map_fst_of_isCoupling`,
  `MeasureTheory.Measure.markovChainLaw_map_snd_of_isCoupling`: each coordinate of a Markovian
  coupling is a chain.
* `TauCeti.Probability.spliceAtMeeting_of_lt_hittingAfter_diagonal`,
  `TauCeti.Probability.spliceAtMeeting_of_hittingAfter_diagonal_le`: the splice follows the first
  coordinate before the first meeting time and the second one from then on.
* `MeasureTheory.Measure.markovChainLaw_map_spliceAtMeeting`: the meeting-time coupling has the
  law of the first coordinate. `ProbabilityTheory.HasLaw.spliceAtMeeting_markovChainLaw` is its
  form for a pair process on an arbitrary probability space.
* `ProbabilityTheory.Kernel.tvDist_pow_comp_le_of_isCoupling`: the coupling inequality for a
  Markovian coupling.
* `ProbabilityTheory.Kernel.tvDist_pow_comp_le_parallelComp`: the coupling inequality for two
  independent copies of the chain.
* `ProbabilityTheory.Kernel.abs_measureReal_pow_comp_sub_le_of_isCoupling`: the coupling inequality
  for events, bounded by the probability that the first meeting time is larger than `n`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.8, proof of Theorem 1.8.3.
* T. Lindvall, *Lectures on the Coupling Method*, Wiley (1992), Chapter II.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 5.1 and Theorem 5.4.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {α : Type*}

/-- The *meeting-time splice* of a path `ω = (X, Y)` in `α × α`: at time `n` it is `Y n` if the
coordinates have met by time `n` (`X k = Y k` for some `k ≤ n`), and `X n` otherwise. Under a
Markovian coupling it is again a chain with the law of `X`
(`MeasureTheory.Measure.markovChainLaw_map_spliceAtMeeting`). -/
noncomputable def spliceAtMeeting (ω : ℕ → α × α) (n : ℕ) : α :=
  open Classical in if ∃ k ≤ n, (ω k).1 = (ω k).2 then (ω n).2 else (ω n).1

/-- Once the coordinates have met, the splice is the second coordinate. -/
@[simp]
theorem spliceAtMeeting_of_exists {ω : ℕ → α × α} {n : ℕ} (h : ∃ k ≤ n, (ω k).1 = (ω k).2) :
    spliceAtMeeting ω n = (ω n).2 := by
  simp [spliceAtMeeting, h]

/-- Before the coordinates meet, the splice is the first coordinate. -/
@[simp]
theorem spliceAtMeeting_of_forall_ne {ω : ℕ → α × α} {n : ℕ} (h : ∀ k ≤ n, (ω k).1 ≠ (ω k).2) :
    spliceAtMeeting ω n = (ω n).1 := by
  have : ¬∃ k ≤ n, (ω k).1 = (ω k).2 := by simpa using h
  simp [spliceAtMeeting, this]

/-- Before the coordinates have met by time `n`, the splice at `n + 1` is the first coordinate,
also when they meet at time `n + 1`. -/
@[simp]
theorem spliceAtMeeting_succ_of_forall_ne {ω : ℕ → α × α} {n : ℕ}
    (h : ∀ k ≤ n, (ω k).1 ≠ (ω k).2) : spliceAtMeeting ω (n + 1) = (ω (n + 1)).1 := by
  by_cases hm : (ω (n + 1)).1 = (ω (n + 1)).2
  · rw [spliceAtMeeting_of_exists ⟨n + 1, le_rfl, hm⟩, hm]
  · refine spliceAtMeeting_of_forall_ne fun k hk => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hk | rfl
    · exact h k (Nat.lt_succ_iff.1 hk)
    · exact hm

/-- At time zero the splice is the first coordinate, whether or not the coordinates agree. -/
@[simp]
theorem spliceAtMeeting_zero (ω : ℕ → α × α) : spliceAtMeeting ω 0 = (ω 0).1 := by
  by_cases h : (ω 0).1 = (ω 0).2
  · rw [spliceAtMeeting_of_exists ⟨0, le_rfl, h⟩, h]
  · exact spliceAtMeeting_of_forall_ne fun k hk => by rwa [Nat.le_zero.1 hk]

/-- Having met by time `n`, the event that the splice at time `n + 1` lies in `C` is the event
that the second coordinate at time `n + 1` does. -/
theorem inter_preimage_spliceAtMeeting_succ_inter_exists (n : ℕ) (B : Set (ℕ → α × α))
    (C : Set α) :
    B ∩ (fun ω => spliceAtMeeting ω (n + 1)) ⁻¹' C ∩ {ω | ∃ k ≤ n, (ω k).1 = (ω k).2} =
      B ∩ {ω | ∃ k ≤ n, (ω k).1 = (ω k).2} ∩
        (fun ω : ℕ → α × α => ω (n + 1)) ⁻¹' (Prod.snd ⁻¹' C) := by
  rw [inter_right_comm]
  have hEq : EqOn (fun ω : ℕ → α × α => spliceAtMeeting ω (n + 1)) (fun ω => (ω (n + 1)).2)
      (B ∩ {ω | ∃ k ≤ n, (ω k).1 = (ω k).2}) := fun ω hω =>
    spliceAtMeeting_of_exists (Exists.imp (fun k hk => ⟨hk.1.trans n.le_succ, hk.2⟩) hω.2)
  exact hEq.inter_preimage_eq C

/-- Not having met by time `n`, the event that the splice at time `n + 1` lies in `C` is the event
that the first coordinate at time `n + 1` does. -/
theorem inter_preimage_spliceAtMeeting_succ_sdiff_exists (n : ℕ) (B : Set (ℕ → α × α))
    (C : Set α) :
    (B ∩ (fun ω => spliceAtMeeting ω (n + 1)) ⁻¹' C) \ {ω | ∃ k ≤ n, (ω k).1 = (ω k).2} =
      (B \ {ω | ∃ k ≤ n, (ω k).1 = (ω k).2}) ∩
        (fun ω : ℕ → α × α => ω (n + 1)) ⁻¹' (Prod.fst ⁻¹' C) := by
  rw [sdiff_eq, inter_right_comm, ← sdiff_eq]
  have hEq : EqOn (fun ω : ℕ → α × α => spliceAtMeeting ω (n + 1)) (fun ω => (ω (n + 1)).1)
      (B \ {ω | ∃ k ≤ n, (ω k).1 = (ω k).2}) := fun ω hω =>
    spliceAtMeeting_succ_of_forall_ne fun k hk he => hω.2 ⟨k, hk, he⟩
  exact hEq.inter_preimage_eq C

/-- From the first meeting time `τ` of the two coordinates on, the meeting-time splice is the
second coordinate. -/
theorem spliceAtMeeting_of_hittingAfter_diagonal_le {ω : ℕ → α × α} {n : ℕ}
    (h : Function.hittingAfter (fun k ↦ ω k) (diagonal α) 0 ≤ n) :
    spliceAtMeeting ω n = (ω n).2 :=
  spliceAtMeeting_of_exists (hittingAfter_diagonal_le_iff (u := fun k (ω : ℕ → α × α) ↦ ω k) |>.1 h)

/-- Before the first meeting time `τ` of the two coordinates, the meeting-time splice is the first
coordinate. -/
theorem spliceAtMeeting_of_lt_hittingAfter_diagonal {ω : ℕ → α × α} {n : ℕ}
    (h : (n : WithTop ℕ) < Function.hittingAfter (fun k ↦ ω k) (diagonal α) 0) :
    spliceAtMeeting ω n = (ω n).1 :=
  spliceAtMeeting_of_forall_ne
    (lt_hittingAfter_diagonal_iff (u := fun k (ω : ℕ → α × α) ↦ ω k) |>.1 h)

variable [MeasurableSpace α] [MeasurableEq α]

/-- Having met by time `n` is an event of the history up to time `n`. -/
theorem measurableSet_piLE_exists_le_fst_eq_snd (n : ℕ) :
    MeasurableSet[Filtration.piLE n] {ω : ℕ → α × α | ∃ k ≤ n, (ω k).1 = (ω k).2} := by
  have hset : {ω : ℕ → α × α | ∃ k ≤ n, (ω k).1 = (ω k).2} =
      ⋃ k ∈ Finset.Iic n, (fun ω : ℕ → α × α => ω k) ⁻¹' {p | p.1 = p.2} := by
    ext ω
    simp
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun k hk => ?_
  exact (measurableSet_eq_fun measurable_fst measurable_snd).preimage
    ((Filtration.adapted_piLE k).mono (Filtration.piLE.mono (Finset.mem_Iic.1 hk)) le_rfl)

/-- The meeting-time splice is adapted to the natural filtration of path space. -/
theorem adapted_spliceAtMeeting :
    Adapted (Filtration.piLE (X := fun _ : ℕ => α × α)) fun n ω => spliceAtMeeting ω n := by
  intro n
  simp only [spliceAtMeeting]
  exact Measurable.ite (measurableSet_piLE_exists_le_fst_eq_snd n)
    (measurable_snd.comp (Filtration.adapted_piLE n))
    (measurable_fst.comp (Filtration.adapted_piLE n))

/-- The meeting-time splice is a measurable map of paths. -/
theorem measurable_spliceAtMeeting : Measurable (spliceAtMeeting (α := α)) :=
  measurable_pi_iff.2 fun n => (adapted_spliceAtMeeting n).mono (Filtration.le _ n) le_rfl

end TauCeti.Probability

namespace ProbabilityTheory.Kernel

open TauCeti

variable {α : Type*} [MeasurableSpace α]

/-- A **Markovian coupling** of a kernel `κ` on `α` is a kernel `η` on `α × α` whose transition
from every pair `p` is a coupling of the transitions `κ p.1` and `κ p.2`: the chain of `η` moves
each coordinate according to `κ`, while the joint moves may be correlated. -/
structure IsMarkovCoupling (κ : Kernel α α) (η : Kernel (α × α) (α × α)) : Prop where
  /-- Each transition of a Markovian coupling couples the transitions of the two coordinates. -/
  isCoupling (p : α × α) : IsCoupling (η p) (κ p.1) (κ p.2)

variable {κ : Kernel α α} {η : Kernel (α × α) (α × α)}

/-- A Markovian coupling of `κ` is a Markov kernel exactly when `κ` is: the transition from `p`
has the mass of `κ p.1`, and `κ x` has the mass of the transition from `(x, x)`. -/
theorem IsMarkovCoupling.isMarkovKernel_iff (hη : κ.IsMarkovCoupling η) :
    IsMarkovKernel η ↔ IsMarkovKernel κ :=
  ⟨fun _ => ⟨fun x => ⟨by rw [(hη.isCoupling (x, x)).measure_univ_left, measure_univ]⟩⟩,
    fun _ => ⟨fun p => ⟨by rw [← (hη.isCoupling p).measure_univ_left, measure_univ]⟩⟩⟩

/-- **The independent coupling.** Moving the two coordinates independently is a Markovian
coupling of a Markov kernel. -/
theorem isMarkovCoupling_parallelComp (κ : Kernel α α) [IsMarkovKernel κ] :
    κ.IsMarkovCoupling (κ ∥ₖ κ) :=
  ⟨fun p => by rw [parallelComp_apply]; exact isCoupling_prod _ _⟩

/-- The powers of a Markovian coupling of `κ` are Markovian couplings of the powers of `κ`: the
`n`-step transition `(η ^ n) p` couples `(κ ^ n) p.1` and `(κ ^ n) p.2`. -/
theorem IsMarkovCoupling.pow (hη : κ.IsMarkovCoupling η) (n : ℕ) :
    (κ ^ n).IsMarkovCoupling (η ^ n) :=
  -- Each coordinate projection intertwines `η` with `κ`, hence also their powers.
  ⟨fun p => ⟨map_pow_apply_of_map_apply measurable_fst (fun q => (hη.isCoupling q).fst_eq) n p,
    map_pow_apply_of_map_apply measurable_snd (fun q => (hη.isCoupling q).snd_eq) n p⟩⟩

/-- **The coupling inequality for the powers of a Markovian coupling.** The normalized total
variation distance between the rows of `κ ^ t` at `x` and `y` is at most the probability that the
two coordinates of the chain of `η` started from `(x, y)` differ at time `t`.

`ProbabilityTheory.Kernel.tvDist_pow_comp_le_of_isCoupling` bounds the same distance by the
probability that the coordinates have not met by time `t`. -/
theorem tvDist_pow_apply_div_two_le_of_isMarkovCoupling (hη : κ.IsMarkovCoupling η) (t : ℕ)
    (x y : α) :
    tvDist ((κ ^ t) x) ((κ ^ t) y) / 2 ≤ ((η ^ t) (x, y)).real {z | z.1 ≠ z.2} := by
  linarith [((hη.pow t).isCoupling (x, y)).tvDist_le_two_mul_measureReal_ne]

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

open TauCeti TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] {β : Type*} [MeasurableSpace β]
  {κ : Kernel α α} {κ' : Kernel β β} {η : Kernel (α × β) (α × β)} [IsMarkovKernel η]

/-- **The first coordinate of a Markovian coupling is a chain.** If every transition `η p` couples
`κ p.1` and `κ' p.2`, the first coordinates of the chain of `η` form the chain of `κ` started from
the first marginal of the initial law. -/
theorem markovChainLaw_map_fst_of_isCoupling [IsMarkovKernel κ] (ρ : Measure (α × β))
    (hη : ∀ p, IsCoupling (η p) (κ p.1) (κ' p.2)) :
    (markovChainLaw ρ η).map (fun ω n => (ω n).1) = markovChainLaw ρ.fst κ :=
  markovChainLaw_map_comp ρ η κ measurable_fst fun p => (hη p).fst_eq

/-- **The second coordinate of a Markovian coupling is a chain.** If every transition `η p` couples
`κ p.1` and `κ' p.2`, the second coordinates of the chain of `η` form the chain of `κ'` started
from the second marginal of the initial law. -/
theorem markovChainLaw_map_snd_of_isCoupling [IsMarkovKernel κ'] (ρ : Measure (α × β))
    (hη : ∀ p, IsCoupling (η p) (κ p.1) (κ' p.2)) :
    (markovChainLaw ρ η).map (fun ω n => (ω n).2) = markovChainLaw ρ.snd κ' :=
  markovChainLaw_map_comp ρ η κ' measurable_snd fun p => (hη p).snd_eq

/-- **The meeting-time coupling.** Let every transition `η p` couple `κ p.1` and `κ p.2`. Under the
chain of `η` started from `ρ`, the path that follows the first coordinate until the coordinates
first meet and the second coordinate from then on is the chain of `κ` started from the first
marginal of `ρ`. -/
theorem markovChainLaw_map_spliceAtMeeting [MeasurableEq α] [IsMarkovKernel κ]
    (ρ : Measure (α × α))
    [IsFiniteMeasure ρ] {η : Kernel (α × α) (α × α)} [IsMarkovKernel η]
    (hη : κ.IsMarkovCoupling η) :
    (markovChainLaw ρ η).map spliceAtMeeting = markovChainLaw ρ.fst κ := by
  set P := markovChainLaw ρ η
  set Z : ℕ → (ℕ → α × α) → α := fun n ω => spliceAtMeeting ω n
  have hZ : ∀ n, Measurable (Z n) := fun n =>
    (adapted_spliceAtMeeting n).mono (Filtration.le _ n) le_rfl
  refine ((hasLaw_markovChainLaw_iff ρ.fst κ (X := Z) fun n => (hZ n).aemeasurable).2
    ⟨?_, fun n => ?_⟩).map_eq
  · have h0 : Z 0 = Prod.fst ∘ fun ω : ℕ → α × α => ω 0 := funext spliceAtMeeting_zero
    rw [h0, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero, Measure.fst]
  refine Measure.ext_prod fun {A C} hA hC => ?_
  -- The history event `B = {(Z 0, …, Z n) ∈ A}` splits along the event `M` of having met by
  -- time `n`. On `M` the next step of the splice is the second coordinate, off `M` the first.
  set M := {ω : ℕ → α × α | ∃ k ≤ n, (ω k).1 = (ω k).2}
  set B := (fun ω (i : Fin (n + 1)) => Z i ω) ⁻¹' A
  have hpre : Measurable[Filtration.piLE n] fun ω (i : Fin (n + 1)) => Z i ω :=
    @Measurable.of_eval _ _ _ (Filtration.piLE n) _ _ fun i =>
      (adapted_spliceAtMeeting i.val).mono (Filtration.piLE.mono (Nat.lt_succ_iff.1 i.isLt)) le_rfl
  have hBn : MeasurableSet[Filtration.piLE n] B := hpre hA
  have hMn : MeasurableSet[Filtration.piLE n] M := measurableSet_piLE_exists_le_fst_eq_snd n
  have hB : MeasurableSet B := Filtration.le _ n _ hBn
  have hM : MeasurableSet M := Filtration.le _ n _ hMn
  have hfib : (fun ω => ((fun i : Fin (n + 1) => Z i ω), Z (n + 1) ω)) ⁻¹' (A ×ˢ C) =
      B ∩ Z (n + 1) ⁻¹' C := rfl
  have hin : B ∩ Z (n + 1) ⁻¹' C ∩ M =
      B ∩ M ∩ (fun ω : ℕ → α × α => ω (n + 1)) ⁻¹' (Prod.snd ⁻¹' C) :=
    inter_preimage_spliceAtMeeting_succ_inter_exists n B C
  have hout : (B ∩ Z (n + 1) ⁻¹' C) \ M =
      (B \ M) ∩ (fun ω : ℕ → α × α => ω (n + 1)) ⁻¹' (Prod.fst ⁻¹' C) :=
    inter_preimage_spliceAtMeeting_succ_sdiff_exists n B C
  rw [prefixLaw_compProd_apply_prod κ hZ n hA hC, Measure.map_apply
    ((measurable_pi_iff.2 fun i => hZ i.val).prodMk (hZ _)) (hA.prod hC), hfib,
    ← measure_inter_add_sdiff _ hM, hin, hout,
    markovChainLaw_inter_preimage_eval_add ρ η n 1 (hBn.inter hMn) (measurable_snd hC),
    markovChainLaw_inter_preimage_eval_add ρ η n 1 (hBn.diff hMn) (measurable_fst hC), pow_one,
    ← lintegral_inter_add_sdiff (fun ω => κ (Z n ω) C) B hM]
  congr 1
  · refine setLIntegral_congr_fun (hB.inter hM) fun ω hω => ?_
    rw [← Measure.snd_apply hC, (hη.isCoupling _).snd_eq]
    exact congrArg (κ · C) (spliceAtMeeting_of_exists hω.2).symm
  · refine setLIntegral_congr_fun (hB.diff hM) fun ω hω => ?_
    rw [← Measure.fst_apply hC, (hη.isCoupling _).fst_eq]
    exact congrArg (κ · C)
      (spliceAtMeeting_of_forall_ne fun k hk he => hω.2 ⟨k, hk, he⟩).symm

end MeasureTheory.Measure

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableEq α] {P : Measure Ω}
  {κ : Kernel α α} [IsMarkovKernel κ] {η : Kernel (α × α) (α × α)} [IsMarkovKernel η]
  {ρ : Measure (α × α)} [IsFiniteMeasure ρ]

/-- **The meeting-time coupling on an arbitrary probability space.** Let `η` be a Markovian
coupling of `κ` and let the path `W` of a pair process have the law of the chain of `η` started
from `ρ`. The process that follows the first coordinate of `W` until the two coordinates first
meet, and the second coordinate from then on, is a `κ`-chain started from the first marginal
of `ρ`. -/
theorem spliceAtMeeting_markovChainLaw {W : Ω → ℕ → α × α}
    (hW : HasLaw W (markovChainLaw ρ η) P) (hη : κ.IsMarkovCoupling η) :
    HasLaw (fun ω => spliceAtMeeting (W ω)) (markovChainLaw ρ.fst κ) P :=
  HasLaw.fun_comp ⟨measurable_spliceAtMeeting.aemeasurable,
    Measure.markovChainLaw_map_spliceAtMeeting ρ hη⟩ hW

end ProbabilityTheory.HasLaw

namespace ProbabilityTheory.Kernel

open TauCeti TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] [MeasurableEq α]

/-- **The coupling inequality, in `ℝ≥0∞`.** Let every transition `η p` couple `κ p.1` and `κ p.2`
and let `ρ` couple `ν` and `ν'`. Then the total variation distance between the laws at time `n` of
the chains of `κ` started from `ν` and from `ν'` is at most twice the probability that the two
coordinates of the chain of `η` started from `ρ` have not met by time `n`. -/
theorem etvDist_pow_comp_le_of_isCoupling (κ : Kernel α α)
    {η : Kernel (α × α) (α × α)} [IsMarkovKernel η] (hη : κ.IsMarkovCoupling η)
    {ρ : Measure (α × α)} [IsFiniteMeasure ρ] {ν ν' : Measure α} (hρ : IsCoupling ρ ν ν')
    (n : ℕ) :
    etvDist ((κ ^ n : Kernel α α) ∘ₘ ν) ((κ ^ n : Kernel α α) ∘ₘ ν') ≤
      2 * markovChainLaw ρ η {ω | ∀ k ≤ n, (ω k).1 ≠ (ω k).2} := by
  have := hη.isMarkovKernel_iff.mp inferInstance
  set P := markovChainLaw ρ η
  have hν : ρ.fst = ν := hρ.fst_eq
  have hν' : ρ.snd = ν' := hρ.snd_eq
  subst hν hν'
  -- The time-`n` laws are those of the splice and of the second coordinate.
  have hZ : P.map (fun ω => spliceAtMeeting ω n) = (κ ^ n : Kernel α α) ∘ₘ ρ.fst := by
    rw [← Measure.markovChainLaw_map_eval, ← Measure.markovChainLaw_map_spliceAtMeeting ρ hη,
      Measure.map_map (measurable_pi_apply n) measurable_spliceAtMeeting]
    rfl
  have hY : P.map (fun ω => (ω n).2) = (κ ^ n : Kernel α α) ∘ₘ ρ.snd := by
    rw [← Measure.markovChainLaw_map_eval,
      ← Measure.markovChainLaw_map_snd_of_isCoupling ρ hη.isCoupling,
      Measure.map_map (measurable_pi_apply n) (by fun_prop)]
    rfl
  have hZm : Measurable fun ω : ℕ → α × α => spliceAtMeeting ω n :=
    (measurable_pi_apply n).comp measurable_spliceAtMeeting
  have hYm : Measurable fun ω : ℕ → α × α => (ω n).2 := by fun_prop
  have hM : MeasurableSet {ω : ℕ → α × α | ∃ k ≤ n, (ω k).1 = (ω k).2} :=
    Filtration.le _ n _ (measurableSet_piLE_exists_le_fst_eq_snd n)
  have hcompl : {ω : ℕ → α × α | ∃ k ≤ n, (ω k).1 = (ω k).2}ᶜ =
      {ω | ∀ k ≤ n, (ω k).1 ≠ (ω k).2} := by
    ext ω
    simp
  have hmass : P.map (fun ω => spliceAtMeeting ω n) univ = P.map (fun ω => (ω n).2) univ := by
    rw [Measure.map_apply hZm .univ, Measure.map_apply hYm .univ, preimage_univ, preimage_univ]
  rw [← hZ, ← hY, etvDist_le_two_mul_iff hmass]
  intro A hA
  -- Off the event of not having met, the splice at time `n` is the second coordinate.
  rw [Measure.map_apply hZm hA, Measure.map_apply hYm hA, ← hcompl]
  calc P ((fun ω => spliceAtMeeting ω n) ⁻¹' A)
      ≤ P ((fun ω => spliceAtMeeting ω n) ⁻¹' A ∩ {ω | ∃ k ≤ n, (ω k).1 = (ω k).2}) +
          P ({ω | ∃ k ≤ n, (ω k).1 = (ω k).2}ᶜ) := by
        rw [← measure_inter_add_sdiff _ hM, sdiff_eq]
        gcongr
        exact inter_subset_right
    _ ≤ P ((fun ω : ℕ → α × α => (ω n).2) ⁻¹' A) +
          P ({ω | ∃ k ≤ n, (ω k).1 = (ω k).2}ᶜ) := by
        gcongr
        rintro ω ⟨hω, hm⟩
        simpa [mem_preimage, spliceAtMeeting_of_exists hm] using hω

/-- **The coupling inequality.** Let every transition `η p` couple `κ p.1` and `κ p.2` and let `ρ`
couple `ν` and `ν'`. Then the total variation distance between the laws at time `n` of the chains
of `κ` started from `ν` and from `ν'` is at most twice the probability that the two coordinates of
the chain of `η` started from `ρ` have not met by time `n`. -/
theorem tvDist_pow_comp_le_of_isCoupling (κ : Kernel α α)
    {η : Kernel (α × α) (α × α)} [IsMarkovKernel η] (hη : κ.IsMarkovCoupling η)
    {ρ : Measure (α × α)} [IsFiniteMeasure ρ] {ν ν' : Measure α} (hρ : IsCoupling ρ ν ν')
    (n : ℕ) :
    tvDist ((κ ^ n : Kernel α α) ∘ₘ ν) ((κ ^ n : Kernel α α) ∘ₘ ν') ≤
      2 * (markovChainLaw ρ η).real {ω | ∀ k ≤ n, (ω k).1 ≠ (ω k).2} := by
  rw [tvDist, measureReal_def, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) (etvDist_pow_comp_le_of_isCoupling κ hη hρ n)

/-- **The coupling inequality for independent copies.** For probability measures `ν` and `ν'`,
the total variation distance between the laws at time `n` of the chains of `κ` started from `ν`
and from `ν'` is at most twice the probability that two independent copies of the chain, started
from `ν` and `ν'`, have not met by time `n`. -/
theorem tvDist_pow_comp_le_parallelComp (κ : Kernel α α) [IsMarkovKernel κ] (ν ν' : Measure α)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (n : ℕ) :
    tvDist ((κ ^ n : Kernel α α) ∘ₘ ν) ((κ ^ n : Kernel α α) ∘ₘ ν') ≤
      2 * (markovChainLaw (ν.prod ν') (κ ∥ₖ κ)).real {ω | ∀ k ≤ n, (ω k).1 ≠ (ω k).2} := by
  exact tvDist_pow_comp_le_of_isCoupling κ (isMarkovCoupling_parallelComp κ)
    (isCoupling_prod ν ν') n

/-- **The coupling inequality for events.** Let `η` be a Markovian coupling of `κ` and let `ρ`
couple `ν` and `ν'`. Run the chain of `η` from `ρ` and let `τ` be the first time its two
coordinates agree. Then for every set `B`, the probabilities that the chains of `κ` started from
`ν` and from `ν'` are in `B` at time `n` differ by at most `ℙ(n < τ)`. -/
theorem abs_measureReal_pow_comp_sub_le_of_isCoupling (κ : Kernel α α)
    {η : Kernel (α × α) (α × α)} [IsMarkovKernel η] (hη : κ.IsMarkovCoupling η)
    {ρ : Measure (α × α)} [IsFiniteMeasure ρ] {ν ν' : Measure α} (hρ : IsCoupling ρ ν ν')
    (n : ℕ) (B : Set α) :
    |((κ ^ n : Kernel α α) ∘ₘ ν).real B - ((κ ^ n : Kernel α α) ∘ₘ ν').real B| ≤
      (markovChainLaw ρ η).real
        {ω | (n : WithTop ℕ) < Function.hittingAfter (fun k ↦ ω k) (diagonal α) 0} := by
  have : IsMarkovKernel κ := hη.isMarkovKernel_iff.mp inferInstance
  have hν : ρ.fst = ν := hρ.fst_eq
  have hν' : ρ.snd = ν' := hρ.snd_eq
  subst hν hν'
  have hmass : ((κ ^ n : Kernel α α) ∘ₘ ρ.fst) univ = ((κ ^ n : Kernel α α) ∘ₘ ρ.snd) univ := by
    rw [Measure.comp_apply_univ, Measure.comp_apply_univ, Measure.fst_univ, Measure.snd_univ]
  have hset : {ω : ℕ → α × α | (n : WithTop ℕ) <
      Function.hittingAfter (fun k ↦ ω k) (diagonal α) 0} = {ω | ∀ k ≤ n, (ω k).1 ≠ (ω k).2} := by
    ext ω
    exact lt_hittingAfter_diagonal_iff (u := fun k (ω : ℕ → α × α) ↦ ω k)
  rw [hset]
  linarith [abs_measureReal_sub_le_tvDist_div_two hmass B,
    tvDist_pow_comp_le_of_isCoupling κ hη hρ n]

end ProbabilityTheory.Kernel
