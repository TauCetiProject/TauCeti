/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Independence.Limit
import TauCeti.Probability.Independence.Process.AppendIncrement
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Topology.Algebra.Group.Metrizable

/-!
# Convergence of the finite-dimensional laws of processes with independent increments

Let `X i` be processes with independent increments, indexed by a linear order with a least element
`⊥` and almost surely equal to `0` at `⊥`, and let `Y` be another such process. If every increment
`X i t - X i s`, `s ≤ t`, converges in distribution to `Y t - Y s`, then the vector of the values of
`X i` at finitely many times converges in distribution to that of `Y`
(`ProbabilityTheory.HasIndepIncrements.tendstoInDistribution_finset`). The processes may live on
different probability spaces.

This is the convergence form of `ProbabilityTheory.HasIndepIncrements.identDistrib_finset`, by which
the laws of the increments determine the finite-dimensional laws. The proof adds the times one by
one in increasing order: the increment from the last time to the new one is independent of the
values at the previous times, so it converges jointly with them.

Conversely, the limit need not be assumed to have independent increments when the finite-dimensional
laws converge: independent increments pass to such limits
(`ProbabilityTheory.HasIndepIncrements.of_tendstoInDistribution`).
-/

public section

open MeasureTheory Filter Finset

namespace ProbabilityTheory

/-- **Independent increments pass to limits of the finite-dimensional laws.** If the processes
`X i` have independent increments and their values at any finite set of times converge jointly in
distribution to those of `Y`, then `Y` has independent increments. -/
theorem HasIndepIncrements.of_tendstoInDistribution {ι T E Ω' : Type*} [Preorder T]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω'] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Q : Measure Ω'} [IsProbabilityMeasure Q] {l : Filter ι}
    [l.NeBot] [TopologicalSpace E] [SecondCountableTopology E]
    [TopologicalSpace.PseudoMetrizableSpace E] [Sub E] [ContinuousSub E] [MeasurableSpace E]
    [BorelSpace E]
    {X : ∀ i, T → Ω i → E} {Y : T → Ω' → E} (hX : ∀ i, HasIndepIncrements (X i) (P i))
    (h : ∀ I : Finset T,
      TendstoInDistribution (fun i ω (t : I) ↦ X i t ω) l (fun ω (t : I) ↦ Y t ω) P Q) :
    HasIndepIncrements Y Q := by
  classical
  intro n t ht
  -- The increments are a continuous function of the values at the times `t i`.
  let c (i : Fin (n + 1)) : Finset.univ.image t :=
    ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  have hc : Continuous fun (x : Finset.univ.image t → E) (i : Fin n) ↦
      x (c i.succ) - x (c i.castSucc) :=
    continuous_pi fun _ ↦ (continuous_apply _).sub (continuous_apply _)
  exact .of_tendstoInDistribution (fun i ↦ hX i n t ht)
    ((h (Finset.univ.image t)).continuous_comp hc)

variable {ι T E Ω' : Type*} [LinearOrder T] [OrderBot T] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω'] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {Q : Measure Ω'} [IsProbabilityMeasure Q] {l : Filter ι}
  [TopologicalSpace E] [SecondCountableTopology E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [MeasurableSpace E] [BorelSpace E]

/-- The form of `HasIndepIncrements.tendstoInDistribution_finset` for processes with measurable
coordinates. -/
private theorem tendstoInDistribution_finset_of_measurable {X : ∀ i, T → Ω i → E} {Y : T → Ω' → E}
    (hX : ∀ i, HasIndepIncrements (X i) (P i)) (hY : HasIndepIncrements Y Q)
    (hmX : ∀ i t, Measurable (X i t)) (hmY : ∀ t, Measurable (Y t))
    (h0X : ∀ i, ∀ᵐ ω ∂P i, X i ⊥ ω = 0) (h0Y : ∀ᵐ ω ∂Q, Y ⊥ ω = 0)
    (h : ∀ s t, s ≤ t → TendstoInDistribution (fun i ω ↦ X i t ω - X i s ω) l
      (fun ω ↦ Y t ω - Y s ω) P Q) (I : Finset T) :
    TendstoInDistribution (fun i ω (t : I) ↦ X i t ω) l (fun ω (t : I) ↦ Y t ω) P Q := by
  classical
  have := IsTopologicalAddGroup.pseudoMetrizableSpace E
  induction I using Finset.induction_on_max with
  | empty =>
    exact (TendstoInDistribution.const_const (c := (0 : (∅ : Finset T) → E))).congr
      (fun _ ↦ ae_of_all _ fun _ ↦ Subsingleton.elim _ _)
      (ae_of_all _ fun _ ↦ Subsingleton.elim _ _)
  | insert a I haI ih =>
    -- append the increment from the last time before `a`, or from `⊥` if there is none
    have hu (i) (hi : i ∈ I) : i ≤ I.sup id := le_sup (f := id) hi
    have hua : I.sup id ≤ a := Finset.sup_le fun i hi ↦ (haI i hi).le
    have hpair := (ih.prodMk_of_indepFun (h _ a hua)
      (fun i ↦ (hX i).indepFun_finset_sub (hmX i) (h0X i) I hu hua)
      (hY.indepFun_finset_sub hmY h0Y I hu hua)).continuous_comp (I.continuous_appendIncrement a)
    refine hpair.congr (fun i ↦ ?_) ?_
    · filter_upwards [h0X i] with ω hω using I.appendIncrement_sub a (z := (X i · ω)) hω
    · filter_upwards [h0Y] with ω hω using I.appendIncrement_sub a (z := (Y · ω)) hω

/-- **Convergence of finite-dimensional laws from convergence of increments.** Let the processes
`X i` and `Y` have independent increments and vanish almost surely at the least time `⊥`. If for all
`s ≤ t` the increment `X i t - X i s` converges in distribution to `Y t - Y s`, then for every
finite set `I` of times the vector `(X i t)_{t ∈ I}` converges in distribution to
`(Y t)_{t ∈ I}`. The coordinates of the processes are almost everywhere measurable, because the
increments from `⊥` are. -/
theorem HasIndepIncrements.tendstoInDistribution_finset {X : ∀ i, T → Ω i → E} {Y : T → Ω' → E}
    (hX : ∀ i, HasIndepIncrements (X i) (P i)) (hY : HasIndepIncrements Y Q)
    (h0X : ∀ i, ∀ᵐ ω ∂P i, X i ⊥ ω = 0) (h0Y : ∀ᵐ ω ∂Q, Y ⊥ ω = 0)
    (h : ∀ s t, s ≤ t → TendstoInDistribution (fun i ω ↦ X i t ω - X i s ω) l
      (fun ω ↦ Y t ω - Y s ω) P Q) (I : Finset T) :
    TendstoInDistribution (fun i ω (t : I) ↦ X i t ω) l (fun ω (t : I) ↦ Y t ω) P Q := by
  have hmX (i : ι) (t : T) : AEMeasurable (X i t) (P i) :=
    ((h ⊥ t bot_le).forall_aemeasurable i).congr <| by
      filter_upwards [h0X i] with ω hω using by simp [hω]
  have hmY (t : T) : AEMeasurable (Y t) Q :=
    (h ⊥ t bot_le).aemeasurable_limit.congr <| by
      filter_upwards [h0Y] with ω hω using by simp [hω]
  -- pass to measurable versions of the coordinates
  have hXe (i : ι) (t : T) : X i t =ᵐ[P i] (hmX i t).mk := (hmX i t).ae_eq_mk
  have hYe (t : T) : Y t =ᵐ[Q] (hmY t).mk := (hmY t).ae_eq_mk
  have hlim := tendstoInDistribution_finset_of_measurable (l := l) (P := P) (Q := Q)
    (X := fun i t ↦ (hmX i t).mk) (Y := fun t ↦ (hmY t).mk)
    (fun i n t ht ↦ (hX i n t ht).congr fun j ↦ (hXe i _).sub (hXe i _))
    (fun n t ht ↦ (hY n t ht).congr fun j ↦ (hYe _).sub (hYe _))
    (fun i t ↦ (hmX i t).measurable_mk) (fun t ↦ (hmY t).measurable_mk)
    (fun i ↦ (hXe i ⊥).symm.trans (h0X i)) ((hYe ⊥).symm.trans h0Y)
    (fun s t hst ↦ (h s t hst).congr (fun i ↦ (hXe i t).sub (hXe i s)) ((hYe t).sub (hYe s))) I
  refine hlim.congr (fun i ↦ ?_) ?_
  · filter_upwards [ae_all_iff.2 fun t : I ↦ hXe i t] with ω hω using funext fun t ↦ (hω t).symm
  · filter_upwards [ae_all_iff.2 fun t : I ↦ hYe t] with ω hω using funext fun t ↦ (hω t).symm

end ProbabilityTheory
