/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.HittingTime
public import TauCeti.Topology.Order.Cadlag
import TauCeti.Data.Set.Card
import TauCeti.Topology.Order.Cadlag.Counting
import TauCeti.Topology.Order.LeftRight
import TauCeti.Topology.Order.Monotone.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Deterministic simple counting paths

`TauCeti.Probability.IsSimpleCountingPath` packages the pathwise regularity of a standard counting
trajectory `f : ℝ≥0 → ℕ`: it starts at `0`, is monotone and right-continuous, and has jumps from the
left of size at most `1` at every positive time. From these four properties it follows that `f` is
càdlàg, continuous at `0`, has only finitely many discontinuities on each bounded interval `[0, T]`,
satisfies `leftLim f t + 1 = f t` at every discontinuity, and attains each level `c` at any finite
first hitting time of `Set.Ici c`, which then strictly precedes the hit of `c + 1` (and of any
higher level `c₂ > c`). On each bounded interval `[0, T]` there is a uniform `δ > 0` such that `f`
increases by at most one over every window of length less than `δ`.

The simple counting paths are the counting functions `t ↦ #(A ∩ [0, t])` of the locally finite sets
`A` of positive times (`TauCeti.Probability.isSimpleCountingPath_iff_exists_ncard`): such a path
counts its own discontinuities
(`TauCeti.Probability.IsSimpleCountingPath.eq_ncard_not_continuousAt`).

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter I, §3.
* O. Kallenberg, *Foundations of Modern Probability*, third edition, Springer, 2021, Theorem 15.2.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

/-- A trajectory `f : ℝ≥0 → ℕ` is a **simple counting path** if it starts at `0`, is monotone and
right-continuous, and jumps from the left by at most `1` at every positive time. -/
structure IsSimpleCountingPath (f : ℝ≥0 → ℕ) : Prop where
  /-- The count at time `0` is `0`. -/
  apply_zero : f 0 = 0
  /-- The count is nondecreasing in time. -/
  monotone : Monotone f
  /-- The count is right-continuous at every time. -/
  isRightContinuous : IsRightContinuous f
  /-- At every positive time `t`, some strictly earlier time `s < t` satisfies `f t ≤ f s + 1`. -/
  le_add_one ⦃t : ℝ≥0⦄ : 0 < t → ∃ s < t, f t ≤ f s + 1

namespace IsSimpleCountingPath

/-- The identically zero path is a simple counting path. -/
@[simp]
theorem zero : IsSimpleCountingPath 0 where
  apply_zero := rfl
  monotone := monotone_const
  isRightContinuous _ := tendsto_const_nhds
  le_add_one _ ht := ⟨0, ht, by simp⟩

/-- A constant zero lambda path is a simple counting path. -/
@[simp]
theorem fun_zero : IsSimpleCountingPath fun _ ↦ 0 :=
  zero

/-- Every simple counting path is càdlàg. -/
theorem isCadlag {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f) : IsCadlag f :=
  hf.monotone.isCadlag hf.isRightContinuous

/-- Coercing a simple counting path to `ℝ` preserves the càdlàg property. -/
theorem isCadlag_natCast {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f) :
    IsCadlag fun t ↦ (f t : ℝ) :=
  hf.isCadlag.continuous_comp continuous_of_discreteTopology

/-- A simple counting path is continuous at `0`. -/
theorem continuousAt_zero {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f) : ContinuousAt f 0 :=
  (hf.isRightContinuous 0).continuousAt_of_isBot fun _ ↦ zero_le

/-- A simple counting path has only finitely many discontinuities on each interval `[0, T]`. -/
theorem finite_Iic_not_continuousAt {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f) (T : ℝ≥0) :
    {t ∈ Iic T | ¬ ContinuousAt f t}.Finite := by
  have hIic : (Iic T : Set ℝ≥0) = Icc 0 T := by
    ext t
    simp
  rw [hIic]
  exact hf.monotone.finite_Icc_not_continuousAt 0 T

/-- At every discontinuity of a simple counting path, its left limit is one below its current
value. Positivity of `t` is automatic because a simple counting path is continuous at `0`. -/
theorem leftLim_add_one_eq_of_not_continuousAt {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f)
    {t : ℝ≥0} (ht : ¬ ContinuousAt f t) :
    leftLim f t + 1 = f t := by
  have ht0 : 0 < t := pos_iff_ne_zero.mpr fun h ↦ ht (h ▸ hf.continuousAt_zero)
  exact hf.monotone.leftLim_add_one_eq_of_not_continuousAt (hf.isRightContinuous t) ht
    (hf.le_add_one ht0)

private lemma exists_Ico_le_add_one {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f)
    ⦃t : ℝ≥0⦄ (ht : 0 < t) : ∃ s ∈ Ico 0 t, f t ≤ f s + 1 := by
  obtain ⟨s, hst, hfs⟩ := hf.le_add_one ht
  exact ⟨s, ⟨zero_le, hst⟩, hfs⟩

/-- At a finite hitting time of `Set.Ici c`, a simple counting path takes the exact value `c`. -/
theorem apply_untopA_hittingAfter_Ici {Ω : Type*} {M : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hf : IsSimpleCountingPath (M · ω)) {c : ℕ}
    (hfin : Function.hittingAfter (M · ω) (Ici c) 0 ≠ ⊤) :
    M (Function.hittingAfter (M · ω) (Ici c) 0).untopA ω = c :=
  hf.isRightContinuous.apply_untopA_hittingAfter_Ici_of_le_add_one
    (by simp [hf.apply_zero]) hf.exists_Ico_le_add_one hfin

/-- Along a simple counting path, any finite hitting time of `Set.Ici c` strictly precedes the
hitting time of `Set.Ici (c + 1)`. -/
theorem hittingAfter_Ici_lt_hittingAfter_Ici_add_one {Ω : Type*} {M : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hf : IsSimpleCountingPath (M · ω)) {c : ℕ}
    (hfin : Function.hittingAfter (M · ω) (Ici c) 0 ≠ ⊤) :
    Function.hittingAfter (M · ω) (Ici c) 0 < Function.hittingAfter (M · ω) (Ici (c + 1)) 0 :=
  hf.isRightContinuous.hittingAfter_Ici_lt_hittingAfter_Ici_add_one_of_le_add_one
    (by simp [hf.apply_zero]) hf.exists_Ico_le_add_one hfin

/-- Along a simple counting path, any finite hitting time of `Set.Ici c₁` strictly precedes the
hitting time of `Set.Ici c₂` whenever `c₁ < c₂`. -/
theorem hittingAfter_Ici_lt_of_lt {Ω : Type*} {M : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hf : IsSimpleCountingPath (M · ω)) {c₁ c₂ : ℕ} (hc : c₁ < c₂)
    (hfin : Function.hittingAfter (M · ω) (Ici c₁) 0 ≠ ⊤) :
    Function.hittingAfter (M · ω) (Ici c₁) 0 < Function.hittingAfter (M · ω) (Ici c₂) 0 :=
  (hf.hittingAfter_Ici_lt_hittingAfter_Ici_add_one hfin).trans_le
    (Function.hittingAfter_set_antitone (M · ω) 0 (Ici_subset_Ici.mpr hc))

/-- On a bounded interval `[0, T]`, a simple counting path increases by at most one over every
window of length less than some uniform `δ > 0`: no two jumps up to time `T` are closer than `δ`.
-/
theorem exists_pos_forall_le_add_one {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f) (T : ℝ≥0) :
    ∃ δ > (0 : ℝ≥0), ∀ ⦃a b : ℝ≥0⦄, a ≤ b → b ≤ T → b < a + δ → f b ≤ f a + 1 := by
  -- Each time has an open neighbourhood over which `f` increases by at most one: `f` is constant
  -- on some `[t, u)` by right-continuity, and some `s < t` has `f t ≤ f s + 1`.
  have hloc (t : ℝ≥0) : ∃ U : Set ℝ≥0, IsOpen U ∧ t ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≤ b → f b ≤ f a + 1 := by
    obtain ⟨u, htu, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (hf.isRightContinuous.eventually_eq t)
    have hle (b : ℝ≥0) (hb : b < u) : f b ≤ f t := by
      rcases lt_or_ge t b with h | h
      · exact (hsub ⟨h, hb⟩).le
      · exact hf.monotone h
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨Iio u, isOpen_Iio, htu, fun a _ b hb _ ↦
        (hle b hb).trans ((hf.monotone zero_le).trans (Nat.le_succ _))⟩
    · obtain ⟨s, hst, hs⟩ := hf.le_add_one ht
      exact ⟨Ioo s u, isOpen_Ioo, ⟨hst, htu⟩, fun a ha b hb _ ↦
        (hle b hb.2).trans (hs.trans (Nat.add_le_add_right (hf.monotone ha.1.le) 1))⟩
  choose U hUo hmem hU using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := 0) (b := T))
    hUo fun t _ ↦ mem_iUnion.2 ⟨t, hmem t⟩
  refine ⟨⟨δ, hδ.le⟩, by exact_mod_cast hδ, fun a b hab hbT hlt ↦ ?_⟩
  obtain ⟨i, hi⟩ := hball a ⟨zero_le, hab.trans hbT⟩
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlt' : (b : ℝ) < a + δ := by exact_mod_cast hlt
  refine hU i a (hi (Metric.mem_ball_self hδ)) b (hi ?_) hab
  rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
  constructor <;> linarith

/-- The value at `t` of a simple counting path is the number of its discontinuities in `[0, t]`,
which are finitely many by `finite_Iic_not_continuousAt`. -/
theorem eq_ncard_not_continuousAt {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f) (t : ℝ≥0) :
    f t = ({s | ¬ ContinuousAt f s} ∩ Iic t).ncard := by
  have hA (t : ℝ≥0) : ({s | ¬ ContinuousAt f s} ∩ Iic t).Finite := by
    rw [ofPred_inter_eq_sep]
    exact hf.finite_Iic_not_continuousAt t
  set A : Set ℝ≥0 := {s | ¬ ContinuousAt f s}
  -- The difference with the counting function of `A` is continuous, as both functions have the
  -- same jumps.
  have hsub {l : Filter ℝ≥0} {a b : ℕ} (hfa : Tendsto f l (𝓝 a))
      (hgb : Tendsto (fun t ↦ (A ∩ Iic t).ncard) l (𝓝 b)) :
      Tendsto (fun t ↦ (f t : ℤ) - (A ∩ Iic t).ncard) l (𝓝 (a - b)) :=
    ((continuous_of_discreteTopology (f := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2)).tendsto (a, b)).comp
      (hfa.prodMk_nhds hgb)
  have hcont : Continuous fun t ↦ (f t : ℤ) - (A ∩ Iic t).ncard := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    by_cases ht : t ∈ A
    · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_,
        hsub (hf.isRightContinuous t) ((isCadlag_ncard_inter_Iic hA).isRightContinuous t)⟩
      have hlt := (hA t).subset (inter_subset_inter_right A Iio_subset_Iic_self)
      have heq : ((leftLim f t : ℕ) : ℤ) - (A ∩ Iio t).ncard = f t - (A ∩ Iic t).ncard := by
        rw [← hf.leftLim_add_one_eq_of_not_continuousAt ht, hlt.ncard_inter_Iic_of_mem ht]
        lia
      rw [ContinuousWithinAt, ← heq]
      exact hsub (hf.monotone.tendsto_leftLim t) hlt.tendsto_ncard_inter_Iic_nhdsLT
    · exact hsub (not_not.1 ht) (continuousAt_ncard_inter_Iic hA ht)
  have h0 : A ∩ Iic 0 = ∅ := by
    rw [isBot_zero.isMin.Iic_eq, inter_singleton_eq_empty]
    exact not_not.2 hf.continuousAt_zero
  have := hcont.isConst_of_preconnectedSpace t 0
  simp only [hf.apply_zero, h0, ncard_empty] at this
  lia

end IsSimpleCountingPath

/-- The counting function `t ↦ #(A ∩ [0, t])` of a locally finite set `A` of positive times is a
simple counting path. -/
theorem isSimpleCountingPath_ncard_inter_Iic {A : Set ℝ≥0} (hA : ∀ t, (A ∩ Iic t).Finite)
    (h0 : 0 ∉ A) : IsSimpleCountingPath fun t ↦ (A ∩ Iic t).ncard where
  apply_zero := by simp [isBot_zero.isMin.Iic_eq, h0]
  monotone := monotone_ncard_inter_Iic hA
  isRightContinuous := (isCadlag_ncard_inter_Iic hA).isRightContinuous
  le_add_one t ht := by
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hlt : (A ∩ Iio t).Finite :=
      (hA t).subset (inter_subset_inter_right A Iio_subset_Iic_self)
    obtain ⟨s, hs, hst⟩ := (hlt.eventually_nhdsLT_inter_Iic_eq.and self_mem_nhdsWithin).exists
    refine ⟨s, hst, ?_⟩
    rw [hs, ← insert_Iio]
    exact (ncard_le_ncard (by grind) (hlt.insert t)).trans (ncard_insert_le _ _)

/-- A function `f : ℝ≥0 → ℕ` is a simple counting path if and only if it is the counting function
`t ↦ #(A ∩ [0, t])` of a locally finite set `A` of positive times. -/
theorem isSimpleCountingPath_iff_exists_ncard {f : ℝ≥0 → ℕ} :
    IsSimpleCountingPath f ↔
      ∃ A : Set ℝ≥0, 0 ∉ A ∧ (∀ t, (A ∩ Iic t).Finite) ∧ f = fun t ↦ (A ∩ Iic t).ncard := by
  refine ⟨fun hf ↦ ⟨{t | ¬ ContinuousAt f t}, fun h ↦ h hf.continuousAt_zero, fun t ↦ ?_,
    funext hf.eq_ncard_not_continuousAt⟩, ?_⟩
  · rw [ofPred_inter_eq_sep]
    exact hf.finite_Iic_not_continuousAt t
  · rintro ⟨A, h0, hA, rfl⟩
    exact isSimpleCountingPath_ncard_inter_Iic hA h0

end TauCeti.Probability
