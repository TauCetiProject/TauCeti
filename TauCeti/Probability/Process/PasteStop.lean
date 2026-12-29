/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.LocalProperty

/-!
# Pasting processes along a sequence of random times

Suppose that a process `X`, stopped along a localizing sequence `τ`, has decompositions
`1_{τ n > ⊥} X^{τ n} = M n + A n` into processes of two classes, for instance local martingales and
processes with finite variation. Nothing relates the decompositions for different `n`, so the
stages `M n` need not be the stopped versions of a single process. Pasting repairs this without
appealing to any uniqueness of the decomposition.

For processes `A n`, `MeasureTheory.pasteStop τ A n` is the sum of `1_{τ 0 > ⊥} (A 0)^{τ 0}` and
of the differences `1_{τ (k + 1) > ⊥} (A (k + 1))^{τ (k + 1)} - 1_{τ k > ⊥} (A (k + 1))^{τ k}`, for
`k < n`. So it follows the increments of `A (k + 1)` between the times `τ k` and `τ (k + 1)`
(`MeasureTheory.pasteStop_succ_sub_pasteStop_succ`); if `τ k = ⊥ < τ (k + 1)`, then the initial
value of `A (k + 1)` is added as well. For a nondecreasing sequence `τ`:

* the pasted stages are compatible: stopping the stage `m` at `τ n`, for `n ≤ m`, gives the stage
  `n` (`MeasureTheory.stopIndicator_pasteStop_apply_of_le`, and
  `MeasureTheory.stopIndicator_pasteStop_indist` for almost surely nondecreasing times);
* pasting is additive in `A` (`MeasureTheory.pasteStop_add`), and pasting the stopped versions of
  one process gives them back (`MeasureTheory.pasteStop_stopIndicator_apply`), so decompositions of
  the stopped versions of one process are pasted to decompositions of the same stopped versions
  (`MeasureTheory.pasteStop_add_pasteStop_apply`);
* if every `τ n` is a stopping time, pasting preserves stable properties which are closed under
  differences (`ProbabilityTheory.IsStable.pasteStop`). More generally a property closed under
  differences passes from the processes `1_{τ k > ⊥} (A j)^{τ k}` to the pasted ones
  (`MeasureTheory.pasteStop_induction`). Pasting also preserves nondecreasing paths, a property
  which is not closed under differences (`Monotone.pasteStop`).

Hence a process which is locally a sum of a process satisfying `p` and one satisfying `q` has, along
a localizing sequence, compatible decompositions of this kind
(`ProbabilityTheory.Locally.exists_compatible_add`). On a right-continuous filtration indexed by a
time order with countable cofinality, it is enough that `1_{σ > ⊥} X^σ` is such a sum for stopping
times `σ` which exceed any given time outside events of arbitrarily small measure
(`ProbabilityTheory.IsStable.exists_compatible_add_of_forall_exists_measure_le`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Chapter I, §4c.

## Provenance

`MeasureTheory.pasteStop` and its additivity, compatibility and telescoping lemmas are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, copyright 2026 Rémy Degenne, where they are
used to prove that being a semimartingale is a local property. There the times are nondecreasing
at every sample point; here the statements are pathwise, so that almost surely nondecreasing times
are allowed.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [AddCommGroup E]
  {τ : ℕ → Ω → WithTop ι} {A B : ℕ → ι → Ω → E} {ω : Ω}

/-- The processes `A n` pasted along the random times `τ n`: `pasteStop τ A 0` is
`1_{τ 0 > ⊥} (A 0)^{τ 0}`, and `pasteStop τ A (n + 1)` adds to `pasteStop τ A n` the difference
`1_{τ (n + 1) > ⊥} (A (n + 1))^{τ (n + 1)} - 1_{τ n > ⊥} (A (n + 1))^{τ n}`. At a sample point where
`⊥ < τ n ≤ τ (n + 1)`, this is the increment of `A (n + 1)` from `τ n` to `τ (n + 1)`, up to the
current time. Where `τ n = ⊥`, the second term vanishes, so the initial value of `A (n + 1)` is not
subtracted. -/
noncomputable def pasteStop (τ : ℕ → Ω → WithTop ι) (A : ℕ → ι → Ω → E) : ℕ → ι → Ω → E
  | 0 => stopIndicator (τ 0) (A 0)
  | n + 1 => pasteStop τ A n +
      (stopIndicator (τ (n + 1)) (A (n + 1)) - stopIndicator (τ n) (A (n + 1)))

@[simp]
theorem pasteStop_zero (τ : ℕ → Ω → WithTop ι) (A : ℕ → ι → Ω → E) :
    pasteStop τ A 0 = stopIndicator (τ 0) (A 0) := by
  rw [pasteStop]

/-- The recursion defining `pasteStop`. -/
theorem pasteStop_succ (τ : ℕ → Ω → WithTop ι) (A : ℕ → ι → Ω → E) (n : ℕ) :
    pasteStop τ A (n + 1) = pasteStop τ A n +
      (stopIndicator (τ (n + 1)) (A (n + 1)) - stopIndicator (τ n) (A (n + 1))) := by
  rw [pasteStop]

/-- The value of `pasteStop τ A n` at a sample point and a time `t` depends only on the paths of
`A 0`, …, `A n` at that point up to time `t`. -/
theorem pasteStop_apply_congr {n : ℕ} {t : ι} (h : ∀ k ≤ n, ∀ s ≤ t, A k s ω = B k s ω) :
    pasteStop τ A n t ω = pasteStop τ B n t ω := by
  induction n with
  | zero => simpa using stopIndicator_apply_congr rfl (h 0 le_rfl)
  | succ n ih =>
    simp only [pasteStop_succ, Pi.add_apply, Pi.sub_apply]
    rw [ih fun k hk ↦ h k (hk.trans n.le_succ),
      stopIndicator_apply_congr rfl (h (n + 1) le_rfl),
      stopIndicator_apply_congr rfl (h (n + 1) le_rfl)]

/-- Pasting is additive in the pasted processes. -/
@[simp]
theorem pasteStop_add (τ : ℕ → Ω → WithTop ι) (A B : ℕ → ι → Ω → E) (n : ℕ) :
    pasteStop τ (A + B) n = pasteStop τ A n + pasteStop τ B n := by
  induction n with
  | zero => simp [stopIndicator_add]
  | succ n ih =>
    simp only [pasteStop_succ, ih, Pi.add_apply, stopIndicator_add]
    abel

/-- Pasting copies of a single process gives its stopped versions. -/
@[simp]
theorem pasteStop_const (τ : ℕ → Ω → WithTop ι) (X : ι → Ω → E) (n : ℕ) :
    pasteStop τ (fun _ ↦ X) n = stopIndicator (τ n) X := by
  induction n with
  | zero => simp
  | succ n ih => rw [pasteStop_succ, ih, add_sub_cancel]

/-- At a sample point where all the processes `A k` vanish at the initial time, so do the pasted
ones. -/
@[simp]
theorem pasteStop_apply_bot (hA : ∀ k, A k ⊥ ω = 0) (n : ℕ) : pasteStop τ A n ⊥ ω = 0 := by
  induction n with
  | zero => simp [indicator_apply, hA]
  | succ n ih => simp [pasteStop_succ, ih, indicator_apply, hA]

/-- If all the processes `A k` vanish at the initial time, then so do the pasted ones. -/
@[simp]
theorem pasteStop_bot (hA : ∀ k, A k ⊥ = 0) (n : ℕ) : pasteStop τ A n ⊥ = 0 :=
  funext fun ω ↦ pasteStop_apply_bot (fun k ↦ congrFun (hA k) ω) n

/-- A property of processes which is closed under differences and holds for all the processes
`1_{τ k > ⊥} (A j)^{τ k}` holds for the pasted processes. -/
theorem pasteStop_induction {p : (ι → Ω → E) → Prop} (hsub : ∀ Y Z, p Y → p Z → p (Y - Z))
    (h : ∀ k j, p (stopIndicator (τ k) (A j))) (n : ℕ) : p (pasteStop τ A n) := by
  induction n with
  | zero => simpa using h 0 0
  | succ n ih =>
    rw [pasteStop_succ, ← neg_sub, ← sub_eq_add_neg]
    exact hsub _ _ ih (hsub _ _ (h _ _) (h _ _))

/-- At a sample point where the times `τ` are nondecreasing, `pasteStop τ A n` is already stopped at
`τ n`, so stopping it at a later time `τ m` does not change it. -/
theorem stopIndicator_pasteStop_apply_of_ge (hτ : Monotone (τ · ω)) (A : ℕ → ι → Ω → E) {n m : ℕ}
    (hnm : n ≤ m) (t : ι) :
    stopIndicator (τ m) (pasteStop τ A n) t ω = pasteStop τ A n t ω := by
  induction n with
  | zero => rw [pasteStop_zero, stopIndicator_stopIndicator_apply_of_ge (hτ hnm)]
  | succ n ih =>
    rw [pasteStop_succ, stopIndicator_add, stopIndicator_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [ih (n.le_succ.trans hnm), stopIndicator_stopIndicator_apply_of_ge (hτ hnm),
      stopIndicator_stopIndicator_apply_of_ge (hτ (n.le_succ.trans hnm))]

/-- **Compatibility of the pasted stages**: at a sample point where the times `τ` are nondecreasing,
stopping `pasteStop τ A m` at `τ n`, for `n ≤ m`, gives `pasteStop τ A n`. -/
theorem stopIndicator_pasteStop_apply_of_le (hτ : Monotone (τ · ω)) (A : ℕ → ι → Ω → E) {n m : ℕ}
    (hnm : n ≤ m) (t : ι) :
    stopIndicator (τ n) (pasteStop τ A m) t ω = pasteStop τ A n t ω := by
  induction m, hnm using Nat.le_induction with
  | base => exact stopIndicator_pasteStop_apply_of_ge hτ A le_rfl t
  | succ m hnm ih =>
    rw [pasteStop_succ, stopIndicator_add, stopIndicator_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [ih, stopIndicator_stopIndicator_apply_of_le (hτ (hnm.trans m.le_succ)),
      stopIndicator_stopIndicator_apply_of_le (hτ hnm), sub_self, add_zero]

/-- At a sample point where the times `τ` are nondecreasing, pasting the stopped versions
`1_{τ n > ⊥} X^{τ n}` of a single process gives them back. -/
theorem pasteStop_stopIndicator_apply (hτ : Monotone (τ · ω)) (X : ι → Ω → E) (n : ℕ) (t : ι) :
    pasteStop τ (fun k ↦ stopIndicator (τ k) X) n t ω = stopIndicator (τ n) X t ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pasteStop_succ, Pi.add_apply, Pi.sub_apply]
    rw [ih, stopIndicator_stopIndicator_apply_of_le le_rfl,
      stopIndicator_stopIndicator_apply_of_le (hτ n.le_succ), add_sub_cancel]

/-- At a sample point where the times `τ` are nondecreasing, `pasteStop τ A n` is constant from the
time `τ n` on. -/
theorem pasteStop_apply_eq_of_le (hτ : Monotone (τ · ω)) (A : ℕ → ι → Ω → E) {n : ℕ} {s t : ι}
    (hs : τ n ω ≤ s) (hst : s ≤ t) : pasteStop τ A n t ω = pasteStop τ A n s ω := by
  rw [← stopIndicator_pasteStop_apply_of_ge hτ A le_rfl t,
    ← stopIndicator_pasteStop_apply_of_ge hτ A le_rfl s, stopIndicator_apply_eq_of_le hs hst]

/-- At a sample point where the times `τ` are nondecreasing, `pasteStop τ A (n + 1)` has the same
increments as `A (n + 1)` between the times `τ n` and `τ (n + 1)`. -/
theorem pasteStop_succ_sub_pasteStop_succ (hτ : Monotone (τ · ω)) (A : ℕ → ι → Ω → E) {n : ℕ}
    {s t : ι} (hs : τ n ω ≤ s) (hst : s ≤ t) (ht : t ≤ τ (n + 1) ω) :
    pasteStop τ A (n + 1) t ω - pasteStop τ A (n + 1) s ω = A (n + 1) t ω - A (n + 1) s ω := by
  obtain rfl | hlt := hst.eq_or_lt
  · simp
  have hpos : ⊥ < τ (n + 1) ω := (WithTop.coe_lt_coe.2 (bot_le.trans_lt hlt)).trans_le ht
  have hs' : (s : WithTop ι) ≤ τ (n + 1) ω := (WithTop.coe_le_coe.2 hst).trans ht
  simp only [pasteStop_succ, Pi.add_apply, Pi.sub_apply]
  rw [pasteStop_apply_eq_of_le hτ A hs hst, stopIndicator_apply_eq_of_le hs hst,
    stopIndicator_apply_of_le hpos ht, stopIndicator_apply_of_le hpos hs']
  abel

/-- **Decompositions of the stages are pasted.** At a sample point where the times `τ` are
nondecreasing, if `1_{τ k > ⊥} X^{τ k} = A k + B k` for all `k`, then the pasted processes give
decompositions of the same stopped processes. -/
theorem pasteStop_add_pasteStop_apply (hτ : Monotone (τ · ω)) {X : ι → Ω → E}
    (h : ∀ k t, stopIndicator (τ k) X t ω = A k t ω + B k t ω) (n : ℕ) (t : ι) :
    pasteStop τ A n t ω + pasteStop τ B n t ω = stopIndicator (τ n) X t ω := by
  rw [← pasteStop_stopIndicator_apply hτ X n t, ← Pi.add_apply, ← Pi.add_apply, ← pasteStop_add]
  exact pasteStop_apply_congr fun k _ s _ ↦ (h k s).symm

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Compatibility of the pasted stages**: for almost surely nondecreasing times `τ`, stopping
`pasteStop τ A m` at `τ n`, for `n ≤ m`, gives `pasteStop τ A n` up to indistinguishability. -/
theorem stopIndicator_pasteStop_indist (hτ : ∀ᵐ ω ∂P, Monotone (τ · ω)) (A : ℕ → ι → Ω → E)
    {n m : ℕ} (hnm : n ≤ m) : stopIndicator (τ n) (pasteStop τ A m) ≡ᵐ[P] pasteStop τ A n :=
  hτ.mono fun _ hω ↦ stopIndicator_pasteStop_apply_of_le hω A hnm

end MeasureTheory

/-- At a sample point where the times `τ` are nondecreasing, pasting processes with nondecreasing
paths gives processes with nondecreasing paths. -/
protected theorem Monotone.pasteStop {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [AddCommGroup E]
    [Preorder E] [IsOrderedAddMonoid E] {τ : ℕ → Ω → WithTop ι} {A : ℕ → ι → Ω → E} {ω : Ω}
    (hA : ∀ k, Monotone (A k · ω)) (hτ : Monotone (τ · ω)) (n : ℕ) :
    Monotone (MeasureTheory.pasteStop τ A n · ω) := by
  induction n with
  | zero => simpa using (hA 0).stopIndicator
  | succ n ih =>
    intro s t hst
    simp only [pasteStop_succ, Pi.add_apply, Pi.sub_apply]
    refine add_le_add (ih hst) ?_
    rcases le_total (τ n ω) s with hs | hs
    · -- From `τ n` on, only the process stopped at `τ (n + 1)` moves.
      rw [stopIndicator_apply_eq_of_le hs hst]
      exact sub_le_sub_right ((hA (n + 1)).stopIndicator hst) _
    · rcases eq_bot_or_bot_lt (τ n ω) with hbot | hpos
      · rw [stopIndicator_apply_of_eq_bot hbot, stopIndicator_apply_of_eq_bot hbot, sub_zero,
          sub_zero]
        exact (hA (n + 1)).stopIndicator hst
      · -- Up to `τ n` the difference vanishes, and afterwards it is nonnegative.
        have hle := hτ n.le_succ
        rw [stopIndicator_apply_of_le (hpos.trans_le hle) (hs.trans hle),
          stopIndicator_apply_of_le hpos hs, sub_self, sub_nonneg,
          ← stopIndicator_stopIndicator_apply_of_le hle, stopIndicator_apply, ite_eq_left hpos]
        exact (hA (n + 1)).stopIndicator (WithTop.untopA_le (min_le_left _ _))

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [AddCommGroup E] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ι mΩ} {P : Measure Ω} {p q : (ι → Ω → E) → Prop}

/-- Pasting along stopping times preserves a stable property which is closed under differences. -/
theorem IsStable.pasteStop (hp : IsStable ℱ p) (hp_sub : ∀ Y Z, p Y → p Z → p (Y - Z))
    {τ : ℕ → Ω → WithTop ι} (hτ : ∀ n, IsStoppingTime ℱ (τ n)) {A : ℕ → ι → Ω → E}
    (hA : ∀ n, p (A n)) (n : ℕ) : p (pasteStop τ A n) :=
  pasteStop_induction hp_sub
    (fun k j ↦ isStable_iff_stopIndicator.1 hp _ (hA j) _ (hτ k)) n

/-- **Compatible decompositions along a localizing sequence.** Let `p` and `q` be stable properties
closed under differences. If `X` is locally the sum of a process satisfying `p` and a process
satisfying `q`, then there are a localizing sequence `τ` and decompositions
`1_{τ n > ⊥} X^{τ n} = M n + A n` of this kind which are compatible: for `n ≤ m`, stopping `M m` and
`A m` at `τ n` gives `M n` and `A n`. All the equalities are up to indistinguishability. -/
theorem Locally.exists_compatible_add [TopologicalSpace ι] [OrderTopology ι] {X : ι → Ω → E}
    (hp : IsStable ℱ p) (hp_sub : ∀ Y Z, p Y → p Z → p (Y - Z))
    (hq : IsStable ℱ q) (hq_sub : ∀ Y Z, q Y → q Z → q (Y - Z))
    (hX : Locally (fun Y ↦ ∃ M A, p M ∧ q A ∧ Y ≡ᵐ[P] M + A) ℱ X P) :
    ∃ (τ : ℕ → Ω → WithTop ι) (M A : ℕ → ι → Ω → E), IsLocalizingSequence ℱ τ P ∧
      (∀ n, p (M n)) ∧ (∀ n, q (A n)) ∧ (∀ n, stopIndicator (τ n) X ≡ᵐ[P] M n + A n) ∧
      (∀ n m, n ≤ m → stopIndicator (τ n) (M m) ≡ᵐ[P] M n) ∧
      ∀ n m, n ≤ m → stopIndicator (τ n) (A m) ≡ᵐ[P] A n := by
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hX
  choose M A hM hA hMA using h
  refine ⟨τ, MeasureTheory.pasteStop τ M, MeasureTheory.pasteStop τ A, hτ,
    hp.pasteStop hp_sub hτ.isStoppingTime hM,
    hq.pasteStop hq_sub hτ.isStoppingTime hA, fun n ↦ ?_,
    fun _ _ hnm ↦ stopIndicator_pasteStop_indist hτ.mono M hnm,
    fun _ _ hnm ↦ stopIndicator_pasteStop_indist hτ.mono A hnm⟩
  filter_upwards [hτ.mono, ae_all_iff.2 hMA] with ω hmono hω t
  exact (pasteStop_add_pasteStop_apply hmono hω n t).symm

/-- **Compatible decompositions from stopping times of small probability.** Let `p` and `q` be
stable properties closed under differences, for a right-continuous filtration indexed by a time
order with countable cofinality. Suppose that, for every time `T` and every `δ > 0`, there is a
stopping time `σ` with `P {σ ≤ T} ≤ δ` such that `1_{σ > ⊥} X^σ` is the sum of a process satisfying
`p` and a process satisfying `q`. Then there are a localizing sequence `τ` and compatible
decompositions `1_{τ n > ⊥} X^{τ n} = M n + A n` of this kind, as in
`ProbabilityTheory.Locally.exists_compatible_add`. -/
theorem IsStable.exists_compatible_add_of_forall_exists_measure_le {ι : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [FirstCountableTopology ι] [(atTop : Filter ι).IsCountablyGenerated]
    {ℱ : Filtration ι mΩ} [ℱ.IsRightContinuous] {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}
    (hp : IsStable ℱ p) (hp_sub : ∀ Y Z, p Y → p Z → p (Y - Z))
    (hq : IsStable ℱ q) (hq_sub : ∀ Y Z, q Y → q Z → q (Y - Z))
    (hX : ∀ T : ι, ∀ δ : ℝ≥0∞, 0 < δ → ∃ σ : Ω → WithTop ι, IsStoppingTime ℱ σ ∧
      P {ω | σ ω ≤ T} ≤ δ ∧ ∃ M A, p M ∧ q A ∧ stopIndicator σ X ≡ᵐ[P] M + A) :
    ∃ (τ : ℕ → Ω → WithTop ι) (M A : ℕ → ι → Ω → E), IsLocalizingSequence ℱ τ P ∧
      (∀ n, p (M n)) ∧ (∀ n, q (A n)) ∧ (∀ n, stopIndicator (τ n) X ≡ᵐ[P] M n + A n) ∧
      (∀ n m, n ≤ m → stopIndicator (τ n) (M m) ≡ᵐ[P] M n) ∧
      ∀ n m, n ≤ m → stopIndicator (τ n) (A m) ≡ᵐ[P] A n :=
  Locally.exists_compatible_add hp hp_sub hq hq_sub
    ((hp.exists_indist_add hq).locally_of_forall_exists_measure_le hX)

end ProbabilityTheory
