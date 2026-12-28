/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Composition.Inhomogeneous
public import TauCeti.Probability.Process.Markov.Chain

import TauCeti.Probability.Kernel.Composition.KernelLemmas
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.IonescuTulcea.Maps

/-!
# Finite paths of time-inhomogeneous Markov chains

For a family of transition kernels `P n`, with step `n` taking the state at time `n` to the
state at time `n + 1`, `chainPath μ P T` is the law of the path through time `T` started from
`μ`. The construction uses Mathlib's `ProbabilityTheory.Kernel.partialTraj`, as does the
Gaussian noising chain in `TauCeti.Probability.DenoisingDiffusion.ForwardChain`.

For Markov transition kernels, the coordinate laws are the recursively defined
`chainMarginal μ P t`, the initial law acted on by the transition kernel `inhomProd P 0 t` from
time `0` to time `t` (`chainMarginal_eq_inhomProd_comp`). Restricting the path to a shorter
horizon preserves its law.
If the initial measure `μ` is s-finite, the law of consecutive coordinates is the
composition-product of the current marginal and the next transition kernel. Reading the pair
backwards swaps the coordinates of this measure. Jointly with any earlier coordinate, the
next state is still drawn from the transition kernel at the current state,
which is the one-step Markov property. These identities provide the forward joint laws needed for
Bayes reversal. Constant transition families agree
with the finite restrictions of `markovChainLaw`. The measurable involution `reverseIndex T`
reverses the order of time on paths through time `T`.

Read backwards in time, a Markov chain is again a Markov chain. If for each `t < T` the kernel
`R t` reverses the step `P t`, in the sense that the joint law of the states at times `t + 1` and
`t` is `chainMarginal μ P (t + 1) ⊗ₘ R t`, then the path law read backwards by `reverseIndex T` is
the law of the chain started from `chainMarginal μ P T` with steps `R (T - 1 - n)`
(`chainPath_map_reverseIndex`). Given the state at time `t + 1`, the state at time `t` is
conditionally independent of the states after time `t + 1`, which is why `R t` reads the state at
time `t + 1` only.

For a Markov kernel with a finite invariant measure, reversal symmetry of the stationary
path law at any one positive horizon characterizes detailed balance.

## Main results

The joint laws below assume an s-finite initial measure `μ` and Markov transition kernels `P`.

* `TauCeti.Probability.chainPath_map_pair_succ`: the consecutive states at times `t` and `t + 1`
  have joint law `chainMarginal μ P t ⊗ₘ P t`.
* `TauCeti.Probability.chainPath_map_pair_succ_swap`: the joint law in the order `t + 1`, `t`
  is the image of the same measure under `Prod.swap`.
* `TauCeti.Probability.chainPath_map_pair_pair_succ`: jointly with the states at times `s ≤ t`,
  the state at time `t + 1` is drawn from `P t` at the state at time `t`.
* `TauCeti.Probability.chainPath_congr`: the path law through time `T` depends only on the
  transitions out of the times `t < T`.
* `TauCeti.Probability.chainPath_map_reverseIndex`: **the reversed chain is Markov**.
* `ProbabilityTheory.Kernel.Invariant.chainMarginal_eq`: the marginal recursion stays at `π`
  whenever the same kernel preserving `π` is used at every step.
* `ProbabilityTheory.Kernel.isReversible_iff_chainPath_map_reverseIndex_eq`: for a finite
  invariant measure, reversibility is equivalent to path symmetry at a single horizon `T ≥ 1`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.9.1, for the time
  reversal of a homogeneous chain started from an invariant law.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, §1.6,
  equations (1.29)–(1.31), for path symmetry under detailed balance on a finite state space.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Probability

variable {E : Type*} [MeasurableSpace E]

/-- The law of a finite path, with initial law `μ` and transition from time `n` to time
`n + 1` given by `P n`. -/
noncomputable def chainPath (μ : Measure E) (P : ℕ → Kernel E E) (T : ℕ) :
    Measure (Iic T → E) :=
  Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) 0 T ∘ₘ
    μ.map (fun x (_ : Iic 0) ↦ x)

/-- Reversal of time on paths indexed by `Finset.Iic T`: the reversed path is at time `i` where the
original path is at time `T - i`. It is an involution (`reverseIndex_symm`). -/
def reverseIndex (T : ℕ) : (Iic T → E) ≃ᵐ (Iic T → E) where
  toFun x i := x ⟨T - i, mem_Iic.2 (Nat.sub_le T i)⟩
  invFun x i := x ⟨T - i, mem_Iic.2 (Nat.sub_le T i)⟩
  left_inv x := funext fun i ↦ congrArg x (Subtype.ext (Nat.sub_sub_self (mem_Iic.1 i.property)))
  right_inv x := funext fun i ↦ congrArg x (Subtype.ext (Nat.sub_sub_self (mem_Iic.1 i.property)))
  measurable_toFun := .of_eval fun _ ↦ measurable_pi_apply _
  measurable_invFun := .of_eval fun _ ↦ measurable_pi_apply _

/-- The reversed path at time `i` is the original path at time `T - i`. -/
@[simp]
theorem reverseIndex_apply (T : ℕ) (x : Iic T → E) (i : Iic T) :
    reverseIndex T x i = x ⟨T - i, mem_Iic.2 (Nat.sub_le T i)⟩ := (rfl)

/-- Reversing time twice gives back the path: `reverseIndex T` is its own inverse. -/
@[simp]
theorem reverseIndex_symm (T : ℕ) : (reverseIndex (E := E) T).symm = reverseIndex T := (rfl)

/-- Reversing time twice gives back the path, in applied form. -/
@[simp]
theorem reverseIndex_reverseIndex (T : ℕ) (x : Iic T → E) :
    reverseIndex T (reverseIndex T x) = x := by
  simpa only [reverseIndex_symm] using (reverseIndex T).symm_apply_apply x

/-- Evaluating the reversed path at time `t` evaluates the original path at time `T - t`. -/
theorem pathEval_reverseIndex {T t : ℕ} (ht : t ≤ T) (x : Iic T → E) :
    pathEval t ht (reverseIndex T x) = pathEval (T - t) (Nat.sub_le T t) x := by
  simp only [pathEval_apply, reverseIndex_apply]

/-- The finite path law is the partial trajectory kernel integrated against the initial law. -/
theorem chainPath_def (μ : Measure E) (P : ℕ → Kernel E E) (T : ℕ) :
    chainPath μ P T = Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) 0 T ∘ₘ
      μ.map (fun x (_ : Iic 0) ↦ x) := (rfl)

/-- The marginal laws obtained by successively applying the transition kernels. -/
noncomputable def chainMarginal (μ : Measure E) (P : ℕ → Kernel E E) : ℕ → Measure E
  | 0 => μ
  | t + 1 => P t ∘ₘ chainMarginal μ P t

/-- The time-zero marginal is the initial law. -/
@[simp]
theorem chainMarginal_zero (μ : Measure E) (P : ℕ → Kernel E E) :
    chainMarginal μ P 0 = μ := (rfl)

/-- The marginal at the next time is the current marginal acted on by the next kernel. -/
theorem chainMarginal_succ (μ : Measure E) (P : ℕ → Kernel E E) (t : ℕ) :
    chainMarginal μ P (t + 1) = P t ∘ₘ chainMarginal μ P t := (rfl)

/-- The time-`t` marginal is the initial law acted on by the transition kernel from time `0` to
time `t`. -/
theorem chainMarginal_eq_inhomProd_comp (μ : Measure E) (P : ℕ → Kernel E E) (t : ℕ) :
    chainMarginal μ P t = inhomProd P 0 t ∘ₘ μ := by
  induction t with
  | zero => rw [chainMarginal_zero, inhomProd_zero, Measure.id_comp]
  | succ t ih => rw [chainMarginal_succ, ih, inhomProd_succ, Nat.zero_add, Measure.comp_assoc]

/-- At horizon zero the entire path consists of the initial state. -/
@[simp]
theorem chainPath_zero (μ : Measure E) (P : ℕ → Kernel E E) :
    chainPath μ P 0 = μ.map (fun x (_ : Iic 0) ↦ x) := by
  rw [chainPath_def, Kernel.partialTraj_self, Measure.id_comp]

/-- At horizon zero the path law is the initial law read through `MeasurableEquiv.piUnique`, the
identification of a path through time `0` with its initial state. -/
theorem chainPath_zero_eq_map_piUnique_symm (μ : Measure E) (P : ℕ → Kernel E E) :
    chainPath μ P 0 = μ.map (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm := by
  rw [chainPath_zero, MeasurableEquiv.piUnique_symm_apply]
  exact congrArg μ.map (funext fun x ↦ funext fun i ↦ (uniqueElim_const x i).symm)

/-- The path law through time `T` uses only the transitions `P t` out of the times `t < T`. -/
theorem chainPath_congr (μ : Measure E) {P Q : ℕ → Kernel E E} {T : ℕ}
    (h : ∀ t < T, P t = Q t) : chainPath μ P T = chainPath μ Q T := by
  induction T with
  | zero => rw [chainPath_zero, chainPath_zero]
  | succ T ih =>
    rw [chainPath_def, chainPath_def, Kernel.partialTraj_succ_eq_comp (Nat.zero_le T),
      Kernel.partialTraj_succ_eq_comp (Nat.zero_le T), ← Measure.comp_assoc,
      ← Measure.comp_assoc, ← chainPath_def, ← chainPath_def, ih fun t ht ↦ h t (by lia),
      Kernel.partialTraj_succ_self, Kernel.partialTraj_succ_self, chainStep_def, chainStep_def,
      h T (by lia)]

variable (μ : Measure E) (P : ℕ → Kernel E E)

instance [IsFiniteMeasure μ] [∀ n, IsFiniteKernel (P n)] (T : ℕ) :
    IsFiniteMeasure (chainPath μ P T) := by
  rw [chainPath_def]
  infer_instance

instance [IsProbabilityMeasure μ] [∀ n, IsMarkovKernel (P n)] (T : ℕ) :
    IsProbabilityMeasure (chainPath μ P T) := by
  rw [chainPath_def]
  infer_instance

instance [SFinite μ] (T : ℕ) : SFinite (chainPath μ P T) := by
  rw [chainPath_def]
  infer_instance

instance isFiniteMeasure_chainMarginal [IsFiniteMeasure μ] [∀ n, IsFiniteKernel (P n)] (t : ℕ) :
    IsFiniteMeasure (chainMarginal μ P t) := by
  induction t with
  | zero => simpa only [chainMarginal_zero] using ‹IsFiniteMeasure μ›
  | succ t ih => rw [chainMarginal_succ]; infer_instance

instance isProbabilityMeasure_chainMarginal [IsProbabilityMeasure μ]
    [∀ n, IsMarkovKernel (P n)] (t : ℕ) :
    IsProbabilityMeasure (chainMarginal μ P t) := by
  induction t with
  | zero => simpa only [chainMarginal_zero] using ‹IsProbabilityMeasure μ›
  | succ t ih => rw [chainMarginal_succ]; infer_instance

instance sFinite_chainMarginal [SFinite μ] [∀ n, IsSFiniteKernel (P n)] (t : ℕ) :
    SFinite (chainMarginal μ P t) := by
  induction t with
  | zero => simpa only [chainMarginal_zero] using ‹SFinite μ›
  | succ t ih => rw [chainMarginal_succ]; infer_instance

/-- Extending the finite path law by one transition. -/
theorem chainPath_succ (T : ℕ) :
    chainPath μ P (T + 1) =
      Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) T (T + 1) ∘ₘ chainPath μ P T := by
  rw [chainPath_def, Kernel.partialTraj_succ_eq_comp (Nat.zero_le T),
    ← Measure.comp_assoc, ← chainPath_def]

variable [∀ n, IsMarkovKernel (P n)]

/-- The finite path law is the restriction of the Ionescu–Tulcea trajectory measure. -/
theorem chainPath_eq_map_trajMeasure (T : ℕ) :
    chainPath μ P T =
      (Kernel.trajMeasure (X := fun _ ↦ E) μ (chainStep P)).map
        (Preorder.frestrictLe (π := fun _ ↦ E) T) := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe T),
    Kernel.traj_map_frestrictLe, ← chainPath_zero_eq_map_piUnique_symm μ P, chainPath_zero,
    chainPath_def]

/-- Restricting a chain to a shorter horizon gives the path law at that horizon. -/
@[simp]
theorem chainPath_map_frestrictLe₂ {T T' : ℕ} (h : T ≤ T') :
    (chainPath μ P T').map (Preorder.frestrictLe₂ (π := fun _ ↦ E) h) = chainPath μ P T := by
  rw [chainPath_def, Measure.map_comp _ _
    (Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) h),
    Kernel.partialTraj_map_frestrictLe₂, ← chainPath_def]

/-- The last coordinate of the finite path has the recursively defined marginal law. -/
private theorem chainPath_map_last (t : ℕ) :
    (chainPath μ P t).map (pathEval t le_rfl) = chainMarginal μ P t := by
  induction t with
  | zero =>
    rw [chainPath_zero, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, pathEval_apply, Measure.map_id', chainMarginal_zero]
  | succ t ih =>
    rw [chainPath_succ, Measure.map_comp _ _ (by fun_prop),
      Kernel.partialTraj_succ_map_pathEval, chainStep_def, Kernel.coe_comap, Function.comp_def,
      ← Measure.bind_map (g := P t) (measurable_pathEval t le_rfl).aemeasurable
        (Kernel.aemeasurable _),
      ih, chainMarginal_succ]

/-- Every coordinate of the finite path has the recursively defined marginal law. -/
@[simp]
theorem chainPath_map_pathEval {T t : ℕ} (ht : t ≤ T) :
    (chainPath μ P T).map (pathEval t ht) = chainMarginal μ P t := by
  rw [chainPath_def, Measure.map_comp _ _ (by fun_prop), Kernel.partialTraj_map_pathEval,
    ← Measure.map_comp _ _ (measurable_pathEval t le_rfl), ← chainPath_def,
    chainPath_map_last]

/-- Starting the trajectory kernel at a length-one path gives the marginal of the chain
started at its only state. -/
@[simp]
theorem partialTraj_chainStep_map_pathEval {T t : ℕ} (ht : t ≤ T) (y : Iic 0 → E) :
    ((Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) 0 T) y).map (pathEval t ht) =
      chainMarginal (Measure.dirac (pathEval 0 le_rfl y)) P t := by
  have hy : (fun _ : Iic 0 ↦ pathEval 0 le_rfl y) = y := by
    funext i
    rw [pathEval_apply]
    exact congrArg y (Subsingleton.elim _ _)
  have h := chainPath_map_pathEval (Measure.dirac (pathEval 0 le_rfl y)) P ht
  rw [chainPath_def, Measure.map_dirac' (by fun_prop), hy,
    Measure.dirac_bind (by fun_prop)] at h
  exact h

/-- The prefix through time `t`, jointly with the next state, has the forward Markov law. -/
theorem chainPath_map_prefix_succ [SFinite μ] (t : ℕ) :
    (chainPath μ P (t + 1)).map (fun x ↦
      (Preorder.frestrictLe₂ (π := fun _ ↦ E) t.le_succ x, pathEval (t + 1) le_rfl x)) =
        chainPath μ P t ⊗ₘ chainStep P t := by
  rw [chainPath_eq_map_trajMeasure, Measure.map_map
    ((Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) t.le_succ).prodMk
      (measurable_pathEval (n := t + 1) (X := fun _ ↦ E) (t + 1) le_rfl))
      (Preorder.measurable_frestrictLe (X := fun _ ↦ E) (t + 1)),
    chainPath_eq_map_trajMeasure,
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
  -- Restricting the infinite path and then taking its prefix and last state is the same map.
  simp only [Function.comp_def, pathEval_apply]
  apply Measure.map_congr
  filter_upwards [] with x
  exact Prod.ext (congrFun (Preorder.frestrictLe₂_comp_frestrictLe t.le_succ) x)
    (Preorder.frestrictLe_apply (t + 1) x _)

/-- The consecutive states at times `t` and `t + 1` have joint law given by the current
marginal and the transition kernel `P t`, independently of the later horizon. -/
theorem chainPath_map_pair_succ [SFinite μ] {T t : ℕ} (ht : t < T) :
    (chainPath μ P T).map (fun x ↦ (pathEval t ht.le x, pathEval (t + 1) ht x)) =
      chainMarginal μ P t ⊗ₘ P t := by
  have h := congrArg (fun ν : Measure ((Iic t → E) × E) ↦
    ν.map (Prod.map (pathEval t le_rfl) id)) (chainPath_map_prefix_succ μ P t)
  rw [chainStep_def, Measure.map_prodMap_compProd_comap _ _ (measurable_pathEval t le_rfl),
    chainPath_map_last, Measure.map_map (by fun_prop)
      ((Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) t.le_succ).prodMk
        (measurable_pathEval (n := t + 1) (X := fun _ ↦ E) (t + 1) le_rfl))] at h
  have hr := congrArg (fun ν : Measure (Iic (t + 1) → E) ↦
    ν.map (fun x ↦ (pathEval t t.le_succ x, pathEval (t + 1) le_rfl x)))
      (chainPath_map_frestrictLe₂ μ P (Nat.succ_le_of_lt ht))
  rw [Measure.map_map (by fun_prop)
    (Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) (Nat.succ_le_of_lt ht))] at hr
  -- The coordinate maps commute with restriction; `pathEval_apply` exposes only evaluation.
  simp only [Function.comp_def, Prod.map_apply, id_eq, pathEval_apply,
    Preorder.frestrictLe₂_apply] at h hr ⊢
  exact hr.trans h

/-- For an s-finite initial measure and Markov transitions, reading two consecutive states in
reverse order swaps the coordinates of their forward joint law. -/
theorem chainPath_map_pair_succ_swap [SFinite μ] {T t : ℕ} (ht : t < T) :
    (chainPath μ P T).map (fun x ↦ (pathEval (t + 1) ht x, pathEval t ht.le x)) =
      (chainMarginal μ P t ⊗ₘ P t).map Prod.swap := by
  rw [← chainPath_map_pair_succ μ P ht, Measure.map_map measurable_swap (by fun_prop)]
  simp only [Function.comp_def, Prod.swap_prod_mk]

/-- **One step of the Markov property.** Jointly with the states at an earlier time `s` and at
time `t`, the state at time `t + 1` is drawn from the transition kernel `P t` at the state at
time `t`, whatever the state at time `s`. -/
theorem chainPath_map_pair_pair_succ [SFinite μ] {T s t : ℕ} (hst : s ≤ t) (ht : t < T) :
    (chainPath μ P T).map (fun x ↦
        ((pathEval s (hst.trans ht.le) x, pathEval t ht.le x), pathEval (t + 1) ht x)) =
      (chainPath μ P T).map (fun x ↦ (pathEval s (hst.trans ht.le) x, pathEval t ht.le x)) ⊗ₘ
        Kernel.prodMkLeft E (P t) := by
  have hT : t + 1 ≤ T := ht
  have hr := Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) hT
  have hr' := Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) t.le_succ
  -- The step kernel reads the prefix through its states at times `s` and `t`.
  set g : (Iic t → E) → E × E := fun y ↦ (pathEval s hst y, pathEval t le_rfl y) with hg
  have hgm : Measurable g := by fun_prop
  have hstep : chainStep P t = (Kernel.prodMkLeft E (P t)).comap g hgm := by
    ext1 y
    rw [chainStep_def, Kernel.comap_apply, Kernel.comap_apply, Kernel.prodMkLeft_apply]
  have h := congrArg (fun ν : Measure ((Iic t → E) × E) ↦ ν.map (Prod.map g id))
    (chainPath_map_prefix_succ μ P t)
  rw [hstep, Measure.map_prodMap_compProd_comap _ _ hgm, Measure.map_map (by fun_prop)
    (hr'.prodMk (measurable_pathEval (n := t + 1) (X := fun _ ↦ E) (t + 1) le_rfl)),
    ← chainPath_map_frestrictLe₂ μ P t.le_succ, Measure.map_map hgm hr'] at h
  -- Both sides only see the path through time `t + 1`.
  rw [← chainPath_map_frestrictLe₂ μ P hT, Measure.map_map (by fun_prop) hr,
    Measure.map_map (by fun_prop) hr] at h
  simp only [Function.comp_def, Prod.map_apply, id_eq, hg, pathEval_apply,
    Preorder.frestrictLe₂_apply] at h ⊢
  exact h

/-! ### Time reversal -/

section Reversal

variable [SFinite μ]

omit [MeasurableSpace E] in
/-- The path through time `T` that agrees with `x` from time `j` on and is frozen at `x j` before
time `j`. It records exactly the states of `x` from time `j` on. -/
private def clampPath {T : ℕ} (j : ℕ) (hj : j ≤ T) (x : Iic T → E) : Iic T → E :=
  fun i ↦ x ⟨max i j, mem_Iic.2 (max_le (mem_Iic.1 i.property) hj)⟩

@[fun_prop]
private theorem measurable_clampPath {T j : ℕ} (hj : j ≤ T) :
    Measurable (clampPath (E := E) j hj) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The clamped path through time `T + 1` is the clamped prefix through time `T` followed by the
state at time `T + 1`. -/
private theorem clampPath_succ {s T : ℕ} (hT : s + 1 ≤ T) (x : Iic (T + 1) → E) :
    clampPath (s + 1) (hT.trans T.le_succ) x = MeasurableEquiv.IicProdSucc (X := fun _ ↦ E) T
      (clampPath (s + 1) hT (Preorder.frestrictLe₂ (π := fun _ ↦ E) T.le_succ x),
        pathEval (T + 1) le_rfl x) := by
  rw [← MeasurableEquiv.symm_apply_eq, MeasurableEquiv.coe_IicProdSucc_symm]
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [clampPath, Preorder.frestrictLe₂_apply]
  · simp only [clampPath, pathEval_apply, max_eq_left (by lia : s + 1 ≤ T + 1)]

/-- At time `s + 1`: if `R` reverses the step `P s`, then the state at time `s` has law `R` at the
state at time `s + 1`, the clamped path being constant equal to that state. -/
private theorem chainPath_map_clampPath_prod_pathEval_self (R : Kernel E E) [IsSFiniteKernel R]
    {s : ℕ} (hR : (chainMarginal μ P s ⊗ₘ P s).map Prod.swap = chainMarginal μ P (s + 1) ⊗ₘ R) :
    (chainPath μ P (s + 1)).map (fun x ↦ (clampPath (s + 1) le_rfl x, pathEval s (by lia) x)) =
      (chainPath μ P (s + 1)).map (clampPath (s + 1) le_rfl) ⊗ₘ
        R.comap (pathEval (s + 1) le_rfl) (measurable_pathEval _ _) := by
  set c : E → (Iic (s + 1) → E) := fun y _ ↦ y with hc_def
  have hc : Measurable c := Measurable.of_eval fun _ ↦ measurable_id
  have hclamp :
      clampPath (E := E) (s + 1) le_rfl = c ∘ pathEval (X := fun _ ↦ E) (s + 1) le_rfl := by
    funext x i
    simp only [clampPath, hc_def, Function.comp_apply, pathEval_apply,
      max_eq_right (mem_Iic.1 i.property)]
  have hpair : (chainPath μ P (s + 1)).map (fun x ↦ (pathEval (s + 1) le_rfl x,
      pathEval s (by lia) x)) = chainMarginal μ P (s + 1) ⊗ₘ R :=
    (chainPath_map_pair_succ_swap μ P (lt_add_one s)).trans hR
  have hR' : R = (R.comap (pathEval (X := fun _ ↦ E) (s + 1) le_rfl)
      (measurable_pathEval _ _)).comap c hc := by
    ext1 y
    simp only [Kernel.comap_apply, hc_def, pathEval_apply]
  rw [hclamp, ← Measure.map_map hc (measurable_pathEval _ _), chainPath_map_pathEval,
    ← Measure.map_prodMap_compProd_comap _ _ hc, ← hR', ← hpair,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- One step forward in time: the step out of time `T` and the reversed draw of the state at time
`s` both read only the clamped prefix through time `T`, so they can be exchanged. -/
private theorem chainPath_succ_map_clampPath_prefix (R : Kernel E E) [IsSFiniteKernel R]
    {s T : ℕ} (hT : s + 1 ≤ T)
    (ih : (chainPath μ P T).map (fun x ↦ (clampPath (s + 1) hT x, pathEval s (by lia) x)) =
      (chainPath μ P T).map (clampPath (s + 1) hT) ⊗ₘ
        R.comap (pathEval (s + 1) hT) (measurable_pathEval _ _)) :
    (chainPath μ P (T + 1)).map (fun x ↦ ((clampPath (s + 1) hT
        (Preorder.frestrictLe₂ (π := fun _ ↦ E) T.le_succ x), pathEval (T + 1) le_rfl x),
          pathEval s (by lia) x)) =
      (chainPath μ P (T + 1)).map (fun x ↦ (clampPath (s + 1) hT
        (Preorder.frestrictLe₂ (π := fun _ ↦ E) T.le_succ x), pathEval (T + 1) le_rfl x)) ⊗ₘ
        Kernel.prodMkRight E (R.comap (pathEval (s + 1) hT) (measurable_pathEval _ _)) := by
  have hcl := measurable_clampPath (E := E) hT
  have hpre := Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) T.le_succ
  have hsm := hpre.prodMk (measurable_pathEval (X := fun _ ↦ E) (T + 1) le_rfl)
  have hsplit := chainPath_map_prefix_succ μ P T
  set K := (P T).comap (pathEval (X := fun _ ↦ E) T le_rfl) (measurable_pathEval _ _)
  -- The step out of time `T` reads only the clamped prefix.
  have hK : chainStep P T = K.comap (clampPath (s + 1) hT) hcl := by
    ext1 y
    simp only [chainStep_def, K, Kernel.comap_apply, clampPath, pathEval_apply, max_eq_left hT]
  have hg := hcl.prodMk (measurable_pathEval (X := fun _ ↦ E) s (by lia))
  have hK' : chainStep P T = (Kernel.prodMkRight E K).comap _ hg := by
    rw [hK]
    rfl
  have h3 : (chainPath μ P (T + 1)).map (fun x ↦ ((clampPath (s + 1) hT
      (Preorder.frestrictLe₂ (π := fun _ ↦ E) T.le_succ x), pathEval s (by lia) x),
        pathEval (T + 1) le_rfl x)) = ((chainPath μ P T).map (clampPath (s + 1) hT) ⊗ₘ
          R.comap (pathEval (s + 1) hT) (measurable_pathEval _ _)) ⊗ₘ Kernel.prodMkRight E K := by
    rw [← ih, ← Measure.map_prodMap_compProd_comap _ _ hg, ← hK', ← hsplit,
      Measure.map_map (hg.prodMap measurable_id) hsm]
    congr 1
    funext x
    simp only [Function.comp_apply, Prod.map_apply, id_eq, pathEval_apply,
      Preorder.frestrictLe₂_apply]
  have hstep : (chainPath μ P (T + 1)).map (fun x ↦ (clampPath (s + 1) hT
      (Preorder.frestrictLe₂ (π := fun _ ↦ E) T.le_succ x), pathEval (T + 1) le_rfl x)) =
        (chainPath μ P T).map (clampPath (s + 1) hT) ⊗ₘ K := by
    rw [← Measure.map_prodMap_compProd_comap _ _ hcl, ← hK, ← hsplit,
      Measure.map_map (hcl.prodMap measurable_id) hsm]
    rfl
  have h3m : Measurable fun x : Iic (T + 1) → E ↦ ((clampPath (s + 1) hT
      (Preorder.frestrictLe₂ (π := fun _ ↦ E) T.le_succ x), pathEval s (by lia) x),
        pathEval (T + 1) le_rfl x) :=
    ((hcl.comp hpre).prodMk (measurable_pathEval _ _)).prodMk (measurable_pathEval _ _)
  rw [hstep, ← Measure.map_compProd_prodMkRight_comm, ← h3,
    Measure.map_map (g := fun p : ((Iic T → E) × E) × E ↦ ((p.1.1, p.2), p.1.2)) (by fun_prop) h3m]
  rfl

/-- If `R` reverses the step `P s`, then given the states from time `s + 1` on, the state at
time `s` has law `R` at the state at time `s + 1`. -/
private theorem chainPath_map_clampPath_prod_pathEval (R : Kernel E E) [IsSFiniteKernel R] {s : ℕ}
    (hR : (chainMarginal μ P s ⊗ₘ P s).map Prod.swap = chainMarginal μ P (s + 1) ⊗ₘ R)
    {T : ℕ} (hsT : s + 1 ≤ T) :
    (chainPath μ P T).map (fun x ↦ (clampPath (s + 1) hsT x, pathEval s (by lia) x)) =
      (chainPath μ P T).map (clampPath (s + 1) hsT) ⊗ₘ
        R.comap (pathEval (s + 1) hsT) (measurable_pathEval _ _) := by
  induction T, hsT using Nat.le_induction with
  | base => exact chainPath_map_clampPath_prod_pathEval_self μ P R hR
  | succ T hT ih =>
    set e := MeasurableEquiv.IicProdSucc (X := fun _ ↦ E) T
    have hG : Measurable fun x : Iic (T + 1) → E ↦ (clampPath (s + 1) hT
        (Preorder.frestrictLe₂ (π := fun _ ↦ E) T.le_succ x), pathEval (T + 1) le_rfl x) :=
      ((measurable_clampPath hT).comp
        (Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) T.le_succ)).prodMk
          (measurable_pathEval _ _)
    -- The state at time `s + 1` of a glued path is read off its prefix through time `T`.
    have hA : Kernel.prodMkRight E (R.comap (pathEval (s + 1) hT) (measurable_pathEval _ _)) =
        (R.comap (pathEval (s + 1) (hT.trans T.le_succ)) (measurable_pathEval _ _)).comap e
          e.measurable := by
      ext1 p
      simp only [Kernel.prodMkRight_apply, Kernel.comap_apply, pathEval_apply, e,
        MeasurableEquiv.coe_IicProdSucc, IicProdIoc_def, hT, ↓reduceDIte]
    have hclamp : clampPath (E := E) (s + 1) (hT.trans T.le_succ) =
        e ∘ fun x ↦ (clampPath (s + 1) hT (Preorder.frestrictLe₂ (π := fun _ ↦ E) T.le_succ x),
          pathEval (T + 1) le_rfl x) :=
      funext (clampPath_succ hT)
    rw [hclamp, ← Measure.map_map e.measurable hG, ← Measure.map_prodMap_compProd_comap _ _
      e.measurable, ← hA, ← chainPath_succ_map_clampPath_prefix μ P R hT ih,
      Measure.map_map (e.measurable.prodMap measurable_id) (hG.prodMk (measurable_pathEval _ _))]
    rfl

omit [MeasurableSpace E] in
/-- The reversed prefix through time `k` of a path through time `T`: the states at times
`T, T - 1, …, T - k`. -/
private def reversePrefix (T k : ℕ) (x : Iic T → E) : Iic k → E :=
  fun i ↦ x ⟨T - i, mem_Iic.2 (Nat.sub_le T i)⟩

@[fun_prop]
private theorem measurable_reversePrefix (T k : ℕ) : Measurable (reversePrefix (E := E) T k) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

omit [MeasurableSpace E] in
/-- The reversed prefix through time `k` reads only the states from time `T - k` on. -/
private theorem reversePrefix_clampPath {T k j : ℕ} (hj : j ≤ T - k) (x : Iic T → E) :
    reversePrefix T k (clampPath j ((hj.trans (Nat.sub_le T k))) x) = reversePrefix T k x := by
  funext i
  simp only [reversePrefix, clampPath]
  congr 2
  have := mem_Iic.1 i.property
  lia

omit [MeasurableSpace E] in
/-- The reversed prefix through time `k + 1` is the reversed prefix through time `k` followed by
the state at time `T - 1 - k`. -/
private theorem reversePrefix_succ {T k : ℕ} (hk : k + 1 ≤ T) (x : Iic T → E) :
    (Preorder.frestrictLe₂ (π := fun _ ↦ E) k.le_succ (reversePrefix T (k + 1) x),
      pathEval (k + 1) le_rfl (reversePrefix T (k + 1) x)) =
        (reversePrefix T k x, pathEval (T - 1 - k) (by lia) x) := by
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [reversePrefix, Preorder.frestrictLe₂_apply]
  · simp only [reversePrefix, pathEval_apply]
    congr 2
    lia

/-- If `R t` reverses the step `P t` and the reversed prefix through time `k` has the law of the
reversed chain through time `k`, then the next state read backwards, at time `T - 1 - k`, is drawn
from the next step of the reversed chain. -/
private theorem chainPath_map_reversePrefix_prod_pathEval (R : ℕ → Kernel E E)
    {T : ℕ} (hR : ∀ t < T,
      (chainMarginal μ P t ⊗ₘ P t).map Prod.swap = chainMarginal μ P (t + 1) ⊗ₘ R t)
    {k : ℕ} (hk : k + 1 ≤ T) {ν : Measure (Iic k → E)}
    (ih : (chainPath μ P T).map (reversePrefix T k) = ν) [IsSFiniteKernel (R (T - 1 - k))] :
    (chainPath μ P T).map (fun x ↦ (reversePrefix T k x, pathEval (T - 1 - k) (by lia) x)) =
      ν ⊗ₘ chainStep (fun n ↦ R (T - 1 - n)) k := by
  have hsT : T - 1 - k + 1 ≤ T := by lia
  have hrp := measurable_reversePrefix (E := E) T k
  -- The step `k` of the reversed chain reads the state at time `T - k = T - 1 - k + 1`.
  have hRk : (chainStep (fun n ↦ R (T - 1 - n)) k).comap (reversePrefix T k) hrp =
      (R (T - 1 - k)).comap (pathEval (T - 1 - k + 1) hsT) (measurable_pathEval _ _) := by
    ext1 x
    simp only [chainStep_def, Kernel.comap_apply, reversePrefix, pathEval_apply]
    congr 3
    lia
  have hclamp : reversePrefix T k ∘ clampPath (T - 1 - k + 1) hsT = reversePrefix (E := E) T k :=
    funext (reversePrefix_clampPath (by lia))
  have hm : Measurable fun x : Iic T → E ↦
      (clampPath (T - 1 - k + 1) hsT x, pathEval (T - 1 - k) (by lia) x) :=
    (measurable_clampPath hsT).prodMk (measurable_pathEval _ _)
  have hfun : (fun x ↦ (reversePrefix T k x, pathEval (T - 1 - k) (by lia) x)) =
      Prod.map (reversePrefix T k) id ∘ fun x : Iic T → E ↦
        (clampPath (T - 1 - k + 1) hsT x, pathEval (T - 1 - k) (by lia) x) := by
    funext x
    simp only [Function.comp_apply, Prod.map_apply, id_eq,
      reversePrefix_clampPath (T := T) (k := k) (j := T - 1 - k + 1) (by lia)]
  rw [hfun, ← Measure.map_map (hrp.prodMap measurable_id) hm,
    chainPath_map_clampPath_prod_pathEval μ P (R (T - 1 - k)) (hR _ (by lia)) hsT, ← hRk,
    Measure.map_prodMap_compProd_comap _ _ hrp, Measure.map_map hrp (measurable_clampPath hsT),
    hclamp, ih]

/-- Read backwards from time `T`, the first `k + 1` states of the chain have the law of the
reversed chain through time `k`. -/
private theorem chainPath_map_reversePrefix (R : ℕ → Kernel E E) [∀ n, IsMarkovKernel (R n)]
    {T : ℕ} (hR : ∀ t < T,
      (chainMarginal μ P t ⊗ₘ P t).map Prod.swap = chainMarginal μ P (t + 1) ⊗ₘ R t)
    {k : ℕ} (hk : k ≤ T) :
    (chainPath μ P T).map (reversePrefix T k) =
      chainPath (chainMarginal μ P T) (fun n ↦ R (T - 1 - n)) k := by
  induction k with
  | zero =>
    have h : reversePrefix (E := E) T 0 =
        (fun (y : E) (_ : Iic 0) ↦ y) ∘ pathEval (X := fun _ ↦ E) T le_rfl := by
      funext x i
      simp only [reversePrefix, Function.comp_apply, pathEval_apply,
        Nat.le_zero.1 (mem_Iic.1 i.property), Nat.sub_zero]
    rw [h, ← Measure.map_map (g := fun (y : E) (_ : Iic 0) ↦ y)
      (Measurable.of_eval fun _ ↦ measurable_id) (measurable_pathEval _ _),
      chainPath_map_pathEval, chainPath_zero]
  | succ k ih =>
    -- Split the reversed path through time `k + 1` into its prefix and its last state.
    have hsplit : ⇑(MeasurableEquiv.IicProdSucc (X := fun _ ↦ E) k).symm =
        fun x ↦ (Preorder.frestrictLe₂ (π := fun _ ↦ E) k.le_succ x,
          pathEval (k + 1) le_rfl x) := by
      rw [MeasurableEquiv.coe_IicProdSucc_symm]
      simp only [pathEval_apply]
    rw [← (MeasurableEquiv.IicProdSucc (X := fun _ ↦ E) k).symm.map_measurableEquiv_injective
      |>.eq_iff, Measure.map_map (MeasurableEquiv.measurable _) (measurable_reversePrefix _ _),
      hsplit, chainPath_map_prefix_succ,
      ← chainPath_map_reversePrefix_prod_pathEval μ P R hR hk (ih (by lia))]
    exact congrArg (Measure.map · _) (funext (reversePrefix_succ hk))

/-- **Time reversal of a Markov chain.** Suppose that for each `t < T` the kernel `R t` reverses
the step `P t`: the joint law of the states at times `t + 1` and `t` is
`chainMarginal μ P (t + 1) ⊗ₘ R t`. Then the path law through time `T`, read backwards by
`reverseIndex T`, is the law of the Markov chain started from the law `chainMarginal μ P T` at
time `T` whose step `n` is `R (T - 1 - n)`. -/
theorem chainPath_map_reverseIndex (R : ℕ → Kernel E E) [∀ n, IsMarkovKernel (R n)] {T : ℕ}
    (hR : ∀ t < T,
      (chainMarginal μ P t ⊗ₘ P t).map Prod.swap = chainMarginal μ P (t + 1) ⊗ₘ R t) :
    (chainPath μ P T).map (reverseIndex T) =
      chainPath (chainMarginal μ P T) (fun n ↦ R (T - 1 - n)) T :=
  -- The reversed prefix through time `T` is the reversed path.
  chainPath_map_reversePrefix μ P R hR le_rfl

end Reversal

/-- For a constant transition family the finite path law is the restriction of the homogeneous
chain law on infinite paths. -/
theorem chainPath_const (κ : Kernel E E) [IsMarkovKernel κ] (T : ℕ) :
    chainPath μ (fun _ ↦ κ) T =
      (markovChainLaw μ κ).map (Preorder.frestrictLe (π := fun _ ↦ E) T) := by
  rw [chainPath_eq_map_trajMeasure, Measure.markovChainLaw_eq_trajMeasure]

end TauCeti.Probability

open TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E]

/-- If `κ` preserves `π`, the recursion `chainMarginal π (fun _ ↦ κ)` is constant at `π`.
This holds for arbitrary kernels and measures on a measurable space. -/
@[simp]
theorem Invariant.chainMarginal_eq {κ : Kernel E E} {π : Measure E} (hκ : κ.Invariant π)
    (t : ℕ) : chainMarginal π (fun _ ↦ κ) t = π := by
  induction t with
  | zero => exact chainMarginal_zero _ _
  | succ t ih => rw [chainMarginal_succ, ih, hκ.def]

/-- If a Markov kernel is reversible for a finite measure, reversing the path preserves
its law at every horizon, including zero. -/
@[simp]
theorem IsReversible.chainPath_map_reverseIndex {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsFiniteMeasure π] (h : κ.IsReversible π) (T : ℕ) :
    (chainPath π (fun _ ↦ κ) T).map (reverseIndex T) = chainPath π (fun _ ↦ κ) T := by
  rw [TauCeti.Probability.chainPath_map_reverseIndex π _ (fun _ ↦ κ) fun _ _ ↦ ?_,
    h.invariant.chainMarginal_eq]
  simpa only [h.invariant.chainMarginal_eq] using h.measurePreserving_swap.map_eq

/-- For a Markov kernel with a finite invariant measure, detailed balance is equivalent
to invariance of the stationary path law under time reversal at a single horizon `T ≥ 1`. -/
theorem isReversible_iff_chainPath_map_reverseIndex_eq (κ : Kernel E E) [IsMarkovKernel κ]
    (π : Measure E) [IsFiniteMeasure π] (hκ : κ.Invariant π) {T : ℕ} (hT : 1 ≤ T) :
    κ.IsReversible π ↔
      (chainPath π (fun _ ↦ κ) T).map (reverseIndex T) = chainPath π (fun _ ↦ κ) T := by
  constructor
  · exact fun h ↦ h.chainPath_map_reverseIndex T
  · intro h
    rw [Kernel.isReversible_iff_map_swap_compProd_eq]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hT
    -- The first two coordinates of the reversed path are the last two in opposite order.
    have hpair := chainPath_map_pair_succ π (fun _ ↦ κ) (t := 0) (T := n + 1) hT
    rw [← h, Measure.map_map (by fun_prop) (reverseIndex _).measurable] at hpair
    have hlast := chainPath_map_pair_succ_swap π (fun _ ↦ κ) (Nat.lt_succ_self n)
    rw [hκ.chainMarginal_eq] at hlast
    refine hlast.symm.trans ?_
    -- `using!` reduces the dependent indices `n + 1 - 0` and `n + 1 - (0 + 1)` to `n + 1` and `n`.
    simpa only [Function.comp_def, pathEval_reverseIndex, chainMarginal_zero] using! hpair

end ProbabilityTheory.Kernel
