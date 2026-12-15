/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.MarkovChain

/-!
# Finite paths of time-inhomogeneous Markov chains

For a family of transition kernels `P n`, with step `n` taking the state at time `n` to the
state at time `n + 1`, `chainPath μ P T` is the law of the path through time `T` started from
`μ`. The construction uses Mathlib's `ProbabilityTheory.Kernel.partialTraj`, as does the
Gaussian noising chain in `TauCeti.Probability.DenoisingDiffusion.ForwardChain`.

The coordinate laws are the recursively defined `chainMarginal μ P t`. Restricting the path
to a shorter horizon preserves its law, and the law of consecutive coordinates is the
composition-product of the current marginal and the next transition kernel. Jointly with any
earlier coordinate, the next state is still drawn from the transition kernel at the current state,
which is the one-step Markov property. These identities provide the forward joint laws needed for
Bayes reversal. Constant transition families agree
with the finite restrictions of `markovChainLaw`. The measurable involution `reverseIndex T`
reverses the order of time on paths through time `T`.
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

/-- For a constant transition family the finite path law is the restriction of the homogeneous
chain law on infinite paths. -/
theorem chainPath_const (κ : Kernel E E) [IsMarkovKernel κ] (T : ℕ) :
    chainPath μ (fun _ ↦ κ) T =
      (markovChainLaw μ κ).map (Preorder.frestrictLe (π := fun _ ↦ E) T) := by
  rw [chainPath_eq_map_trajMeasure, Measure.markovChainLaw_eq_trajMeasure]

end TauCeti.Probability
