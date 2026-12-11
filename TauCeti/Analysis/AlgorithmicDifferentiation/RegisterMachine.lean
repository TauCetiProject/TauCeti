/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Matrix.Mul

/-!
# Algorithmic differentiation on a register machine

A program acts on a finite register file `ι → ℝ` as a list of elemental steps
`v_out ← φ(v_{args 0}, …, v_{args (a-1)})` (Griewank–Walther, *Evaluating Derivatives*, 2nd ed.,
Table 2.2, p. 19). Each step carries an open domain on which its elemental function `φ` has the
derivative `dφ` (Assumption (ED), p. 23). Arguments may alias each other and the output register,
and later steps read the overwritten state.

## Main definitions

* `ElementalStep`: one step, with `ElementalStep.exec`, the tangent step `ElementalStep.tangent`
  (the elementary Jacobian (3.7), p. 39, on the register file) and the adjoint step
  `ElementalStep.adjoint` (its transpose (3.11), p. 40).
* `run`, `runDom`, `runTangent`, `runAdjoint`: execution of a program, its domain, the forward
  sweep and the reverse sweep, with their behaviour under concatenation of programs
  (`run_append`, `mem_runDom_append`, `runTangent_append`, `runAdjoint_append`).

## Main results

* `isOpen_runDom_and_contDiffOn`: the domain of a program is open, and the program is `C^d` on it
  when every elemental function is `C^d` on its domain (Proposition 2.1, p. 23).
* `runTangent_eq_fderiv`: the forward sweep computes the derivative of the program.
* `runAdjoint_pairing`: the reverse sweep is the transpose of the forward sweep,
  `⟨xBar, xDot⟩ = ⟨yBar, yDot⟩`, at every state.
* `runAdjoint_single_eq_fderiv`: the reverse sweep seeded with a unit vector computes the gradient
  of one output register.

## References

* A. Griewank, A. Walther, *Evaluating Derivatives*, 2nd ed., SIAM, 2008, Chapters 2 and 3.
* B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
  `NASC/NonlinearEquations/AutomaticDifferentiation.lean`, proves the forward and reverse identities
  for a fixed instruction set without domains; the open-domain model here is new.
-/

public section

noncomputable section

open Set

namespace TauCeti
namespace AlgorithmicDifferentiation

/-- An elemental step `v_out ← φ(v_{args 0}, …, v_{args (a-1)})` on the register file `ι → ℝ`,
with the open domain of `φ` and its derivative `dφ` there. Arguments may alias each other and
the output register. -/
structure ElementalStep (ι : Type*) where
  /-- The number of arguments. -/
  arity : ℕ
  /-- The argument registers. -/
  args : Fin arity → ι
  /-- The output register, overwritten by the step. -/
  out : ι
  /-- The open domain of the elemental function. -/
  dom : Set (Fin arity → ℝ)
  /-- The domain is open. -/
  isOpen_dom : IsOpen dom
  /-- The elemental function. -/
  φ : (Fin arity → ℝ) → ℝ
  /-- Its derivative. -/
  dφ : (Fin arity → ℝ) → (Fin arity → ℝ) →L[ℝ] ℝ
  /-- `dφ` is the derivative of `φ` on the domain. -/
  hasFDerivAt : ∀ u ∈ dom, HasFDerivAt φ (dφ u) u

variable {ι : Type*} [DecidableEq ι]

namespace ElementalStep

/-- Execution of one step: overwrite the output register with `φ` of the arguments. -/
def exec (I : ElementalStep ι) (v : ι → ℝ) : ι → ℝ :=
  Function.update v I.out (I.φ (v ∘ I.args))

/-- The tangent step `vDot out ← Σ_j ∂_j φ · vDot (args j)` at the state `v`: the elementary
Jacobian of Griewank–Walther (3.7) acting on the register file. -/
def tangent (I : ElementalStep ι) (v vDot : ι → ℝ) : ι → ℝ :=
  Function.update vDot I.out (I.dφ (v ∘ I.args) (vDot ∘ I.args))

/-- The adjoint step at the state `v`, the transpose (3.11) of Griewank–Walther with overwriting:
read `c = vBar out`, set `vBar out ← 0`, then add `c · ∂_j φ` to `vBar (args j)` for every
`j`. -/
def adjoint (I : ElementalStep ι) (v vBar : ι → ℝ) : ι → ℝ :=
  Function.update vBar I.out 0 +
    ∑ j, Pi.single (I.args j) (vBar I.out * I.dφ (v ∘ I.args) (Pi.single j 1))

/-- Unfold `ElementalStep.exec`. -/
theorem exec_def (I : ElementalStep ι) (v : ι → ℝ) :
    I.exec v = Function.update v I.out (I.φ (v ∘ I.args)) := by
  rw [exec]

/-- Unfold `ElementalStep.tangent`. -/
theorem tangent_def (I : ElementalStep ι) (v vDot : ι → ℝ) :
    I.tangent v vDot = Function.update vDot I.out (I.dφ (v ∘ I.args) (vDot ∘ I.args)) := by
  rw [tangent]

/-- Unfold `ElementalStep.adjoint`. -/
theorem adjoint_def (I : ElementalStep ι) (v vBar : ι → ℝ) :
    I.adjoint v vBar = Function.update vBar I.out 0 +
      ∑ j, Pi.single (I.args j) (vBar I.out * I.dφ (v ∘ I.args) (Pi.single j 1)) := by
  rw [adjoint]

/-- The register state as the argument vector of the step: a continuous linear map. -/
private def argsCLM (I : ElementalStep ι) : (ι → ℝ) →L[ℝ] (Fin I.arity → ℝ) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (I.args k)

omit [DecidableEq ι] in
/-- The map `argsCLM` reads the argument registers. -/
private theorem argsCLM_apply (I : ElementalStep ι) (v : ι → ℝ) : I.argsCLM v = v ∘ I.args :=
  rfl

/-- One step, register by register, with the arguments read through `argsCLM`. -/
private theorem exec_eq_ite (I : ElementalStep ι) :
    I.exec = fun w j => if j = I.out then I.φ (I.argsCLM w) else w j := by
  funext w j
  rw [exec_def, Function.update_apply, argsCLM_apply]

/-- At a state whose arguments lie in the domain, one step is differentiable and its derivative is
the tangent step. -/
theorem exists_hasFDerivAt_exec [Finite ι] (I : ElementalStep ι) {v : ι → ℝ}
    (hv : v ∘ I.args ∈ I.dom) :
    ∃ L : (ι → ℝ) →L[ℝ] (ι → ℝ), HasFDerivAt I.exec L v ∧ ∀ vDot, L vDot = I.tangent v vDot := by
  have := Fintype.ofFinite ι
  refine ⟨ContinuousLinearMap.pi fun j => if j = I.out then (I.dφ (v ∘ I.args)).comp I.argsCLM
    else ContinuousLinearMap.proj j, ?_, fun vDot => ?_⟩
  · rw [exec_eq_ite]
    refine hasFDerivAt_pi.2 fun j => ?_
    split_ifs
    · exact (I.hasFDerivAt _ hv).comp v I.argsCLM.hasFDerivAt
    · exact hasFDerivAt_apply j v
  · funext j
    rw [tangent_def, Function.update_apply, ContinuousLinearMap.pi_apply]
    split_ifs <;>
      simp only [ContinuousLinearMap.comp_apply, argsCLM_apply, ContinuousLinearMap.proj_apply]

/-- One step is `C^d` where its arguments lie in the domain, if its elemental function is. -/
theorem contDiffOn_exec [Fintype ι] (I : ElementalStep ι) {d : WithTop ℕ∞}
    (hI : ContDiffOn ℝ d I.φ I.dom) : ContDiffOn ℝ d I.exec {v | v ∘ I.args ∈ I.dom} := by
  rw [exec_eq_ite]
  refine contDiffOn_pi.2 fun j => ?_
  split_ifs
  · exact hI.comp I.argsCLM.contDiff.contDiffOn fun w hw => by rwa [argsCLM_apply]
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).contDiff.contDiffOn

/-- One step is continuous where its arguments lie in the domain. -/
theorem continuousOn_exec (I : ElementalStep ι) :
    ContinuousOn I.exec {v | v ∘ I.args ∈ I.dom} := by
  rw [exec_eq_ite]
  refine continuousOn_pi.2 fun j => ?_
  split_ifs
  · intro w hw
    have hφ : ContinuousAt I.φ (I.argsCLM w) := by
      rw [argsCLM_apply]
      exact (I.hasFDerivAt _ hw).continuousAt
    exact (hφ.comp I.argsCLM.continuous.continuousAt).continuousWithinAt
  · exact (continuous_apply j).continuousOn

omit [DecidableEq ι] in
/-- The states whose arguments lie in the domain of a step form an open set. -/
theorem isOpen_setOf_comp_args_mem_dom (I : ElementalStep ι) :
    IsOpen {v : ι → ℝ | v ∘ I.args ∈ I.dom} := by
  simpa only [Set.preimage, argsCLM_apply] using I.isOpen_dom.preimage I.argsCLM.continuous

/-- The adjoint step is the transpose of the tangent step at the same state. -/
theorem adjoint_pairing [Fintype ι] (I : ElementalStep ι) (v vBar vDot : ι → ℝ) :
    ∑ i, I.adjoint v vBar i * vDot i = ∑ i, vBar i * I.tangent v vDot i := by
  -- `dφ` applied to the argument tangent, expanded in the unit vectors of `Fin I.arity → ℝ`
  have hlin : vBar I.out * I.dφ (v ∘ I.args) (vDot ∘ I.args) =
      ∑ j, vBar I.out * I.dφ (v ∘ I.args) (Pi.single j 1) * vDot (I.args j) := by
    conv_lhs => rw [pi_eq_sum_univ' (vDot ∘ I.args)]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Function.comp_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have key : I.adjoint v vBar ⬝ᵥ vDot = vBar ⬝ᵥ I.tangent v vDot := by
    simp only [adjoint_def, tangent_def, Pi.update_eq_sub_add_single, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub, sum_dotProduct, single_dotProduct,
      dotProduct_single, zero_mul, add_zero, hlin]
  -- both sides of the goal are the dot products of `key`, unfolded
  simpa only [dotProduct] using key

end ElementalStep

/-- Running a program of elemental steps. -/
def run : List (ElementalStep ι) → (ι → ℝ) → (ι → ℝ)
  | [], v => v
  | I :: P, v => run P (I.exec v)

/-- The domain of a program: the states at which every step's arguments lie in its domain. -/
def runDom : List (ElementalStep ι) → Set (ι → ℝ)
  | [] => univ
  | I :: P => {v | v ∘ I.args ∈ I.dom ∧ I.exec v ∈ runDom P}

/-- The forward (tangent) sweep at the state `v`. -/
def runTangent : List (ElementalStep ι) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ)
  | [], _, vDot => vDot
  | I :: P, v, vDot => runTangent P (I.exec v) (I.tangent v vDot)

/-- The reverse (adjoint) sweep at the state `v`: the steps are undone in reverse order, each at
the register state before it. -/
def runAdjoint : List (ElementalStep ι) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ)
  | [], _, vBar => vBar
  | I :: P, v, vBar => I.adjoint v (runAdjoint P (I.exec v) vBar)

/-- The empty program does nothing. -/
@[simp] theorem run_nil (v : ι → ℝ) : run [] v = v := by rw [run]

/-- Running `I :: P` runs `I`, then `P`. -/
@[simp] theorem run_cons (I : ElementalStep ι) (P : List (ElementalStep ι)) (v : ι → ℝ) :
    run (I :: P) v = run P (I.exec v) := by rw [run]

/-- Running `I :: P` is running `P` after `I`, as a composition. -/
theorem run_cons_eq_comp (I : ElementalStep ι) (P : List (ElementalStep ι)) :
    run (I :: P) = run P ∘ I.exec :=
  funext fun v => run_cons I P v

/-- Running `P ++ Q` runs `P`, then `Q`. -/
@[simp] theorem run_append (P Q : List (ElementalStep ι)) (v : ι → ℝ) :
    run (P ++ Q) v = run Q (run P v) := by
  induction P generalizing v with
  | nil => rw [List.nil_append, run_nil]
  | cons I P ih => rw [List.cons_append, run_cons, run_cons, ih]

/-- The domain of the empty program is everything. -/
@[simp] theorem runDom_nil : runDom ([] : List (ElementalStep ι)) = univ := by rw [runDom]

/-- Unfold the domain of `I :: P`. -/
theorem runDom_cons (I : ElementalStep ι) (P : List (ElementalStep ι)) :
    runDom (I :: P) = {v | v ∘ I.args ∈ I.dom ∧ I.exec v ∈ runDom P} := by rw [runDom]

/-- Membership in the domain of `I :: P`. -/
@[simp] theorem mem_runDom_cons {I : ElementalStep ι} {P : List (ElementalStep ι)}
    {v : ι → ℝ} : v ∈ runDom (I :: P) ↔ v ∘ I.args ∈ I.dom ∧ I.exec v ∈ runDom P := by
  rw [runDom_cons, Set.mem_ofPred_eq]

/-- Membership in the domain of `P ++ Q`. -/
@[simp] theorem mem_runDom_append {P Q : List (ElementalStep ι)} {v : ι → ℝ} :
    v ∈ runDom (P ++ Q) ↔ v ∈ runDom P ∧ run P v ∈ runDom Q := by
  induction P generalizing v with
  | nil => simp only [List.nil_append, runDom_nil, run_nil, Set.mem_univ, true_and]
  | cons I P ih => rw [List.cons_append, mem_runDom_cons, ih, mem_runDom_cons, run_cons, and_assoc]

/-- The forward sweep of the empty program. -/
@[simp] theorem runTangent_nil (v vDot : ι → ℝ) : runTangent [] v vDot = vDot := by
  rw [runTangent]

/-- The forward sweep of `I :: P`. -/
@[simp] theorem runTangent_cons (I : ElementalStep ι) (P : List (ElementalStep ι))
    (v vDot : ι → ℝ) : runTangent (I :: P) v vDot = runTangent P (I.exec v) (I.tangent v vDot) := by
  rw [runTangent]

/-- The forward sweep of `P ++ Q`: the sweep of `P`, then that of `Q` at the state `run P v`. -/
@[simp] theorem runTangent_append (P Q : List (ElementalStep ι)) (v vDot : ι → ℝ) :
    runTangent (P ++ Q) v vDot = runTangent Q (run P v) (runTangent P v vDot) := by
  induction P generalizing v vDot with
  | nil => rw [List.nil_append, run_nil, runTangent_nil]
  | cons I P ih => rw [List.cons_append, runTangent_cons, runTangent_cons, ih, run_cons]

/-- The reverse sweep of the empty program. -/
@[simp] theorem runAdjoint_nil (v vBar : ι → ℝ) : runAdjoint [] v vBar = vBar := by
  rw [runAdjoint]

/-- The reverse sweep of `I :: P`. -/
@[simp] theorem runAdjoint_cons (I : ElementalStep ι) (P : List (ElementalStep ι))
    (v vBar : ι → ℝ) : runAdjoint (I :: P) v vBar = I.adjoint v (runAdjoint P (I.exec v) vBar) := by
  rw [runAdjoint]

/-- The reverse sweep of `P ++ Q`: the sweep of `Q` at the state `run P v`, then that of `P`. -/
@[simp] theorem runAdjoint_append (P Q : List (ElementalStep ι)) (v vBar : ι → ℝ) :
    runAdjoint (P ++ Q) v vBar = runAdjoint P v (runAdjoint Q (run P v) vBar) := by
  induction P generalizing v with
  | nil => rw [List.nil_append, run_nil, runAdjoint_nil]
  | cons I P ih => rw [List.cons_append, runAdjoint_cons, runAdjoint_cons, ih, run_cons]

/-- On its domain a program is differentiable, with the forward sweep as derivative. -/
theorem exists_hasFDerivAt_run [Finite ι] (P : List (ElementalStep ι)) {v : ι → ℝ}
    (hv : v ∈ runDom P) :
    ∃ L : (ι → ℝ) →L[ℝ] (ι → ℝ), HasFDerivAt (run P) L v ∧
      ∀ vDot, L vDot = runTangent P v vDot := by
  have := Fintype.ofFinite ι
  induction P generalizing v with
  | nil =>
    exact ⟨.id ℝ _, (hasFDerivAt_id v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => run_nil w), fun vDot => (runTangent_nil v vDot).symm⟩
  | cons I P ih =>
    rw [mem_runDom_cons] at hv
    obtain ⟨L₁, h₁, e₁⟩ := I.exists_hasFDerivAt_exec hv.1
    obtain ⟨L₂, h₂, e₂⟩ := ih hv.2
    refine ⟨L₂.comp L₁, ?_, fun vDot => ?_⟩
    · rw [run_cons_eq_comp]
      exact h₂.comp v h₁
    · rw [ContinuousLinearMap.comp_apply, e₁, e₂, runTangent_cons]

/-- The forward sweep computes the derivative (Griewank–Walther, (3.8)–(3.9) and Table 3.4). -/
theorem runTangent_eq_fderiv [Finite ι] (P : List (ElementalStep ι)) {v : ι → ℝ}
    (hv : v ∈ runDom P) :
    DifferentiableAt ℝ (run P) v ∧ ∀ vDot, runTangent P v vDot = fderiv ℝ (run P) v vDot := by
  obtain ⟨L, h, e⟩ := exists_hasFDerivAt_run P hv
  exact ⟨h.differentiableAt, fun vDot => by rw [h.fderiv, e]⟩

variable [Fintype ι]

/-- Smoothness of composite functions (Griewank–Walther, Proposition 2.1): the domain of a
program is open, and the program is `C^d` there when every elemental function is `C^d` on its
domain. -/
theorem isOpen_runDom_and_contDiffOn (P : List (ElementalStep ι)) {d : WithTop ℕ∞}
    (hP : ∀ I ∈ P, ContDiffOn ℝ d I.φ I.dom) :
    IsOpen (runDom P) ∧ ContDiffOn ℝ d (run P) (runDom P) := by
  induction P with
  | nil =>
    rw [runDom_nil]
    exact ⟨isOpen_univ, contDiffOn_id.congr fun v _ => run_nil v⟩
  | cons I P ih =>
    obtain ⟨ho, hc⟩ := ih fun J hJ => hP J (List.mem_cons_of_mem I hJ)
    have hD : runDom (I :: P) = {v | v ∘ I.args ∈ I.dom} ∩ I.exec ⁻¹' runDom P := by
      ext v
      simp only [mem_runDom_cons, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rw [hD]
      exact I.continuousOn_exec.isOpen_inter_preimage I.isOpen_setOf_comp_args_mem_dom ho
    · rw [run_cons_eq_comp]
      exact hc.comp ((I.contDiffOn_exec (hP I List.mem_cons_self)).mono fun v hv =>
        (mem_runDom_cons.1 hv).1) fun v hv => (mem_runDom_cons.1 hv).2

/-- The reverse sweep is the transpose of the forward sweep (Griewank–Walther, (3.4) and
(3.10)): `⟨xBar, xDot⟩ = ⟨yBar, yDot⟩`. No domain hypothesis is needed; the identity is
algebraic. -/
theorem runAdjoint_pairing (P : List (ElementalStep ι)) (v vBar vDot : ι → ℝ) :
    ∑ i, runAdjoint P v vBar i * vDot i = ∑ i, vBar i * runTangent P v vDot i := by
  induction P generalizing v vDot with
  | nil => simp
  | cons I P ih => rw [runAdjoint_cons, runTangent_cons, I.adjoint_pairing, ih]

/-- The reverse sweep seeded with the `o`-th unit vector computes the gradient of the `o`-th
output register (Griewank–Walther, (3.3)). -/
theorem runAdjoint_single_eq_fderiv (P : List (ElementalStep ι)) {v : ι → ℝ}
    (hv : v ∈ runDom P) (o : ι) (vDot : ι → ℝ) :
    ∑ i, runAdjoint P v (Pi.single o 1) i * vDot i = fderiv ℝ (fun w ↦ run P w o) v vDot := by
  obtain ⟨L, h, e⟩ := exists_hasFDerivAt_run P hv
  have ho : HasFDerivAt (fun w ↦ run P w o) ((ContinuousLinearMap.proj o).comp L) v :=
    (hasFDerivAt_apply (𝕜 := ℝ) o (run P v)).comp v h
  rw [runAdjoint_pairing, ho.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, e]
  simp [Pi.single_apply]

end AlgorithmicDifferentiation
end TauCeti
