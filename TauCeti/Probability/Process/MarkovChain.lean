/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.IonescuTulcea.PartialTraj
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Process.PathLaw.FiniteMarginals
public import Mathlib.Probability.HasLaw

/-!
# The path law of a homogeneous Markov chain

Given an initial law `ν` on a state space `α` and a transition kernel `κ : Kernel α α`, this file
builds the law `markovChainLaw ν κ` of the associated homogeneous Markov chain as a measure on path
space `ℕ → α`, and computes its finite-dimensional laws.

The construction is Mathlib's Ionescu–Tulcea measure `ProbabilityTheory.Kernel.trajMeasure` for the
time-indexed homogeneous kernel family that reads the current state off the trajectory so far and
steps by the fixed transition kernel `κ`. For a finite initial measure `ν`, two facts identify the
resulting measure (`eq_markovChainLaw`): its time-zero marginal is `ν`, and it has the Markov
property `markovChainLaw_map_prefix_succ_eq_compProd`, which recursively determines the law of a
prefix of length `n + 1` from the law of a prefix of length `n`. On a state space with measurable
singletons that recursion unwinds to the familiar product formula
`markovChainLaw_map_prefix_apply_singleton`,

```text
ℙ(X₀ = w 0, …, X n = w n) = ν {w 0} * ∏ i, κ (w i) {w (i + 1)},
```

which is the defining property of a Markov chain, and the form in which the finite path masses are
consumed downstream.

Started from a fixed state `x`, the chain has law `κ.markovChainKernel x`. This path-law kernel
depends measurably on `x`, its time-`n` marginals are the kernel powers `κ ^ n`, and integrating it
against an arbitrary initial law `ν` gives `markovChainLaw ν κ`; in particular the time-`n` law of
the chain is `(κ ^ n) ∘ₘ ν`.

A process `X` on an arbitrary measure space is identified with the chain through the law of its
path, `HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ`. Both identifications of the path law
above characterize this property for `X`, and facts about the coordinate process transfer to `X`
along it, so no canonical sample space is imposed on users.

## Main definitions

* `TauCeti.Probability.markovChainLaw` — the path law of the homogeneous Markov chain with initial
  law `ν` and transition kernel `κ`.
* `ProbabilityTheory.Kernel.markovChainKernel` — the path-law kernel
  `x ↦ markovChainLaw (dirac x) κ`, the law of the chain as a measurable function of its starting
  state.

## Main results

* `TauCeti.Probability.markovChainLaw_map_eval_zero` — the chain starts from `ν`;
  `TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero` — started at `a₀`, it is almost surely
  at `a₀` at time zero; `TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero_mem_iff` is the
  same statement read through a measurable set, without measurable singletons.
* `MeasureTheory.Measure.markovChainLaw_eq_comp` — the path law with initial law `ν` is the path-law
  kernel integrated against `ν`. Consequently the path law is additive in a countable sum of initial
  measures (`MeasureTheory.Measure.markovChainLaw_sum`).
* `MeasureTheory.Measure.markovChainLaw_map_eval` — the state at time `n` has law `(κ ^ n) ∘ₘ ν`;
  `ProbabilityTheory.Kernel.markovChainKernel_map_eval` is the kernel form, and
  `MeasureTheory.Measure.markovChainLaw_setOf_apply_eq_comp` evaluates it at a singleton.
* `TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd` — the Markov property: the joint
  law of a prefix and of the next state is the prefix law extended by one `κ`-step from its last
  coordinate.
* `TauCeti.Probability.markovChainLaw_map_pair_succ`,
  `TauCeti.Probability.markovChainLaw_map_eval_succ` — the two-coordinate form of the Markov
  property and the forward recursion for the one-dimensional marginals.
* `TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton` — on a state space with
  measurable singletons, the mass of a finite path is the initial weight times the product of the
  transition weights; `MeasureTheory.Measure.markovChainLaw_prefixLaw_singleton` is the same formula
  for the prefix laws of the coordinate process.
* `MeasureTheory.Measure.eq_markovChainLaw` — for a finite initial measure `ν`, the path law is the
  only measure on path space with initial law `ν` satisfying the Markov recursion for its prefix
  laws.
* `TauCeti.Probability.markovChainLaw_dirac_deterministic`,
  `ProbabilityTheory.Kernel.markovChainKernel_deterministic`,
  `MeasureTheory.Measure.markovChainLaw_deterministic` — for a deterministic kernel
  `deterministic f hf`, the path law pushes the initial law forward along the orbit map
  `a ↦ (n ↦ f^[n] a)`.
* `TauCeti.Probability.markovChainLaw_dirac_of_apply_eq_dirac` — started at an absorbing
  state `a`, that is `κ a = dirac a`, the path law is the point mass at the constant path.
* `TauCeti.Probability.hasLaw_markovChainLaw_iff` — a process on an arbitrary measure space has
  path law `markovChainLaw ν κ` exactly when it starts from `ν` and its prefix laws satisfy the
  Markov recursion.
* `TauCeti.Probability.prefixLaw_compProd_apply_prod` — for any process, the prefix-law side of
  that recursion, evaluated on a rectangle `A ×ˢ C`, is the integral of `κ (X n) C` over the event
  `{(X 0, …, X n) ∈ A}`.
* `TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton` — on a countable state space,
  a process has path law `markovChainLaw ν κ` exactly when its finite path masses are given by the
  product formula.
* `ProbabilityTheory.HasLaw.eval_markovChainLaw` — the time-`n` law of such a process. The joint
  law of `(X n, X (n + k))` is `ProbabilityTheory.HasLaw.pair_add_markovChainLaw` in
  `TauCeti.Probability.MarkovChain.Cylinder`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.1, for the time-`n` marginals
  as the initial law propagated by the `n`-step transition kernel.
* Olav Kallenberg, *Foundations of Modern Probability*, 2nd edition, Springer, 2002, Chapter 7,
  for the path law of a Markov chain with a given initial law and transition kernel.
-/

public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory

open scoped ENNReal

namespace TauCeti

namespace Probability

variable {α : Type*} [MeasurableSpace α]

/-- Reading a trajectory indexed by the times `≤ n` as a tuple of length `n + 1`.

This is the change of index that connects Mathlib's Ionescu–Tulcea API, which restricts a path to
`Finset.Iic n`, with the `Fin`-indexed prefix laws used downstream. -/
private def iicEquivFin (α : Type*) [MeasurableSpace α] (n : ℕ) :
    ((_ : ↥(Iic n)) → α) ≃ᵐ (Fin (n + 1) → α) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ↥(Iic n) => α)
    ((Iic n).orderIsoOfFin (k := n + 1) (by simp))).symm

private theorem coe_orderIsoIic_apply (n : ℕ) (i : Fin (n + 1)) :
    (((Iic n).orderIsoOfFin (k := n + 1) (by simp) i : ↥(Iic n)) : ℕ) = i := by
  rw [Finset.coe_orderIsoOfFin_apply]
  symm
  exact congrFun (Finset.orderEmbOfFin_unique (by simp)
    (fun j => mem_Iic.2 (Nat.le_of_lt_succ j.isLt)) Fin.val_strictMono) i

@[simp]
private theorem iicEquivFin_apply (n : ℕ) (u : (_ : ↥(Iic n)) → α) (i : Fin (n + 1)) :
    iicEquivFin α n u i = u ⟨i.val, mem_Iic.2 (Nat.lt_succ_iff.1 i.isLt)⟩ :=
  by
    -- `piCongrLeft` acts by precomposition, so its coercion reduces definitionally to this value.
    change u ((Iic n).orderIsoOfFin (k := n + 1) (by simp) i) = _
    congr 1
    ext
    exact coe_orderIsoIic_apply n i

@[simp]
private theorem iicEquivFin_symm_apply (n : ℕ) (w : Fin (n + 1) → α) (j : ↥(Iic n)) :
    (iicEquivFin α n).symm w j = w ⟨j.val, Nat.lt_succ_iff.2 (mem_Iic.1 j.property)⟩ :=
  by
    simp only [iicEquivFin, MeasurableEquiv.symm_symm]
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp only [eq_rec_constant]
    congr 1
    ext
    -- The subtype coercion exposes the value component of the inverse order isomorphism.
    change (((Iic n).orderIsoOfFin (k := n + 1) (by simp)).symm j : Fin (n + 1)).val = j.val
    have h := coe_orderIsoIic_apply n
      (((Iic n).orderIsoOfFin (k := n + 1) (by simp)).symm j)
    simpa using h.symm

/-- **The path law of a homogeneous Markov chain** with initial law `ν` and transition kernel `κ`:
the Ionescu–Tulcea measure of the time-indexed homogeneous family `chainStep (fun _ ↦ κ)`
induced by the fixed transition kernel `κ`. -/
def markovChainLaw (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ] : Measure (ℕ → α) :=
  Kernel.trajMeasure (X := fun _ => α) ν (chainStep (fun _ ↦ κ))

variable (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]

/-- The homogeneous chain law is the trajectory measure of the kernels that apply `κ` to
the last state of each prefix. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_eq_trajMeasure :
    markovChainLaw ν κ = Kernel.trajMeasure (X := fun _ ↦ α) ν (chainStep (fun _ ↦ κ)) := (rfl)

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (markovChainLaw ν κ) :=
  inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure _ _))

instance [IsFiniteMeasure ν] : IsFiniteMeasure (markovChainLaw ν κ) :=
  inferInstanceAs (IsFiniteMeasure (Kernel.trajMeasure _ _))

instance [SFinite ν] : SFinite (markovChainLaw ν κ) :=
  inferInstanceAs (SFinite (Kernel.trajMeasure _ _))

/-- **The path-law kernel of a homogeneous Markov chain**: the kernel sending a state `x` to the law
`markovChainLaw (Measure.dirac x) κ` of the chain started at `x` (`markovChainKernel_apply`). Being
a kernel, it records that this law depends measurably on the starting state, and every path law of
the chain is its mixture over the initial law (`markovChainLaw_eq_comp`). -/
def _root_.ProbabilityTheory.Kernel.markovChainKernel : Kernel α (ℕ → α) :=
  (Kernel.traj (chainStep (fun _ ↦ κ)) 0).comap
    (MeasurableEquiv.piUnique fun _ : ↥(Iic (0 : ℕ)) => α).symm
    (MeasurableEquiv.measurable _)

instance : IsMarkovKernel κ.markovChainKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.comap _ _ _))

/-- **The path law is a mixture of the laws started at fixed states**: the path law with initial
law `ν` is the path-law kernel integrated against `ν`. This holds for every initial measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_eq_comp :
    markovChainLaw ν κ = κ.markovChainKernel ∘ₘ ν := by
  rw [markovChainLaw, Kernel.trajMeasure,
    Measure.bind_map (MeasurableEquiv.measurable _).aemeasurable (Kernel.aemeasurable _),
    Kernel.markovChainKernel, Kernel.coe_comap, Function.comp_def]

/-- The path law of a countable sum of initial measures is the sum of their path laws. This
extends statements about finite initial measures to s-finite ones through `sum_sfiniteSeq`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_sum {ι : Type*} (μ : ι → Measure α) :
    markovChainLaw (Measure.sum μ) κ = Measure.sum fun i => markovChainLaw (μ i) κ := by
  simp_rw [Measure.markovChainLaw_eq_comp]
  exact Measure.bind_sum _ _ κ.markovChainKernel.aemeasurable

/-- The path-law kernel evaluated at a state `x` is the law of the chain started at `x`. -/
@[simp]
theorem _root_.ProbabilityTheory.Kernel.markovChainKernel_apply (x : α) :
    κ.markovChainKernel x = markovChainLaw (Measure.dirac x) κ := by
  rw [Measure.markovChainLaw_eq_comp, Measure.dirac_bind (Kernel.measurable _)]

/-- **The law of the chain depends measurably on its starting state.** -/
theorem _root_.ProbabilityTheory.Kernel.measurable_markovChainLaw_dirac :
    Measurable fun x => markovChainLaw (Measure.dirac x) κ := by
  have h : (fun x => markovChainLaw (Measure.dirac x) κ) = κ.markovChainKernel :=
    funext fun x => (κ.markovChainKernel_apply x).symm
  rw [h]
  exact κ.markovChainKernel.measurable

/-- **Expectations depend measurably on the starting state.** For a strongly measurable function
`f` of the path, the expectation of `f` for the chain started at `x` is a strongly measurable
function of `x`. -/
theorem _root_.MeasureTheory.StronglyMeasurable.integral_markovChainLaw_dirac {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ℕ → α) → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun x => ∫ ω, f ω ∂markovChainLaw (Measure.dirac x) κ := by
  simpa only [Kernel.markovChainKernel_apply] using
    hf.integral_kernel (κ := κ.markovChainKernel)

/-- **The chain starts from its initial law.** -/
@[simp]
theorem markovChainLaw_map_eval_zero :
    (markovChainLaw ν κ).map (fun x => x 0) = ν :=
  Kernel.trajMeasure_map_eval_zero

/-- **A chain started at `a₀` starts at `a₀`.** -/
theorem markovChainLaw_dirac_ae_apply_zero [MeasurableSingletonClass α] (a₀ : α) :
    ∀ᵐ x ∂(markovChainLaw (Measure.dirac a₀) κ), x 0 = a₀ :=
  HasLaw.ae_eq_of_dirac
    ⟨(measurable_pi_apply 0).aemeasurable, markovChainLaw_map_eval_zero _ _⟩

/-- Started at `x`, the chain is at time zero in a measurable set `A` exactly when `x ∈ A`, almost
surely. -/
theorem markovChainLaw_dirac_ae_apply_zero_mem_iff {A : Set α} (hA : MeasurableSet A) (x : α) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω 0 ∈ A ↔ x ∈ A := by
  have hset : MeasurableSet {y : α | y ∈ A ↔ x ∈ A} := by
    by_cases hx : x ∈ A
    · simpa only [hx, iff_true, Set.ofPred_mem_eq] using hA
    · simpa only [hx, iff_false, Set.compl_def] using hA.compl
  have h : ∀ᵐ y ∂(markovChainLaw (Measure.dirac x) κ).map (fun ω => ω 0), y ∈ A ↔ x ∈ A := by
    rw [markovChainLaw_map_eval_zero, ae_dirac_iff hset]
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h

/-- **The Markov property of the chain.** The joint law of the length-`n + 1` prefix
`(X 0, …, X n)` and of the next state `X (n + 1)` is the prefix law extended by one `κ`-step out of
the last coordinate of the prefix. Together with `markovChainLaw_map_eval_zero` this determines all
the finite-dimensional laws of the chain. -/
theorem markovChainLaw_map_prefix_succ_eq_compProd [SFinite ν] (n : ℕ) :
    (markovChainLaw ν κ).map (fun x => ((fun i : Fin (n + 1) => x i.val), x (n + 1)))
      = ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val) ⊗ₘ
        κ.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) := by
  have he : Measurable (iicEquivFin α n) := (iicEquivFin α n).measurable
  have hmap : Measurable (Prod.map (iicEquivFin α n) (id : α → α)) := he.prodMap measurable_id
  have hstep : chainStep (fun _ ↦ κ) n
      = (κ.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).comap (iicEquivFin α n) he := by
    ext u s _
    simp [chainStep_apply, pathEval_apply, Kernel.comap_apply, iicEquivFin_apply]
  calc (markovChainLaw ν κ).map (fun x => ((fun i : Fin (n + 1) => x i.val), x (n + 1)))
      = ((markovChainLaw ν κ).map (fun x => (frestrictLe n x, x (n + 1)))).map
          (Prod.map (iicEquivFin α n) id) := by
        rw [Measure.map_map hmap (by fun_prop)]
        congr 1
        funext x
        apply Prod.ext
        · funext i
          simp [frestrictLe, iicEquivFin_apply]
        · rfl
    _ = (((markovChainLaw ν κ).map (frestrictLe n)) ⊗ₘ chainStep (fun _ ↦ κ) n).map
          (Prod.map (iicEquivFin α n) id) := by
        rw [markovChainLaw,
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
    _ = ((markovChainLaw ν κ).map (frestrictLe n)).map (iicEquivFin α n) ⊗ₘ
          κ.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
        rw [hstep]; exact Measure.map_prodMap_compProd_comap _ _ he
    _ = _ := by
        rw [Measure.map_map he (measurable_frestrictLe n)]
        congr 2
        funext x i
        exact iicEquivFin_apply n (frestrictLe n x) i

/-- **The one-step transition law of the chain.** The joint law of the states at times `n` and
`n + 1` is the time-`n` law extended by `κ`; this is the Markov property read off two coordinates
rather than a whole prefix. -/
theorem markovChainLaw_map_pair_succ [SFinite ν] (n : ℕ) :
    (markovChainLaw ν κ).map (fun x => (x n, x (n + 1)))
      = ((markovChainLaw ν κ).map fun x => x n) ⊗ₘ κ := by
  have hlast : Measurable fun w : Fin (n + 1) → α => w (Fin.last n) :=
    measurable_pi_apply (Fin.last n)
  have hmap : Measurable
      (Prod.map (fun w : Fin (n + 1) → α => w (Fin.last n)) (id : α → α)) :=
    hlast.prodMap measurable_id
  have hprod : Measurable
      fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), x (n + 1)) := by fun_prop
  calc (markovChainLaw ν κ).map (fun x => (x n, x (n + 1)))
      = ((markovChainLaw ν κ).map
          fun x => ((fun i : Fin (n + 1) => x i.val), x (n + 1))).map
          (Prod.map (fun w : Fin (n + 1) → α => w (Fin.last n)) id) := by
        rw [Measure.map_map hmap hprod]; rfl
    _ = (((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val) ⊗ₘ
          κ.comap (fun w : Fin (n + 1) → α => w (Fin.last n)) hlast).map
          (Prod.map (fun w : Fin (n + 1) → α => w (Fin.last n)) id) := by
        rw [markovChainLaw_map_prefix_succ_eq_compProd]
    _ = ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val).map
          (fun w : Fin (n + 1) → α => w (Fin.last n)) ⊗ₘ κ :=
        Measure.map_prodMap_compProd_comap _ _ hlast
    _ = _ := by rw [Measure.map_map hlast (by fun_prop)]; rfl

/-- The forward recursion for the time-`n` laws, for an s-finite initial law: the form used to
identify the marginals of the path-law kernel, from which `markovChainLaw_map_eval_succ` follows
for every initial law. -/
private theorem markovChainLaw_map_eval_succ_of_sFinite [SFinite ν] (n : ℕ) :
    (markovChainLaw ν κ).map (fun x => x (n + 1))
      = κ ∘ₘ ((markovChainLaw ν κ).map fun x => x n) := by
  rw [← Measure.snd_compProd, ← markovChainLaw_map_pair_succ, Measure.snd_map_prodMk₀]
  exacts [(measurable_pi_apply n).aemeasurable, (measurable_pi_apply (n + 1)).aemeasurable]

/-- **The time-`n` marginals of the path-law kernel are the kernel powers**: started at `x`, the
chain is at time `n` distributed as `(κ ^ n) x`. -/
@[simp]
theorem _root_.ProbabilityTheory.Kernel.markovChainKernel_map_eval (n : ℕ) :
    κ.markovChainKernel.map (fun w => w n) = κ ^ n := by
  ext1 x
  rw [Kernel.map_apply _ (measurable_pi_apply n), Kernel.markovChainKernel_apply]
  induction n with
  | zero =>
    rw [markovChainLaw_map_eval_zero, pow_zero]
    -- The unit of the monoid of kernels `Kernel α α` is `Kernel.id`, which has no rewrite lemma.
    exact (Kernel.id_apply x).symm
  | succ n ih =>
    rw [markovChainLaw_map_eval_succ_of_sFinite, ih, add_comm, Kernel.pow_add, pow_one,
      Kernel.comp_apply]

/-- **The time-`n` marginal of the chain**: the state at time `n` has law `(κ ^ n) ∘ₘ ν`, the
initial law propagated by the `n`-step transition kernel. This holds for every initial measure
`ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_eval (n : ℕ) :
    (markovChainLaw ν κ).map (fun w => w n) = (κ ^ n) ∘ₘ ν := by
  rw [Measure.markovChainLaw_eq_comp, Measure.map_comp _ _ (measurable_pi_apply n),
    Kernel.markovChainKernel_map_eval]

/-- **The time-`n` laws of the chain satisfy the forward recursion**: the law at time `n + 1` is the
law at time `n` pushed through the transition kernel. With `markovChainLaw_map_eval_zero` this
identifies every one-dimensional marginal of the chain, for every initial law `ν`. -/
@[simp]
theorem markovChainLaw_map_eval_succ (n : ℕ) :
    (markovChainLaw ν κ).map (fun x => x (n + 1))
      = κ ∘ₘ ((markovChainLaw ν κ).map fun x => x n) := by
  rw [Measure.markovChainLaw_map_eval, Measure.markovChainLaw_map_eval, Measure.comp_assoc,
    add_comm, Kernel.pow_add, pow_one]

/-- The time-one marginal of the Markov chain started from `Measure.dirac x` is the one-step
transition measure `κ x`. -/
theorem markovChainLaw_dirac_map_eval_one (x : α) :
    (markovChainLaw (Measure.dirac x) κ).map (fun ω : ℕ → α => ω 1) = κ x := by
  rw [markovChainLaw_map_eval_succ, markovChainLaw_map_eval_zero,
    Measure.dirac_bind κ.measurable]

/-- The chain is at `y` at time `n` with probability `((κ ^ n) ∘ₘ ν) {y}`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_setOf_apply_eq_comp
    [MeasurableSingletonClass α] (n : ℕ) (y : α) :
    markovChainLaw ν κ {x | x n = y} = ((κ ^ n) ∘ₘ ν) {y} := by
  rw [← Measure.markovChainLaw_map_eval, Measure.map_apply (measurable_pi_apply n)
    (measurableSet_singleton y)]
  simp only [Set.preimage, Set.mem_singleton_iff]

omit [IsMarkovKernel κ] in
/-- The section at `v` of the singleton of a pair `(Fin.init w, a)`, measured by the kernel `κ`
read off the last coordinate of `v`, is the indicator of `v = Fin.init w` times the transition
weight from the last coordinate of `Fin.init w` to `a`. -/
private theorem comap_apply_prodMk_preimage_singleton {n : ℕ}
    (w : Fin (n + 2) → α) (v : Fin (n + 1) → α) :
    (κ.comap (fun y : Fin (n + 1) → α => y (Fin.last n)) (measurable_pi_apply (Fin.last n))) v
        (Prod.mk v ⁻¹' ({(Fin.init w, w (Fin.last (n + 1)))} :
          Set ((Fin (n + 1) → α) × α)))
      = Set.indicator {Fin.init w}
          (fun _ => κ (w (Fin.last n).castSucc) {w (Fin.last (n + 1))}) v := by
  by_cases hv : v = Fin.init w
  · subst hv
    have hfibre : (Prod.mk (Fin.init w) ⁻¹'
        ({(Fin.init w, w (Fin.last (n + 1)))} : Set ((Fin (n + 1) → α) × α)))
        = {w (Fin.last (n + 1))} := by
      ext c; simp
    rw [hfibre, Kernel.comap_apply]
    simp [Fin.init]
  · have hfibre : (Prod.mk v ⁻¹'
        ({(Fin.init w, w (Fin.last (n + 1)))} : Set ((Fin (n + 1) → α) × α))) = ∅ := by
      ext c; simp [hv]
    rw [hfibre]
    simp [hv]

/-- The finite path masses of the chain for an s-finite initial law, used to derive
`markovChainLaw_map_prefix_apply_singleton` for every initial law. -/
private theorem markovChainLaw_map_prefix_apply_singleton_of_sFinite [SFinite ν]
    [MeasurableSingletonClass α] (n : ℕ) (w : Fin (n + 1) → α) :
    ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val) {w}
      = ν {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ} := by
  induction n with
  | zero =>
    have hc : (fun (x : ℕ → α) (i : Fin 1) => x i.val)
        = (fun (a : α) (_ : Fin 1) => a) ∘ (fun x : ℕ → α => x 0) := by
      funext x i
      simp
    have hpre : (fun (a : α) (_ : Fin 1) => a) ⁻¹' {w} = {w 0} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      exact ⟨fun h => h 0, fun h i => by rw [h, Subsingleton.elim (0 : Fin 1) i]⟩
    rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), markovChainLaw_map_eval_zero,
      Measure.map_apply (by fun_prop) (measurableSet_singleton w), hpre]
    simp
  | succ n ih =>
    have hprod : Measurable
        fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), x (n + 1)) := by fun_prop
    have hpre : (fun (x : ℕ → α) (i : Fin (n + 2)) => x i.val) ⁻¹' {w}
        = (fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), x (n + 1))) ⁻¹'
          {(Fin.init w, w (Fin.last (n + 1)))} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff]
      refine ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last (n + 1))⟩, fun h i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact h.2
      · exact h.1 j
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w), hpre,
      ← Measure.map_apply hprod (measurableSet_singleton _),
      markovChainLaw_map_prefix_succ_eq_compProd, Measure.compProd_apply
        (measurableSet_singleton _)]
    have hint := comap_apply_prodMk_preimage_singleton κ w
    rw [lintegral_congr hint, lintegral_indicator (measurableSet_singleton _),
      setLIntegral_const, ih (Fin.init w), Fin.prod_univ_castSucc]
    have hsucc : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    simp only [Fin.init, Fin.castSucc_zero, hsucc, Fin.succ_castSucc]
    ring

/-- **The finite path masses of the chain.** On a state space with measurable singletons the mass a
homogeneous Markov chain gives to a finite path is the initial weight of its first state times the
product of the transition weights along it. This is the defining product form of the
finite-dimensional laws of a Markov chain. -/
theorem markovChainLaw_map_prefix_apply_singleton
    [MeasurableSingletonClass α] (n : ℕ) (w : Fin (n + 1) → α) :
    ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val) {w}
      = ν {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ} := by
  have hg : Measurable fun (x : ℕ → α) (i : Fin (n + 1)) => x i.val := by fun_prop
  rw [Measure.markovChainLaw_eq_comp, Measure.map_comp _ _ hg,
    Measure.bind_apply (measurableSet_singleton w) (Kernel.aemeasurable _)]
  have hx (x : α) : (κ.markovChainKernel.map fun x (i : Fin (n + 1)) => x i.val) x {w}
      = ({w 0} : Set α).indicator (fun _ => ∏ i : Fin n, κ (w i.castSucc) {w i.succ}) x := by
    rw [Kernel.map_apply _ hg, Kernel.markovChainKernel_apply,
      markovChainLaw_map_prefix_apply_singleton_of_sFinite (Measure.dirac x) κ n w,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : x = w 0 <;> simp [h]
  rw [lintegral_congr hx, lintegral_indicator (measurableSet_singleton _), setLIntegral_const,
    mul_comm]

/-- **The finite path masses of the chain, as prefix laws.** The product formula
`markovChainLaw_map_prefix_apply_singleton`, restated for the prefix laws of the coordinate process;
this is the form consumed by statements about the finite path laws of a process. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_prefixLaw_singleton
    [MeasurableSingletonClass α]
    (n : ℕ) (w : Fin (n + 1) → α) :
    prefixLaw (markovChainLaw ν κ) (fun i x => x i) (n + 1) {w}
      = ν {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ} := by
  rw [prefixLaw_def, blockLaw_def]
  exact markovChainLaw_map_prefix_apply_singleton ν κ n w

/-- Measures with equal pushforwards along `h` also have equal pushforwards along `g ∘ h`. -/
private theorem map_comp_eq_of_map_eq {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {μ μ' : Measure β} {g : γ → δ} {h : β → γ} (hg : Measurable g)
    (hh : Measurable h) (heq : μ.map h = μ'.map h) : μ.map (g ∘ h) = μ'.map (g ∘ h) := by
  rw [← Measure.map_map hg hh, ← Measure.map_map hg hh, heq]

/-- **Uniqueness of the path law.** For a finite initial measure `ν`, a measure on path space whose
time-zero marginal is `ν` and whose prefix laws satisfy the Markov recursion of
`markovChainLaw_map_prefix_succ_eq_compProd` is the path law `markovChainLaw ν κ`. -/
theorem _root_.MeasureTheory.Measure.eq_markovChainLaw [IsFiniteMeasure ν]
    {μ : Measure (ℕ → α)}
    (h₀ : μ.map (fun x => x 0) = ν)
    (hstep : ∀ n, μ.map (fun x => ((fun i : Fin (n + 1) => x i.val), x (n + 1)))
      = (μ.map fun x (i : Fin (n + 1)) => x i.val) ⊗ₘ
        κ.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) :
    μ = markovChainLaw ν κ := by
  -- The laws of the prefixes `(X 0, …, X n)` agree, by induction on `n`.
  have hpre : ∀ n : ℕ, μ.map (fun x (i : Fin (n + 1)) => x i.val)
      = (markovChainLaw ν κ).map (fun x (i : Fin (n + 1)) => x i.val) := by
    intro n
    induction n with
    | zero =>
      have hc : (fun (x : ℕ → α) (i : Fin 1) => x i.val)
          = (fun (a : α) (_ : Fin 1) => a) ∘ (fun x : ℕ → α => x 0) := by
        funext x i
        simp [Fin.fin_one_eq_zero i]
      rw [hc]
      exact map_comp_eq_of_map_eq (by fun_prop) (by fun_prop)
        (h₀.trans (markovChainLaw_map_eval_zero ν κ).symm)
    | succ n ih =>
      have hX (ρ : Measure (ℕ → α)) (k : ℕ) : AEMeasurable (fun x : ℕ → α => x k) ρ :=
        (measurable_pi_apply k).aemeasurable
      rw [← map_finSnoc_map_prefix_eval μ (hX μ), ← map_finSnoc_map_prefix_eval _ (hX _), hstep,
        ih, markovChainLaw_map_prefix_succ_eq_compProd]
  -- Every prefix law is a pushforward of one of these, so finite-marginal uniqueness applies.
  refine (measure_eq_of_prefixProj_map_eq fun n => ?_).symm
  have hc : prefixProj α n = (fun (w : Fin (n + 1) → α) (i : Fin n) => w i.castSucc) ∘
      (fun x (i : Fin (n + 1)) => x i.val) := by
    funext x i
    simp
  rw [hc]
  exact map_comp_eq_of_map_eq (by fun_prop) (by fun_prop) (hpre n).symm

/-- Started at `a`, the Markov chain with deterministic transition kernel `deterministic f hf` is
the point mass on the orbit `n ↦ f^[n] a`. -/
@[simp]
theorem markovChainLaw_dirac_deterministic {f : α → α} (hf : Measurable f) (a : α) :
    markovChainLaw (Measure.dirac a) (Kernel.deterministic f hf) =
      Measure.dirac (fun n => f^[n] a) := by
  symm
  refine Measure.eq_markovChainLaw (Measure.dirac a) (Kernel.deterministic f hf) ?_ fun n => ?_
  · simp [Measure.map_dirac' (measurable_pi_apply 0)]
  · have hcomap : (Kernel.deterministic f hf).comap
        (fun w : Fin (n + 1) → α => w (Fin.last n)) (measurable_pi_apply (Fin.last n)) =
        Kernel.deterministic (fun w : Fin (n + 1) → α => f (w (Fin.last n)))
          (hf.comp (measurable_pi_apply (Fin.last n))) := by
      ext1 w
      simp [Kernel.comap_apply, Kernel.deterministic_apply]
    have hpre : Measurable fun x : ℕ → α => fun i : Fin (n + 1) => x i.val := by fun_prop
    have hpair : Measurable fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), x (n + 1)) :=
      by fun_prop
    have hstep_m : Measurable fun u : Fin (n + 1) → α => (u, f (u (Fin.last n))) := by fun_prop
    rw [hcomap, Measure.compProd_deterministic, Measure.map_dirac' hpair, Measure.map_dirac' hpre,
      Measure.map_dirac' hstep_m, Fin.val_last, Function.iterate_succ_apply']

variable {κ} in
/-- Started at an absorbing state, the chain stays there: if one step of `κ` keeps the state `a`
fixed, the path law from `a` is the point mass at the constant path. -/
@[simp]
theorem markovChainLaw_dirac_of_apply_eq_dirac {a : α}
    (ha : κ a = Measure.dirac a) :
    markovChainLaw (Measure.dirac a) κ = Measure.dirac (fun _ => a) := by
  symm
  refine Measure.eq_markovChainLaw (Measure.dirac a) κ
    (Measure.map_dirac' (measurable_pi_apply 0) _) fun n => ?_
  rw [Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop)]
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
    Kernel.comap_apply, ha, Measure.dirac_apply' _ (measurable_prodMk_left hs),
    Measure.dirac_apply' _ hs]
  -- The constant `1` composed with `Prod.mk` is `1` by definition (`Pi.one_comp`).
  exact (Set.indicator_comp_right _ (g := 1)).symm

/-- The path-law kernel of `deterministic f hf` is the deterministic kernel sending each starting
state `a` to its orbit `n ↦ f^[n] a`. -/
@[simp]
theorem _root_.ProbabilityTheory.Kernel.markovChainKernel_deterministic
    {f : α → α} (hf : Measurable f) :
    (Kernel.deterministic f hf).markovChainKernel =
      Kernel.deterministic (fun a n => f^[n] a) (measurable_pi_iff.2 fun n => hf.iterate n) := by
  ext1 a
  rw [Kernel.markovChainKernel_apply, markovChainLaw_dirac_deterministic,
    Kernel.deterministic_apply]

/-- For every initial measure `ν`, the Markov chain with deterministic transition kernel
`deterministic f hf` is the pushforward of `ν` along the orbit map `a ↦ (n ↦ f^[n] a)`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_deterministic (ν : Measure α) {f : α → α}
    (hf : Measurable f) :
    markovChainLaw ν (Kernel.deterministic f hf) = ν.map (fun a n => f^[n] a) := by
  rw [Measure.markovChainLaw_eq_comp, Kernel.markovChainKernel_deterministic,
    Measure.deterministic_comp_eq_map]

section Process

/-! ### Processes with the law of a Markov chain

A process `X : ℕ → Ω → α` on an arbitrary measure space is a Markov chain with initial law `ν` and
transition kernel `κ` when its path `ω ↦ (X n ω)ₙ` has law `markovChainLaw ν κ`, in the sense of
`ProbabilityTheory.HasLaw`. The results below characterize this property through the finite
prefixes of the process, so that it can be checked without a canonical sample space, and transfer
the facts proved above for the coordinate process to `X`. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α}

/-- **Recursive characterization of the law of a Markov chain.** For a finite initial measure `ν`,
the path of a coordinatewise a.e. measurable process `X` has law `markovChainLaw ν κ` exactly when
`X 0` has law `ν` and, for every `n`, the joint law of the prefix `(X 0, …, X n)` and of the next
state `X (n + 1)` is the prefix law extended by one `κ`-step out of the last coordinate. -/
theorem hasLaw_markovChainLaw_iff [IsFiniteMeasure ν] (hX : ∀ n, AEMeasurable (X n) μ) :
    HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ ↔
      μ.map (X 0) = ν ∧ ∀ n, μ.map (fun ω => ((fun i : Fin (n + 1) => X i ω), X (n + 1) ω))
        = prefixLaw μ X (n + 1) ⊗ₘ
          κ.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
  have hY : AEMeasurable (fun ω n => X n ω) μ := AEMeasurable.of_eval hX
  -- Both conditions on `μ` are conditions on the path law of `X`, read off along measurable maps.
  -- `prefixProj α n` is by definition `fun x i => x i.1`, the prefix map of `eq_markovChainLaw`.
  have hpre : ∀ n, prefixLaw μ X n = (pathLaw μ X).map fun x (i : Fin n) => x i.val := fun n =>
    (map_prefixProj_pathLaw μ hY n).symm
  have h₀ : μ.map (X 0) = (pathLaw μ X).map fun x => x 0 := by
    rw [pathLaw_def, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable hY,
      Function.comp_def]
  have hstep : ∀ n, μ.map (fun ω => ((fun i : Fin (n + 1) => X i ω), X (n + 1) ω))
      = (pathLaw μ X).map fun x => ((fun i : Fin (n + 1) => x i.val), x (n + 1)) := fun n => by
    rw [pathLaw_def, AEMeasurable.map_map_of_aemeasurable
      (g := fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), x (n + 1))) (by fun_prop) hY,
      Function.comp_def]
  simp only [h₀, hstep, hpre]
  refine ⟨fun h => ?_, fun h => ⟨hY, Measure.eq_markovChainLaw ν κ h.1 h.2⟩⟩
  rw [pathLaw_def, h.map_eq]
  exact ⟨markovChainLaw_map_eval_zero ν κ, markovChainLaw_map_prefix_succ_eq_compProd ν κ⟩

omit [IsMarkovKernel κ] in
/-- The joint law of a prefix `(X 0, …, X n)` of a process and one further `κ`-step from its last
coordinate, evaluated on a rectangle `A ×ˢ C`: it is the integral of `κ (X n) C` over the event
`{(X 0, …, X n) ∈ A}`. -/
theorem prefixLaw_compProd_apply_prod [SFinite μ] [IsSFiniteKernel κ] (hX : ∀ n, Measurable (X n))
    (n : ℕ) {A : Set (Fin (n + 1) → α)} (hA : MeasurableSet A) {C : Set α} (hC : MeasurableSet C) :
    (prefixLaw μ X (n + 1) ⊗ₘ κ.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
        (measurable_pi_apply (Fin.last n))) (A ×ˢ C) =
      ∫⁻ ω in (fun ω (i : Fin (n + 1)) => X i ω) ⁻¹' A, κ (X n ω) C ∂μ := by
  have hpre : Measurable fun ω (i : Fin (n + 1)) => X i ω := measurable_pi_iff.2 fun i => hX i
  have : SFinite (prefixLaw μ X (n + 1)) := by
    rw [prefixLaw_def, blockLaw_def]
    infer_instance
  rw [Measure.compProd_apply_prod hA hC, prefixLaw_def, blockLaw_def]
  simp only [Kernel.comap_apply]
  rw [setLIntegral_map (f := fun w : Fin (n + 1) → α => κ (w (Fin.last n)) C) hA
    ((κ.measurable_coe hC).comp (measurable_pi_apply _)) hpre]
  simp

/-- **Product-formula characterization of the law of a Markov chain.** On a countable state space
with measurable singletons, the path of a coordinatewise a.e. measurable process `X` has law
`markovChainLaw ν κ` exactly when each finite path `w` has mass

```text
μ (X 0 = w 0, …, X n = w n) = ν {w 0} * ∏ i, κ (w i) {w (i + 1)}.
```

The masses are stated through `prefixLaw`; `prefixLaw_singleton_eq_measure` rewrites them as the
measures of the events `{ω | ∀ i, X i ω = w i}`. -/
theorem hasLaw_markovChainLaw_iff_prefixLaw_singleton [IsFiniteMeasure ν] [Countable α]
    [MeasurableSingletonClass α] (hX : ∀ n, AEMeasurable (X n) μ) :
    HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ ↔
      ∀ (n : ℕ) (w : Fin (n + 1) → α),
        prefixLaw μ X (n + 1) {w} = ν {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ} := by
  have hchain : ∀ n, prefixLaw (markovChainLaw ν κ) (fun i x => x i) n
      = (markovChainLaw ν κ).map (prefixProj α n) := fun n => by
    rw [← map_prefixProj_pathLaw (X := fun i (x : ℕ → α) => x i) _ measurable_id.aemeasurable,
      pathLaw_coord]
  refine ⟨fun h n w => ?_, fun h => ⟨AEMeasurable.of_eval hX, ?_⟩⟩
  · rw [← map_prefixProj_pathLaw μ h.aemeasurable, pathLaw_def, h.map_eq, ← hchain]
    exact Measure.markovChainLaw_prefixLaw_singleton ν κ n w
  -- The prefix laws of length `n + 1` of `X` and of the chain agree on singletons, hence agree.
  have hsucc : ∀ n,
      prefixLaw μ X (n + 1) = prefixLaw (markovChainLaw ν κ) (fun i x => x i) (n + 1) :=
    fun n => Measure.ext_of_singleton fun w => by
      rw [h n w, Measure.markovChainLaw_prefixLaw_singleton]
  refine (measure_eq_of_prefixProj_map_eq fun n => ?_).symm
  have hcoord : ∀ i : Fin (n + 1), AEMeasurable (fun x : ℕ → α => x i.val) (markovChainLaw ν κ) :=
    fun i => (measurable_pi_apply _).aemeasurable
  -- Both sides are length-`n` prefix laws, which are truncations of the length-`n + 1` ones.
  rw [← hchain, ← pathLaw_def, map_prefixProj_pathLaw μ (AEMeasurable.of_eval hX)]
  calc prefixLaw (markovChainLaw ν κ) (fun i x => x i) n
      = (prefixLaw (markovChainLaw ν κ) (fun i x => x i) (n + 1)).map
          fun x i => x (Fin.castLE (Nat.le_succ n) i) :=
        (map_prefixLaw_castLE _ (Nat.le_succ n) hcoord).symm
    _ = (prefixLaw μ X (n + 1)).map fun x i => x (Fin.castLE (Nat.le_succ n) i) := by
        rw [hsucc]
    _ = prefixLaw μ X n := map_prefixLaw_castLE μ (Nat.le_succ n) fun i => hX i.val

/-- **The time-`n` law of a Markov chain.** If the path of `X` has law `markovChainLaw ν κ`, then
`X n` has law `(κ ^ n) ∘ₘ ν`. -/
theorem _root_.ProbabilityTheory.HasLaw.eval_markovChainLaw
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) (n : ℕ) :
    HasLaw (X n) ((κ ^ n : Kernel α α) ∘ₘ ν) μ := by
  rw [← Measure.markovChainLaw_map_eval]
  exact (hasLaw_map (measurable_pi_apply n).aemeasurable).comp h

end Process

end Probability

end TauCeti

end

end
