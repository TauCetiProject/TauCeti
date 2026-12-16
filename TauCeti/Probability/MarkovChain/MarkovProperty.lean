/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.ProcessShift
public import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# The Markov property of a homogeneous chain at a fixed time

Let `X` be the coordinate process on path space `ℕ → α` under the path law
`markovChainLaw ν κ`, and write `ℙₓ = markovChainLaw (dirac x) κ` for the law of the chain started
at `x`. The *Markov property at time `n`* says that, conditionally on the history `X 0, …, X n`,
the future path `(X (n + k))ₖ = (shift α)^[n] X` is a chain with law `ℙ_{X n}`.

This file proves it in the following forms.

* As a joint law (`MeasureTheory.Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd`),
  for an s-finite initial measure: the pair formed by the prefix `(X 0, …, X n)` and the future
  path has law `prefixLaw ⊗ₘ (u ↦ ℙ_{u n})`. This is the strongest form, and the one transported
  to processes on arbitrary probability spaces
  (`ProbabilityTheory.HasLaw.prefix_processShift_markovChainLaw`).
* As an identity of measures of events, for an arbitrary initial measure: for an event `A` of the
  history up to time `n`, `ℙ(A ∩ {(shift α)^[n] X ∈ B}) = ∫_A ℙ_{X n}(B)`
  (`MeasureTheory.Measure.markovChainLaw_inter_preimage_shift_iterate`). For a cylinder it reads
  `ℙ(X 0 = w 0, …, X n = w n, (shift α)^[n] X ∈ B) = ℙ(X 0 = w 0, …, X n = w n) ℙ_{w n}(B)`
  (`MeasureTheory.Measure.markovChainLaw_setOf_forall_eq_inter_preimage_shift_iterate`).
* As an identity of conditional expectations with respect to the natural filtration
  `MeasureTheory.Filtration.piLE` of path space: for an integrable test function `f`,
  `𝔼[f ∘ (shift α)^[n] | X 0, …, X n] = ∫ f dℙ_{X n}` almost surely
  (`MeasureTheory.Measure.condExp_shift_iterate_markovChainLaw`), and for an event `B` of path
  space, `ℙ[(shift α)^[n] X ∈ B | X 0, …, X n] = ℙ_{X n}(B)` almost surely
  (`MeasureTheory.Measure.condExp_indicator_shift_iterate_markovChainLaw`). For a measurable
  function `F` of two consecutive states with `F (X j) (X (j + 1))` integrable,
  `𝔼[F (X j) (X (j + 1)) | X 0, …, X j] = ∫ F (X j) y dκ (X j) y` almost surely
  (`MeasureTheory.Measure.condExp_comp_eval_eval_succ_markovChainLaw`); in integral form,
  `E[H (X 0, …, X n) K (X n, X (n + 1))] = E[H (X 0, …, X n) ∫ K (X n, y) dκ (X n) y]`
  (`MeasureTheory.Measure.integral_mul_comp_eval_succ_markovChainLaw`).
* Without conditioning, the future path is again a chain, started from the time-`n` law:
  `(markovChainLaw ν κ).map (shift α)^[n] = markovChainLaw ((κ ^ n) ∘ₘ ν) κ`
  (`MeasureTheory.Measure.markovChainLaw_map_shift_iterate`); from a state `x`, the probability
  that the future path lies in a set `E` is `∫ ℙ_y(E) d(κ ^ n) x`
  (`TauCeti.Probability.markovChainLaw_dirac_preimage_shift_iterate`; the law of that future path
  is `TauCeti.Probability.markovChainLaw_dirac_map_shift_iterate`). On an event
  `{(X 0, …, X n) ∈ A}` of the history, the future path has the law of the chain started from
  the law of `X n` restricted to that event
  (`MeasureTheory.Measure.markovChainLaw_restrict_map_shift_iterate`).
* `k` steps ahead, for an s-finite initial measure: the joint law of the prefix `(X 0, …, X n)` and
  of the state `X (n + k)` is the prefix law extended by the kernel power `κ ^ k` out of the last
  coordinate (`MeasureTheory.Measure.markovChainLaw_map_prefix_eval_add_eq_compProd`). As an
  identity of measures of events, for an arbitrary initial measure and an event `B` of the history
  up to time `n`, `ℙ(B ∩ {X (n + k) ∈ C}) = ∫_B (κ ^ k) (X n) C`
  (`MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_add`; take `k = 1` for one step).
* As a consequence, a measurable function `f` of a chain whose transition laws depend on the
  current state only through its value under `f` is again a chain
  (`ProbabilityTheory.Kernel.markovChainLaw_dirac_map_comp`,
  `ProbabilityTheory.Kernel.markovChainKernel_map_comp`,
  `MeasureTheory.Measure.markovChainLaw_map_comp`).

For a finite initial measure, the proof restricts the path law to an event of the history and
identifies the law of the future path on it by the uniqueness theorem
`MeasureTheory.Measure.eq_markovChainLaw`: the prefix recursion of the future follows from the
one-step Markov property `markovChainLaw_map_prefix_succ_eq_compProd` at the later times `n + m`.
The event identities for an arbitrary initial measure follow by integrating over the starting state.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.1.2.
* Olav Kallenberg, *Foundations of Modern Probability*, 2nd edition, Springer, 2002, Proposition
  8.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]

/-- The future path on an event of the history, for a finite initial measure. -/
private theorem markovChainLaw_restrict_map_shift_iterate_of_isFiniteMeasure [IsFiniteMeasure ν]
    (n : ℕ) {A : Set (Fin (n + 1) → α)} (hA : MeasurableSet A) :
    ((markovChainLaw ν κ).restrict ((fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A)).map
        (shift α)^[n] =
      markovChainLaw (((markovChainLaw ν κ).restrict
        ((fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A)).map fun x => x n) κ := by
  set P := markovChainLaw ν κ
  set H := (fun (x : ℕ → α) (i : Fin (n + 1)) => x i.val) ⁻¹' A
  refine Measure.eq_markovChainLaw _ κ ?_ fun m => ?_
  · rw [Measure.map_map (measurable_pi_apply 0) (measurable_shift_iterate n)]
    simp [Function.comp_def]
  -- The prefix recursion of the future path at step `m` is the Markov property of the chain at
  -- time `n + m`, restricted to the event `H` and read off the coordinates `n, …, n + m`.
  let π : (Fin (n + m + 1) → α) → (Fin (n + 1) → α) := fun w i => w (Fin.castLE (by omega) i)
  let ρ : (Fin (n + m + 1) → α) → (Fin (m + 1) → α) := fun w i => w ⟨i + n, by omega⟩
  have hρ : Measurable ρ := by fun_prop
  have hπA : MeasurableSet (π ⁻¹' A) := hA.preimage (by fun_prop)
  have hpre : Measurable fun x : ℕ → α => fun i : Fin (n + m + 1) => x i.val := by fun_prop
  have hpair : Measurable fun x : ℕ → α => ((fun i : Fin (n + m + 1) => x i.val), x (n + m + 1)) :=
    by fun_prop
  have hH : H = (fun x : ℕ → α => fun i : Fin (n + m + 1) => x i.val) ⁻¹' (π ⁻¹' A) := by
    ext x; simp [H, π]
  have hκ : κ.comap (fun w : Fin (n + m + 1) → α => w (Fin.last (n + m)))
        (measurable_pi_apply _) =
      (κ.comap (fun v : Fin (m + 1) → α => v (Fin.last m)) (measurable_pi_apply _)).comap ρ hρ := by
    ext1 w
    simp only [Kernel.comap_apply, ρ]
    congr 2
    ext
    simp [Nat.add_comm]
  have hL : (P.restrict H).map (fun x => ((fun i : Fin (m + 1) => (shift α)^[n] x i.val),
        (shift α)^[n] x (m + 1))) =
      ((P.map fun x => ((fun i : Fin (n + m + 1) => x i.val), x (n + m + 1))).restrict
        ((π ⁻¹' A) ×ˢ Set.univ)).map (Prod.map ρ id) := by
    rw [Measure.restrict_map hpair (hπA.prod .univ), Measure.map_map (by fun_prop) hpair]
    have hfib : (fun x : ℕ → α => ((fun i : Fin (n + m + 1) => x i.val), x (n + m + 1))) ⁻¹'
        ((π ⁻¹' A) ×ˢ Set.univ) = H := by
      rw [hH]; ext x; simp
    rw [hfib]
    congr 1
    funext x
    simp only [Function.comp_apply, Prod.map_apply, id_eq, shift_iterate_apply, ρ]
    congr 2
    omega
  have hR : (P.restrict H).map (fun x (i : Fin (m + 1)) => (shift α)^[n] x i.val) =
      ((P.map fun x (i : Fin (n + m + 1)) => x i.val).restrict (π ⁻¹' A)).map ρ := by
    rw [Measure.restrict_map hpre hπA, Measure.map_map hρ hpre, ← hH]
    congr 1
    funext x i
    simp [ρ]
  rw [Measure.map_map (by fun_prop) (measurable_shift_iterate n),
    Measure.map_map (by fun_prop) (measurable_shift_iterate n)]
  simp only [Function.comp_def]
  rw [hL, hR, markovChainLaw_map_prefix_succ_eq_compProd, ← Measure.compProd_restrict_left _ _ hπA,
    hκ, Measure.map_prodMap_compProd_comap]

/-- The Markov property at time `n` for events, for a finite initial measure. -/
private theorem markovChainLaw_inter_preimage_shift_iterate_of_isFiniteMeasure [IsFiniteMeasure ν]
    (n : ℕ) {A : Set (Fin (n + 1) → α)} (hA : MeasurableSet A) {B : Set (ℕ → α)}
    (hB : MeasurableSet B) :
    markovChainLaw ν κ ((fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A ∩ (shift α)^[n] ⁻¹' B) =
      ∫⁻ x in (fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A, κ.markovChainKernel (x n) B
        ∂markovChainLaw ν κ := by
  set P := markovChainLaw ν κ
  set H := (fun (x : ℕ → α) (i : Fin (n + 1)) => x i.val) ⁻¹' A
  calc P (H ∩ (shift α)^[n] ⁻¹' B)
      = ((P.restrict H).map (shift α)^[n]) B := by
        rw [Measure.map_apply (measurable_shift_iterate n) hB,
          Measure.restrict_apply (hB.preimage (measurable_shift_iterate n)), Set.inter_comm]
    _ = markovChainLaw ((P.restrict H).map fun x => x n) κ B := by
        rw [markovChainLaw_restrict_map_shift_iterate_of_isFiniteMeasure ν κ n hA]
    _ = ∫⁻ a, κ.markovChainKernel a B ∂(P.restrict H).map fun x => x n := by
        rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hB (Kernel.aemeasurable _)]
    _ = ∫⁻ x in H, κ.markovChainKernel (x n) B ∂P :=
        lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply n)

/-- **The Markov property at time `n`, for events.** For an event `A` of the history `X 0, …, X n`
and a measurable set `B` of paths, the probability that `A` occurs and that the future path
`(X (n + k))ₖ` lies in `B` is `∫_A ℙ_{X n}(B)`. This holds for every initial measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_inter_preimage_shift_iterate (n : ℕ)
    {A : Set (ℕ → α)} (hA : MeasurableSet[Filtration.piLE n] A) {B : Set (ℕ → α)}
    (hB : MeasurableSet B) :
    markovChainLaw ν κ (A ∩ (shift α)^[n] ⁻¹' B) =
      ∫⁻ x in A, κ.markovChainKernel (x n) B ∂markovChainLaw ν κ := by
  have hA' : MeasurableSet A := Filtration.piLE.le n _ hA
  have hf : Measurable (A.indicator fun x => κ.markovChainKernel (x n) B) :=
    ((κ.markovChainKernel.measurable_coe hB).comp (measurable_pi_apply n)).indicator hA'
  -- both sides are integrals against `ν` of their values for the chains started at fixed states
  rw [← lintegral_indicator hA', Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (hA'.inter (measurable_shift_iterate n hB)) (Kernel.aemeasurable _),
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_indicator hA', Kernel.markovChainKernel_apply]
  rw [Filtration.piLE_eq_comap_prefix] at hA
  obtain ⟨A, hA, rfl⟩ := hA
  exact markovChainLaw_inter_preimage_shift_iterate_of_isFiniteMeasure _ κ n hA hB

/-- **The future path on an event of the history.** Restricted to an event `{(X 0, …, X n) ∈ A}`,
the law of the future path `(shift α)^[n] X` is the path law of the chain whose initial measure is
the law of `X n` restricted to the same event. This holds for every initial measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_restrict_map_shift_iterate
    (n : ℕ) {A : Set (Fin (n + 1) → α)} (hA : MeasurableSet A) :
    ((markovChainLaw ν κ).restrict ((fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A)).map
        (shift α)^[n] =
      markovChainLaw (((markovChainLaw ν κ).restrict
        ((fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A)).map fun x => x n) κ := by
  have hH : MeasurableSet[Filtration.piLE n]
      ((fun (x : ℕ → α) (i : Fin (n + 1)) => x i.val) ⁻¹' A) := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨A, hA, rfl⟩
  ext B hB
  rw [Measure.map_apply (measurable_shift_iterate n) hB,
    Measure.restrict_apply (hB.preimage (measurable_shift_iterate n)), Set.inter_comm,
    Measure.markovChainLaw_inter_preimage_shift_iterate ν κ n hH hB,
    Measure.markovChainLaw_eq_comp (((markovChainLaw ν κ).restrict _).map _),
    Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply n)]

/-- **The future path is a chain started from the time-`n` law.** The path
`(X (n + k))ₖ` seen from time `n` has law `markovChainLaw ((κ ^ n) ∘ₘ ν) κ`. This holds for every
initial measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_shift_iterate (n : ℕ) :
    (markovChainLaw ν κ).map (shift α)^[n] = markovChainLaw ((κ ^ n : Kernel α α) ∘ₘ ν) κ := by
  simpa [Measure.markovChainLaw_map_eval] using
    Measure.markovChainLaw_restrict_map_shift_iterate ν κ n MeasurableSet.univ

/-- **The future path from a state, as a law.** For the chain started at `x`, the path seen from
time `n` has the law of the chain started at the time-`n` state, mixed over the `n`-step transition
law from `x`. -/
theorem markovChainLaw_dirac_map_shift_iterate (n : ℕ) (x : α) :
    (markovChainLaw (Measure.dirac x) κ).map (shift α)^[n] =
      κ.markovChainKernel ∘ₘ (κ ^ n) x := by
  rw [Measure.markovChainLaw_map_shift_iterate, Measure.dirac_bind (Kernel.measurable _),
    Measure.markovChainLaw_eq_comp]

/-- **The future path from a state, for integrals.** For the chain started at `x` and a measurable
`f : (ℕ → α) → ℝ≥0∞`, the mean of `f` of the path seen from time `n` is the mean of `f` for the
chain started at the time-`n` state, averaged over the `n`-step transition law from `x`. -/
theorem lintegral_markovChainLaw_dirac_comp_shift_iterate (n : ℕ) {f : (ℕ → α) → ℝ≥0∞}
    (hf : Measurable f) (x : α) :
    ∫⁻ ω, f ((shift α)^[n] ω) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, ∫⁻ ω, f ω ∂markovChainLaw (Measure.dirac y) κ ∂(κ ^ n) x := by
  rw [← lintegral_map hf (measurable_shift_iterate n), markovChainLaw_dirac_map_shift_iterate,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  simp only [Kernel.markovChainKernel_apply]

/-- **The future path from a state.** For the chain started at `x`, the probability that the path
seen from time `n` lies in a measurable set `E` of paths is the probability of `E` for the chain
started at the time-`n` state, averaged over the `n`-step transition law from `x`. -/
theorem markovChainLaw_dirac_preimage_shift_iterate (n : ℕ) {E : Set (ℕ → α)}
    (hE : MeasurableSet E) (x : α) :
    markovChainLaw (Measure.dirac x) κ ((shift α)^[n] ⁻¹' E) =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ E ∂(κ ^ n) x := by
  rw [← Measure.map_apply (measurable_shift_iterate n) hE,
    markovChainLaw_dirac_map_shift_iterate, Measure.bind_apply hE (Kernel.aemeasurable _)]
  simp only [Kernel.markovChainKernel_apply]

/-- The Markov property at time `n`, as a joint law, for a finite initial measure. -/
private theorem markovChainLaw_map_prefix_shift_iterate_of_isFiniteMeasure
    [IsFiniteMeasure ν] (n : ℕ) :
    (markovChainLaw ν κ).map (fun x => ((fun i : Fin (n + 1) => x i.val), (shift α)^[n] x)) =
      ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val) ⊗ₘ
        κ.markovChainKernel.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
          (measurable_pi_apply _) := by
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hpre : Measurable fun x : ℕ → α => fun i : Fin (n + 1) => x i.val := by fun_prop
  rw [Measure.map_apply (hpre.prodMk (measurable_shift_iterate n)) (hA.prod hB),
    Set.mk_preimage_prod,
    markovChainLaw_inter_preimage_shift_iterate_of_isFiniteMeasure ν κ n hA hB,
    Measure.compProd_apply_prod hA hB, setLIntegral_map hA (Kernel.measurable_coe _ hB) hpre]
  simp [Kernel.comap_apply]

/-- **The Markov property at time `n`, as a joint law.** Under `markovChainLaw ν κ`, the prefix
`(X 0, …, X n)` and the future path `(X (n + k))ₖ` have joint law the prefix law composed with the
kernel `u ↦ ℙ_{u n}` sending a prefix to the law of the chain started at its last state. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
    [SFinite ν] (n : ℕ) :
    (markovChainLaw ν κ).map (fun x => ((fun i : Fin (n + 1) => x i.val), (shift α)^[n] x)) =
      ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val) ⊗ₘ
        κ.markovChainKernel.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
          (measurable_pi_apply _) := by
  have hpre : Measurable fun x : ℕ → α => fun i : Fin (n + 1) => x i.val := by fun_prop
  -- Split `ν` into finite pieces, on each of which the finite-measure form applies.
  rw [← sum_sfiniteSeq ν, Measure.markovChainLaw_sum,
    Measure.map_sum (hpre.prodMk (measurable_shift_iterate n)).aemeasurable,
    Measure.map_sum hpre.aemeasurable, Measure.compProd_sum_left]
  exact congrArg Measure.sum
    (funext fun i => markovChainLaw_map_prefix_shift_iterate_of_isFiniteMeasure _ κ n)

/-- **The Markov property at time `n`, for a cylinder.** The mass of the paths that follow
`w 0, …, w n` and then continue in a measurable set `B` of paths is the mass of the cylinder of
`w` times the probability `ℙ_{w n}(B)` for the chain started at `w n`. This holds for every
initial measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_setOf_forall_eq_inter_preimage_shift_iterate
    (n : ℕ) (w : Fin (n + 1) → α) (hw : MeasurableSet ({w} : Set (Fin (n + 1) → α)))
    {B : Set (ℕ → α)} (hB : MeasurableSet B) :
    markovChainLaw ν κ ({x | ∀ i : Fin (n + 1), x i = w i} ∩ (shift α)^[n] ⁻¹' B) =
      markovChainLaw ν κ {x | ∀ i : Fin (n + 1), x i = w i} *
        markovChainLaw (Measure.dirac (w (Fin.last n))) κ B := by
  have hC : MeasurableSet[Filtration.piLE n] {x : ℕ → α | ∀ i : Fin (n + 1), x i = w i} := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨{w}, hw, by ext x; simp [funext_iff]⟩
  -- on the cylinder the integrand is the constant `ℙ_{w n}(B)`
  rw [Measure.markovChainLaw_inter_preimage_shift_iterate ν κ n hC hB,
    setLIntegral_congr_fun (g := fun _ => κ.markovChainKernel (w (Fin.last n)) B)
      (Filtration.piLE.le n _ hC) (fun x hx => by rw [← hx (Fin.last n), Fin.val_last]),
    setLIntegral_const, Kernel.markovChainKernel_apply,
    mul_comm (markovChainLaw (Measure.dirac (w (Fin.last n))) κ B)]

/-- **The `k`-step Markov property of the chain.** The joint law of the prefix `(X 0, …, X n)` and
of the state `X (n + k)` is the prefix law extended by the `k`-step kernel `κ ^ k` out of the last
coordinate of the prefix. For `k = 0` the state is the last coordinate itself. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_prefix_eval_add_eq_compProd [SFinite ν]
    (n k : ℕ) :
    (markovChainLaw ν κ).map (fun x => ((fun i : Fin (n + 1) => x i.val), x (n + k))) =
      ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val) ⊗ₘ
        (κ ^ k).comap (fun w : Fin (n + 1) → α => w (Fin.last n)) (measurable_pi_apply _) := by
  have hpre : Measurable fun x : ℕ → α => fun i : Fin (n + 1) => x i.val := by fun_prop
  have hg : (fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), x (n + k))) =
      Prod.map id (fun y : ℕ → α => y k) ∘
        fun x => ((fun i : Fin (n + 1) => x i.val), (shift α)^[n] x) := by
    funext x
    simp [Nat.add_comm n k]
  rw [hg, ← Measure.map_map (measurable_id.prodMap (measurable_pi_apply k))
      (hpre.prodMk (measurable_shift_iterate n)),
    Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd,
    ← Measure.compProd_map (measurable_pi_apply k),
    ← Kernel.comap_map_comm _ _ (measurable_pi_apply k), Kernel.markovChainKernel_map_eval]

/-- **The `k`-step Markov property, for events.** For an event `B` of the history `X 0, …, X n`
and a measurable set `C` of states, `ℙ(B ∩ {X (n + k) ∈ C}) = ∫_B (κ ^ k) (X n) C`. This holds for
every initial measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_add
    (n k : ℕ) {B : Set (ℕ → α)} (hB : MeasurableSet[Filtration.piLE n] B) {C : Set α}
    (hC : MeasurableSet C) :
    markovChainLaw ν κ (B ∩ (fun x => x (n + k)) ⁻¹' C) =
      ∫⁻ x in B, (κ ^ k) (x n) C ∂markovChainLaw ν κ := by
  -- the state at time `n + k` is the state at time `k` of the future path
  have hfut : (fun x : ℕ → α => x (n + k)) ⁻¹' C =
      (shift α)^[n] ⁻¹' ((fun x : ℕ → α => x k) ⁻¹' C) := by
    ext x
    simp [Nat.add_comm n k]
  have hstep (a : α) :
      κ.markovChainKernel a ((fun x : ℕ → α => x k) ⁻¹' C) = (κ ^ k) a C := by
    rw [← Kernel.markovChainKernel_map_eval κ k, Kernel.map_apply' _ (measurable_pi_apply k) _ hC]
  rw [hfut, Measure.markovChainLaw_inter_preimage_shift_iterate ν κ n hB
    (measurable_pi_apply k hC)]
  simp only [hstep]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The Markov property at time `n`, for test functions.** For a finite initial measure and a
function `f` of paths that is integrable for the law `markovChainLaw ((κ ^ n) ∘ₘ ν) κ` of the future
path, the conditional expectation of `f ((shift α)^[n] X)` given the history `X 0, …, X n` is
`∫ f dℙ_{X n}`. -/
theorem _root_.MeasureTheory.Measure.condExp_shift_iterate_markovChainLaw [IsFiniteMeasure ν]
    (n : ℕ) {f : (ℕ → α) → E} (hf : Integrable f (markovChainLaw ((κ ^ n : Kernel α α) ∘ₘ ν) κ)) :
    (markovChainLaw ν κ)[fun x => f ((shift α)^[n] x) | Filtration.piLE n] =ᵐ[markovChainLaw ν κ]
      fun x => ∫ y, f y ∂markovChainLaw (Measure.dirac (x n)) κ := by
  set P := markovChainLaw ν κ
  set K := κ.markovChainKernel.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
    (measurable_pi_apply _)
  have hpre : Measurable fun x : ℕ → α => fun i : Fin (n + 1) => x i.val := by fun_prop
  have hF : Measurable fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), (shift α)^[n] x) :=
    hpre.prodMk (measurable_shift_iterate n)
  have hjoint := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ν κ n
  -- The future path has law `K ∘ₘ (law of the history)`, the second marginal of the joint law.
  have hshift : P.map (shift α)^[n] = markovChainLaw ((κ ^ n : Kernel α α) ∘ₘ ν) κ :=
    Measure.markovChainLaw_map_shift_iterate ν κ n
  have hcomp : K ∘ₘ (P.map fun x (i : Fin (n + 1)) => x i.val) =
      markovChainLaw ((κ ^ n : Kernel α α) ∘ₘ ν) κ := by
    rw [← Measure.snd_compProd, ← hjoint,
      Measure.snd_map_prodMk hpre (measurable_shift_iterate n), hshift]
  have hfP : Integrable (fun x => f ((shift α)^[n] x)) P := by
    rw [← hshift] at hf
    exact (integrable_map_measure hf.1 (measurable_shift_iterate n).aemeasurable).1 hf
  have hfF : Integrable (fun p : (Fin (n + 1) → α) × (ℕ → α) => f p.2)
      ((P.map fun x (i : Fin (n + 1)) => x i.val) ⊗ₘ K) := by
    rw [Measure.integrable_compProd_snd_iff (hcomp ▸ hf.1), hcomp]
    exact hf
  have hg : Integrable (fun u => ∫ y, f y ∂K u) (P.map fun x (i : Fin (n + 1)) => x i.val) :=
    hfF.integral_compProd
  have hgP : Integrable (fun x : ℕ → α => ∫ y, f y ∂K (fun i : Fin (n + 1) => x i.val)) P :=
    (integrable_map_measure hg.1 hpre.aemeasurable).1 hg
  have hKx : ∀ x : ℕ → α,
      K (fun i : Fin (n + 1) => x i.val) = markovChainLaw (Measure.dirac (x n)) κ :=
    fun x => by simp [K, Kernel.comap_apply]
  simp_rw [← hKx]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.le _ n) hfP
    (fun s _ _ => hgP.integrableOn) ?_ ?_).symm <;> rw [Filtration.piLE_eq_comap_prefix]
  · rintro - ⟨A, hA, rfl⟩ -
    have hfib : (fun x => ((fun i : Fin (n + 1) => x i.val), (shift α)^[n] x)) ⁻¹'
        (A ×ˢ Set.univ) = (fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A := by
      ext x; simp
    have hfFm : AEStronglyMeasurable (fun p : (Fin (n + 1) → α) × (ℕ → α) => f p.2)
        (P.map fun x => ((fun i : Fin (n + 1) => x i.val), (shift α)^[n] x)) := by
      rw [hjoint]; exact hfF.1
    rw [← setIntegral_map hA hg.1 hpre.aemeasurable, ← hfib,
      ← setIntegral_map (hA.prod .univ) hfFm hF.aemeasurable, hjoint,
      Measure.setIntegral_compProd hA .univ hfF.integrableOn]
    simp
  · exact hg.1.comp_ae_measurable' hpre.aemeasurable

/-- **The Markov property at time `n`, for events.** For a finite initial measure and a measurable
set `B` of paths, the conditional probability that the future path `(X (n + k))ₖ` lies in `B` given
the history `X 0, …, X n` is `ℙ_{X n}(B)`. -/
theorem _root_.MeasureTheory.Measure.condExp_indicator_shift_iterate_markovChainLaw
    [IsFiniteMeasure ν] (n : ℕ) {B : Set (ℕ → α)} (hB : MeasurableSet B) :
    (markovChainLaw ν κ)[((shift α)^[n] ⁻¹' B).indicator 1 | Filtration.piLE n]
      =ᵐ[markovChainLaw ν κ] fun x => (markovChainLaw (Measure.dirac (x n)) κ).real B := by
  have : IsFiniteMeasure (markovChainLaw ((κ ^ n : Kernel α α) ∘ₘ ν) κ) := by
    rw [← Measure.markovChainLaw_map_shift_iterate]; infer_instance
  have h := Measure.condExp_shift_iterate_markovChainLaw ν κ n
    (f := B.indicator (1 : (ℕ → α) → ℝ)) ((integrable_const (1 : ℝ)).indicator hB)
  simp_rw [integral_indicator_one hB] at h
  exact h

/-- Started at `a`, the first two states of the chain have joint law `(κ a).map (Prod.mk a)`. -/
theorem markovChainLaw_dirac_map_eval_zero_eval_one (a : α) :
    (markovChainLaw (Measure.dirac a) κ).map (fun y => (y 0, y 1)) =
      (κ a).map (Prod.mk a) := by
  rw [markovChainLaw_map_pair_succ, markovChainLaw_map_eval_zero]
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply measurable_prodMk_left (hA.prod hB),
    ← lintegral_indicator hA, lintegral_dirac' a ((κ.measurable_coe hB).indicator hA)]
  by_cases ha : a ∈ A <;> simp [ha, Set.mk_preimage_prod_right]

/-- Started at `a`, the expectation of a function of the first two states of the chain is the
expectation of the function at `a` under the row `κ a`. -/
theorem integral_comp_eval_zero_eval_one_markovChainLaw_dirac (a : α) {F : α → α → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    ∫ y, F (y 0) (y 1) ∂markovChainLaw (Measure.dirac a) κ = ∫ z, F a z ∂κ a := by
  have hpair : Measurable fun y : ℕ → α => (y 0, y 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h := integral_map (μ := markovChainLaw (Measure.dirac a) κ) hpair.aemeasurable
    (f := Function.uncurry F) (by
      rw [markovChainLaw_dirac_map_eval_zero_eval_one]; exact hF.aestronglyMeasurable)
  rw [markovChainLaw_dirac_map_eval_zero_eval_one,
    integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable] at h
  -- Both sides of `h` are the goal's sides with `Function.uncurry F` applied to pairs.
  exact h.symm

/-- **The one-step Markov property for functions of two consecutive states.** For a finite
initial measure and a measurable function `F` of two states with `F (X j) (X (j + 1))`
integrable, the conditional expectation of `F (X j) (X (j + 1))` given the history
`X 0, …, X j` is the expectation of `F (X j)` under the row `κ (X j)`. -/
theorem _root_.MeasureTheory.Measure.condExp_comp_eval_eval_succ_markovChainLaw
    [IsFiniteMeasure ν] (j : ℕ) {F : α → α → ℝ} (hF : Measurable (Function.uncurry F))
    (hFi : Integrable (fun ω => F (ω j) (ω (j + 1))) (markovChainLaw ν κ)) :
    (markovChainLaw ν κ)[fun ω => F (ω j) (ω (j + 1)) | Filtration.piLE j]
      =ᵐ[markovChainLaw ν κ] fun ω => ∫ y, F (ω j) y ∂κ (ω j) := by
  have hm : Measurable fun y : ℕ → α => F (y 0) (y 1) :=
    hF.comp (f := fun y : ℕ → α => (y 0, y 1))
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hcomp : (fun y : ℕ → α => F (y 0) (y 1)) ∘ (shift α)^[j] =
      fun ω => F (ω j) (ω (j + 1)) := by
    funext ω
    simp only [Function.comp_apply, shift_iterate_apply, zero_add, add_comm 1 j]
  have h := Measure.condExp_shift_iterate_markovChainLaw ν κ j (f := fun y => F (y 0) (y 1))
    (by
      rw [← Measure.markovChainLaw_map_shift_iterate,
        integrable_map_measure hm.aestronglyMeasurable (measurable_shift_iterate j).aemeasurable,
        hcomp]
      exact hFi)
  simp only [shift_iterate_apply, zero_add, add_comm 1 j] at h
  exact h.trans (Filter.Eventually.of_forall fun ω =>
    integral_comp_eval_zero_eval_one_markovChainLaw_dirac κ (ω j) hF)

/-- **The one-step Markov property in integral form.** For an s-finite initial measure, a
measurable function `H` of the prefix `(X 0, …, X n)` and a measurable function `K` of two states
with `H (X 0, …, X n) K (X n, X (n + 1))` integrable,
`E[H (X 0, …, X n) K (X n, X (n + 1))] = E[H (X 0, …, X n) ∫ K (X n, y) dκ (X n) y]`. -/
theorem _root_.MeasureTheory.Measure.integral_mul_comp_eval_succ_markovChainLaw
    [SFinite ν] (n : ℕ)
    {H : (Fin (n + 1) → α) → ℝ} {K : α → α → ℝ} (hH : Measurable H)
    (hK : Measurable (Function.uncurry K))
    (hint : Integrable (fun ω => H (fun i => ω i) * K (ω n) (ω (n + 1))) (markovChainLaw ν κ)) :
    ∫ ω, H (fun i => ω i) * K (ω n) (ω (n + 1)) ∂markovChainLaw ν κ =
      ∫ ω, H (fun i => ω i) * ∫ y, K (ω n) y ∂κ (ω n) ∂markovChainLaw ν κ := by
  have hp : Measurable fun ω : ℕ → α => fun i : Fin (n + 1) => ω i := by fun_prop
  have hpair : Measurable fun ω : ℕ → α => ((fun i : Fin (n + 1) => ω i), ω (n + 1)) := by
    fun_prop
  -- The integrand as a function of the prefix and of the next state.
  set G : (Fin (n + 1) → α) × α → ℝ := fun q => H q.1 * K (q.1 (Fin.last n)) q.2
  have hG : Measurable G := (hH.comp measurable_fst).mul
    (hK.comp (f := fun q : (Fin (n + 1) → α) × α => (q.1 (Fin.last n), q.2))
      (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd))
  have hlaw := markovChainLaw_map_prefix_succ_eq_compProd ν κ n
  have hGi : Integrable G ((markovChainLaw ν κ).map
      fun ω : ℕ → α => ((fun i : Fin (n + 1) => ω i), ω (n + 1))) := by
    rw [integrable_map_measure hG.aestronglyMeasurable hpair.aemeasurable]
    simpa only [Function.comp_def, G, Fin.val_last] using hint
  have hL := integral_map (μ := markovChainLaw ν κ) hpair.aemeasurable hG.aestronglyMeasurable
  rw [hlaw] at hGi hL
  rw [Measure.integral_compProd hGi] at hL
  have hR := integral_map (μ := markovChainLaw ν κ) hp.aemeasurable
    (hG.stronglyMeasurable.integral_kernel_prod_right'
      (κ := κ.comap (fun w : Fin (n + 1) → α => w (Fin.last n)) (measurable_pi_apply _))
      ).aestronglyMeasurable
  simpa only [G, Kernel.comap_apply, integral_const_mul, Fin.val_last] using hL.symm.trans hR

section Process

variable {ν κ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → α}

/-- **The Markov property at time `n` for a process with the law of a chain.** If the path of `X`
has law `markovChainLaw ν κ`, then the history `(X 0, …, X n)` and the future path
`processShift X n` have joint law `prefixLaw μ X (n + 1) ⊗ₘ (u ↦ ℙ_{u n})`. -/
theorem _root_.ProbabilityTheory.HasLaw.prefix_processShift_markovChainLaw [SFinite ν]
    (h : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) (n : ℕ) :
    HasLaw (fun ω => ((fun i : Fin (n + 1) => X i ω), processShift X n ω))
      (prefixLaw μ X (n + 1) ⊗ₘ κ.markovChainKernel.comap
        (fun w : Fin (n + 1) → α => w (Fin.last n)) (measurable_pi_apply _)) μ := by
  have hpre : prefixLaw μ X (n + 1) =
      (markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val := by
    rw [← map_prefixProj_pathLaw μ h.aemeasurable, pathLaw_def, h.map_eq]
    -- `prefixProj α (n + 1)` is by definition the prefix map `fun x i => x i.1`.
    rfl
  have hF : (fun ω => ((fun i : Fin (n + 1) => X i ω), processShift X n ω)) =
      (fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), (shift α)^[n] x)) ∘
        fun ω n => X n ω := by
    rw [processShift_eq_shift_iterate]
    -- Both sides are the same function, the right one written as a composite.
    rfl
  rw [hpre, ← Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd, hF]
  exact (hasLaw_map ((by fun_prop : Measurable fun x : ℕ → α => fun i : Fin
      (n + 1) => x i.val).prodMk
    (measurable_shift_iterate n)).aemeasurable).comp h

/-- On an event determined by the history through `n`, the future of a realization has the
chain law started from its time-`n` distribution restricted to that event. -/
theorem _root_.ProbabilityTheory.HasLaw.markovChainLaw_restrict_map_processShift
    (hX : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ) (n : ℕ) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (n + 1)) => X i ω) inferInstance] A) :
    (μ.restrict A).map (processShift X n) =
      markovChainLaw ((μ.restrict A).map (X n)) κ := by
  obtain ⟨B, hB, rfl⟩ := hA
  have hpath : AEMeasurable (fun ω n => X n ω) μ := hX.aemeasurable
  have hcan := Measure.markovChainLaw_restrict_map_shift_iterate ν κ n hB
  rw [← hX.map_eq, Measure.restrict_map_of_aemeasurable hpath (hB.preimage (by fun_prop)),
    AEMeasurable.map_map_of_aemeasurable (measurable_shift_iterate n).aemeasurable
      hpath.restrict,
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable
      hpath.restrict] at hcan
  rw [processShift_eq_shift_iterate]
  simpa only [Set.preimage_preimage, Function.comp_def] using hcan

end Process

end TauCeti.Probability

namespace TauCeti.Probability

variable {S γ : Type*} [MeasurableSpace S] [MeasurableSpace γ]

/-- **A function of a Markov chain started at a state.** If `f` is measurable and
`(η s).map f = κ (f s)` for every state `s`, then the image under `f` of the chain of `η` started
at `x` is the chain of `κ` started at `f x`. -/
theorem _root_.ProbabilityTheory.Kernel.markovChainLaw_dirac_map_comp
    (η : Kernel S S) [IsMarkovKernel η] (κ : Kernel γ γ) [IsMarkovKernel κ] {f : S → γ}
    (hf : Measurable f) (h : ∀ s, (η s).map f = κ (f s)) (x : S) :
    (markovChainLaw (Measure.dirac x) η).map (fun ω n => f (ω n)) =
      markovChainLaw (Measure.dirac (f x)) κ := by
  have hX : ∀ n, Measurable fun ω : ℕ → S => f (ω n) := fun n => hf.comp (measurable_pi_apply n)
  refine ((hasLaw_markovChainLaw_iff (Measure.dirac (f x)) κ
    (X := fun n (ω : ℕ → S) => f (ω n)) fun n => (hX n).aemeasurable).2 ⟨?_, fun n => ?_⟩).map_eq
  · exact (Measure.map_map hf (measurable_pi_apply 0)).symm.trans <| by
      rw [markovChainLaw_map_eval_zero, Measure.map_dirac' hf]
  refine Measure.ext_prod fun {A C} hA hC => ?_
  have hpre : Measurable fun (ω : ℕ → S) (i : Fin (n + 1)) => f (ω i.val) :=
    measurable_pi_iff.2 fun i => hX i
  have hB : MeasurableSet[Filtration.piLE n]
      ((fun (ω : ℕ → S) (i : Fin (n + 1)) => f (ω i.val)) ⁻¹' A) := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨(fun (w : Fin (n + 1) → S) i => f (w i)) ⁻¹' A,
      hA.preimage (measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)), rfl⟩
  rw [prefixLaw_compProd_apply_prod κ hX n hA hC, Measure.map_apply (hpre.prodMk (hX _))
    (hA.prod hC)]
  have hfib : (fun (ω : ℕ → S) => ((fun i : Fin (n + 1) => f (ω i.val)), f (ω (n + 1)))) ⁻¹'
      (A ×ˢ C) = (fun (ω : ℕ → S) (i : Fin (n + 1)) => f (ω i.val)) ⁻¹' A ∩
        (fun ω : ℕ → S => ω (n + 1)) ⁻¹' (f ⁻¹' C) := rfl
  rw [hfib, Measure.markovChainLaw_inter_preimage_eval_add (Measure.dirac x) η n 1 hB (hf hC),
    pow_one]
  refine lintegral_congr fun ω => ?_
  rw [← Measure.map_apply hf hC, h]

/-- **A function of a Markov chain, kernel form.** If `f` is measurable and
`(η s).map f = κ (f s)` for every state `s`, pushing `η.markovChainKernel` forward coordinatewise
along `f` equals pulling `κ.markovChainKernel` back along `f`. -/
theorem _root_.ProbabilityTheory.Kernel.markovChainKernel_map_comp
    (η : Kernel S S) [IsMarkovKernel η] (κ : Kernel γ γ) [IsMarkovKernel κ] {f : S → γ}
    (hf : Measurable f) (h : ∀ s, (η s).map f = κ (f s)) :
    η.markovChainKernel.map (fun ω n => f (ω n)) = κ.markovChainKernel.comap f hf := by
  ext1 s
  rw [Kernel.map_apply _ (by fun_prop), Kernel.comap_apply,
    Kernel.markovChainKernel_apply, Kernel.markovChainKernel_apply]
  exact η.markovChainLaw_dirac_map_comp κ hf h s

/-- **A function of a Markov chain.** If `f` is measurable and the law of `f` under each transition
`η s` is `κ (f s)`, so that the next value of `f` depends on the current state only through
`f s`, then the image under `f` of the chain of `η` started from any initial measure `ν` is the
chain of `κ` started from `ν.map f`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_comp (ν : Measure S)
    (η : Kernel S S) [IsMarkovKernel η] (κ : Kernel γ γ) [IsMarkovKernel κ] {f : S → γ}
    (hf : Measurable f) (h : ∀ s, (η s).map f = κ (f s)) :
    (markovChainLaw ν η).map (fun ω n => f (ω n)) = markovChainLaw (ν.map f) κ := by
  rw [Measure.markovChainLaw_eq_comp, Measure.map_comp _ _ (by fun_prop),
    Kernel.markovChainKernel_map_comp η κ hf h, Measure.markovChainLaw_eq_comp,
    ← Measure.deterministic_comp_eq_map hf, Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]

end TauCeti.Probability
