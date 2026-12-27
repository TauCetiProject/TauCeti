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
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The Markov property of a homogeneous chain at a fixed time

Let `X` be the coordinate process on path space `ℕ → α` under the path law
`markovChainLaw ν κ`, and write `ℙₓ = markovChainLaw (dirac x) κ` for the law of the chain started
at `x`. The *Markov property at time `n`* says that, conditionally on the history `X 0, …, X n`,
the future path `(X (n + k))ₖ = (shift α)^[n] X` is a chain with law `ℙ_{X n}`.

This file proves it in the following forms.

* As a joint law (`MeasureTheory.Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd`):
  the pair formed by the prefix `(X 0, …, X n)` and the future path has law
  `prefixLaw ⊗ₘ (u ↦ ℙ_{u n})`. This is the strongest form, and the one transported to processes
  on arbitrary probability spaces (`ProbabilityTheory.HasLaw.prefix_processShift_markovChainLaw`).
  The prefix can be replaced by any function of it that determines `X n`
  (`MeasureTheory.Measure.markovChainLaw_map_prodMk_shift_iterate_eq_compProd`).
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
  Integrated over an event `{(X (n + k))ₖ ∈ B}` of the future, a function `f` of the history
  satisfies `∫_{(X (n + k))ₖ ∈ B} f = E[ℙ_{X n}(B) • f]`
  (`MeasureTheory.Measure.setIntegral_preimage_shift_iterate_markovChainLaw`).
* Read backwards in time: for an integrable function `f` of the history and a σ-algebra `m`
  between the one of `X n` and the one of the future path, `𝔼[f | m] = 𝔼[f | X n]` almost surely
  (`MeasureTheory.Measure.condExp_markovChainLaw_of_le_comap_shift_iterate`); for an event `A` of
  the history, `ℙ[A | m] = ℙ[A | X n]`
  (`MeasureTheory.Measure.condExp_indicator_markovChainLaw_of_le_comap_shift_iterate`).
* Without conditioning, the future path is again a chain, started from the time-`n` law:
  `(markovChainLaw ν κ).map (shift α)^[n] = markovChainLaw ((κ ^ n) ∘ₘ ν) κ`
  (`MeasureTheory.Measure.markovChainLaw_map_shift_iterate`); from a state `x`, the probability
  that the future path lies in a set `E` is `∫ ℙ_y(E) d(κ ^ n) x`
  (`TauCeti.Probability.markovChainLaw_dirac_preimage_shift_iterate`; the law of that future path
  is `TauCeti.Probability.markovChainLaw_dirac_map_shift_iterate`, and the mean of a function of it
  is `TauCeti.Probability.integral_markovChainLaw_dirac_comp_shift_iterate`). On an event
  `{(X 0, …, X n) ∈ A}` of the history, the future path has the law of the chain started from
  the law of `X n` restricted to that event
  (`MeasureTheory.Measure.markovChainLaw_restrict_map_shift_iterate`).
* `k` steps ahead, for an s-finite initial measure: the joint law of the prefix `(X 0, …, X n)` and
  of the state `X (n + k)` is the prefix law extended by the kernel power `κ ^ k` out of the last
  coordinate (`MeasureTheory.Measure.markovChainLaw_map_prefix_eval_add_eq_compProd`).
  For any initial measure, an event `B` up to time `n` and a measurable set `C` of states,
  `ℙ(B ∩ {X (n + k) ∈ C}) = ∫_B (κ ^ k) (X n) C`
  (`MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_add`; take `k = 1` for one step).
* As a consequence, a measurable function `f` of a chain whose transition laws depend on the
  current state only through its value under `f` is again a chain
  (`ProbabilityTheory.Kernel.markovChainLaw_dirac_map_comp`,
  `ProbabilityTheory.Kernel.markovChainKernel_map_comp`,
  `MeasureTheory.Measure.markovChainLaw_map_comp`).

The proof restricts the path law to an event of the history and identifies the law of the future
path on it by the uniqueness theorem `MeasureTheory.Measure.eq_markovChainLaw`: the prefix
recursion of the future follows from the one-step Markov property
`markovChainLaw_map_prefix_succ_eq_compProd` at the later times `n + m`.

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

/-- **The future path on an event of the history.** Restricted to an event `{(X 0, …, X n) ∈ A}`,
the law of the future path `(shift α)^[n] X` is the path law of the chain whose initial measure is
the law of `X n` restricted to the same event. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_restrict_map_shift_iterate [IsFiniteMeasure ν]
    (n : ℕ) {A : Set (Fin (n + 1) → α)} (hA : MeasurableSet A) :
    ((markovChainLaw ν κ).restrict ((fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A)).map
        (shift α)^[n] =
      markovChainLaw (((markovChainLaw ν κ).restrict
        ((fun x (i : Fin (n + 1)) => x i.val) ⁻¹' A)).map fun x => x n) κ := by
  set P := markovChainLaw ν κ
  set H := (fun (x : ℕ → α) (i : Fin (n + 1)) => x i.val) ⁻¹' A
  refine Measure.eq_markovChainLaw _ κ ?_ fun m => ?_
  · rw [Measure.map_map (measurable_pi_apply 0) (measurable_shift_iterate n)]
    congr 1
    funext x
    simp
  -- The prefix recursion of the future path at step `m` is the Markov property of the chain at
  -- time `n + m`, restricted to the event `H` and read off the coordinates `n, …, n + m`.
  let π : (Fin (n + m + 1) → α) → (Fin (n + 1) → α) := fun w i => w (Fin.castLE (by omega) i)
  let ρ : (Fin (n + m + 1) → α) → (Fin (m + 1) → α) := fun w i => w ⟨i + n, by omega⟩
  have hπ : Measurable π := by fun_prop
  have hρ : Measurable ρ := by fun_prop
  have hπA : MeasurableSet (π ⁻¹' A) := hA.preimage hπ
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

/-- **The future path is a chain started from the time-`n` law.** For a finite initial measure,
the path `(X (n + k))ₖ` seen from time `n` has law `markovChainLaw ((κ ^ n) ∘ₘ ν) κ`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_shift_iterate [IsFiniteMeasure ν]
    (n : ℕ) :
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

/-- **The future path from a state, for Bochner integrals.** For the chain started at `x` and a
function `f` of paths integrable for the law `κ.markovChainKernel ∘ₘ (κ ^ n) x` of the path seen
from time `n`, the mean of `f` of that path is the mean of `f` for the chain started at the
time-`n` state, averaged over the `n`-step transition law from `x`. -/
theorem integral_markovChainLaw_dirac_comp_shift_iterate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (x : α) {f : (ℕ → α) → E}
    (hf : Integrable f (κ.markovChainKernel ∘ₘ (κ ^ n) x)) :
    ∫ ω, f ((shift α)^[n] ω) ∂markovChainLaw (Measure.dirac x) κ =
      ∫ y, ∫ ω, f ω ∂markovChainLaw (Measure.dirac y) κ ∂(κ ^ n) x := by
  rw [← integral_map (measurable_shift_iterate n).aemeasurable
      (by rw [markovChainLaw_dirac_map_shift_iterate]; exact hf.1),
    markovChainLaw_dirac_map_shift_iterate, ← Kernel.comp_apply,
    Kernel.integral_comp (by rwa [Kernel.comp_apply])]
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

/-- **The Markov property at time `n`, for an observation of the history.** Let `W` be a function of
the history `(X 0, …, X n)` that determines the state at time `n`, as `X n = e W`. Under
`markovChainLaw ν κ`, the pair of `W` and the future path `(X (n + k))ₖ` has the law of `W`
composed with the kernel `w ↦ ℙ_{e w}`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_prodMk_shift_iterate_eq_compProd
    [IsFiniteMeasure ν] (n : ℕ) {T : Type*} [MeasurableSpace T] {W : (ℕ → α) → T}
    (hW : Measurable[Filtration.piLE n] W) {e : T → α} (he : Measurable e)
    (heW : ∀ x, e (W x) = x n) :
    (markovChainLaw ν κ).map (fun x => (W x, (shift α)^[n] x)) =
      ((markovChainLaw ν κ).map W) ⊗ₘ κ.markovChainKernel.comap e he := by
  have hW' : Measurable W := hW.mono (Filtration.piLE.le n) le_rfl
  refine Measure.ext_prod fun {A B} hA hB => ?_
  obtain ⟨A', hA', hAA'⟩ := (Filtration.piLE_eq_comap_prefix (α := α) n ▸ hW hA :
    MeasurableSet[MeasurableSpace.comap (fun x (i : Fin (n + 1)) => x i.val) inferInstance]
      (W ⁻¹' A))
  have hfib : (fun x => (W x, (shift α)^[n] x)) ⁻¹' (A ×ˢ B) =
      (shift α)^[n] ⁻¹' B ∩ W ⁻¹' A := by
    ext x; simp [and_comm]
  rw [Measure.map_apply (hW'.prodMk (measurable_shift_iterate n)) (hA.prod hB),
    Measure.compProd_apply_prod hA hB, setLIntegral_map hA (Kernel.measurable_coe _ hB) hW', hfib,
    ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate n)),
    ← Measure.map_apply (measurable_shift_iterate n) hB, ← hAA',
    Measure.markovChainLaw_restrict_map_shift_iterate ν κ n hA', Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply n)]
  simp [Kernel.comap_apply, heW]

/-- **The Markov property at time `n`, as a joint law.** Under `markovChainLaw ν κ`, the prefix
`(X 0, …, X n)` and the future path `(X (n + k))ₖ` have joint law the prefix law composed with the
kernel `u ↦ ℙ_{u n}` sending a prefix to the law of the chain started at its last state. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd
    [IsFiniteMeasure ν] (n : ℕ) :
    (markovChainLaw ν κ).map (fun x => ((fun i : Fin (n + 1) => x i.val), (shift α)^[n] x)) =
      ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val) ⊗ₘ
        κ.markovChainKernel.comap (fun w : Fin (n + 1) → α => w (Fin.last n))
          (measurable_pi_apply _) :=
  Measure.markovChainLaw_map_prodMk_shift_iterate_eq_compProd ν κ n
    (by rw [Filtration.piLE_eq_comap_prefix]; exact comap_measurable _) _ fun x => by
      simp only [Fin.val_last]

/-- The `k`-step Markov property for a finite initial measure, read off the joint law of the
prefix and the future path. -/
private theorem markovChainLaw_map_prefix_eval_add_of_isFiniteMeasure [IsFiniteMeasure ν]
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

/-- **The `k`-step Markov property of the chain.** The joint law of the prefix `(X 0, …, X n)` and
of the state `X (n + k)` is the prefix law extended by the `k`-step kernel `κ ^ k` out of the last
coordinate of the prefix. For `k = 0` the state is the last coordinate itself. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_map_prefix_eval_add_eq_compProd [SFinite ν]
    (n k : ℕ) :
    (markovChainLaw ν κ).map (fun x => ((fun i : Fin (n + 1) => x i.val), x (n + k))) =
      ((markovChainLaw ν κ).map fun x (i : Fin (n + 1)) => x i.val) ⊗ₘ
        (κ ^ k).comap (fun w : Fin (n + 1) → α => w (Fin.last n)) (measurable_pi_apply _) := by
  have hpre : Measurable fun x : ℕ → α => fun i : Fin (n + 1) => x i.val := by fun_prop
  have hg : Measurable fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), x (n + k)) :=
    hpre.prodMk (measurable_pi_apply _)
  -- Split `ν` into finite pieces, on each of which the finite-measure form applies.
  rw [← sum_sfiniteSeq ν, Measure.markovChainLaw_sum, Measure.map_sum hg.aemeasurable,
    Measure.map_sum hpre.aemeasurable, Measure.compProd_sum_left]
  exact congrArg Measure.sum
    (funext fun i => markovChainLaw_map_prefix_eval_add_of_isFiniteMeasure _ κ n k)

/-- **The `k`-step Markov property, for events.** For any initial measure, an event `B` of the
history `X 0, …, X n` and a measurable set `C` of states,
`ℙ(B ∩ {X (n + k) ∈ C}) = ∫_B (κ ^ k) (X n) C`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_add
    (n k : ℕ) {B : Set (ℕ → α)} (hB : MeasurableSet[Filtration.piLE n] B) {C : Set α}
    (hC : MeasurableSet C) :
    markovChainLaw ν κ (B ∩ (fun x => x (n + k)) ⁻¹' C) =
      ∫⁻ x in B, (κ ^ k) (x n) C ∂markovChainLaw ν κ := by
  -- Mix the point-started laws so the joint law only needs a finite initial measure.
  have hB' := Filtration.piLE.le n _ hB
  have hf : Measurable fun ω : ℕ → α => (κ ^ k) (ω n) C :=
    ((κ ^ k).measurable_coe hC).comp (measurable_pi_apply n)
  rw [Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (hB'.inter (hC.preimage (measurable_pi_apply _)))
      κ.markovChainKernel.aemeasurable,
    ← lintegral_indicator hB',
    Measure.lintegral_bind κ.markovChainKernel.aemeasurable (hf.indicator hB').aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [Kernel.markovChainKernel_apply, lintegral_indicator hB']
  rw [Filtration.piLE_eq_comap_prefix] at hB
  obtain ⟨A, hA, rfl⟩ := hB
  have hpre : Measurable fun x : ℕ → α => fun i : Fin (n + 1) => x i.val := by fun_prop
  have hfib : (fun (x : ℕ → α) (i : Fin (n + 1)) => x i.val) ⁻¹' A ∩
      (fun x : ℕ → α => x (n + k)) ⁻¹' C =
      (fun x : ℕ → α => ((fun i : Fin (n + 1) => x i.val), x (n + k))) ⁻¹' (A ×ˢ C) :=
    (Set.mk_preimage_prod _ _).symm
  rw [hfib, ← Measure.map_apply (hpre.prodMk (measurable_pi_apply _)) (hA.prod hC),
    markovChainLaw_map_prefix_eval_add_of_isFiniteMeasure]
  simpa only [prefixLaw_def, blockLaw_def] using
    prefixLaw_compProd_apply_prod (κ ^ k) (μ := markovChainLaw (Measure.dirac x) κ)
      (X := fun i ω => ω i) (fun i => measurable_pi_apply i) n hA hC

/-- **The `k`-step Markov property on a history event with fixed state at time `n`.** For any
history event `B` up to time `n` on which the state at time `n` is constantly `a`, and any
measurable set `C` of states, the measure of `B ∩ {X (n + k) ∈ C}` factors as the measure of `B`
times `(κ ^ k) a C`. This holds for every initial measure `ν`. -/
theorem _root_.MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_add_of_const
    {n k : ℕ} {a : α} {B : Set (ℕ → α)} {C : Set α}
    (hB : MeasurableSet[Filtration.piLE n] B) (hBa : ∀ x ∈ B, x n = a) (hC : MeasurableSet C) :
    markovChainLaw ν κ (B ∩ (fun x => x (n + k)) ⁻¹' C) =
      markovChainLaw ν κ B * (κ ^ k : Kernel α α) a C := by
  have hB' : MeasurableSet B := Filtration.piLE.le n _ hB
  have hS : MeasurableSet (B ∩ (fun x : ℕ → α => x (n + k)) ⁻¹' C) :=
    hB'.inter (measurable_pi_apply (n + k) hC)
  -- Integrate the Dirac-started Markov property against `ν`.
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hS (Kernel.aemeasurable _),
    Measure.bind_apply hB' (Kernel.aemeasurable _),
    ← lintegral_mul_const _ (Kernel.measurable_coe _ hB')]
  refine lintegral_congr fun x => ?_
  rw [Kernel.markovChainKernel_apply,
    Measure.markovChainLaw_inter_preimage_eval_add (Measure.dirac x) κ n k hB hC,
    setLIntegral_congr_fun hB' (fun y hy => by rw [hBa y hy]), setLIntegral_const, mul_comm]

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

omit [CompleteSpace E] in
/-- **The Markov property at time `n`, integrated over a future event.** For a finite initial
measure, a function `f` of the history `X 0, …, X n` that is integrable, and a measurable set `B`
of paths, integrating `f` over the event that the future path `(X (n + k))ₖ` lies in `B` is the
same as integrating `f` weighted by `ℙ_{X n}(B)`. -/
theorem _root_.MeasureTheory.Measure.setIntegral_preimage_shift_iterate_markovChainLaw
    [IsFiniteMeasure ν] (n : ℕ) {f : (ℕ → α) → E}
    (hf : AEStronglyMeasurable[Filtration.piLE n] f (markovChainLaw ν κ))
    (hfi : Integrable f (markovChainLaw ν κ)) {B : Set (ℕ → α)} (hB : MeasurableSet B) :
    ∫ x in (shift α)^[n] ⁻¹' B, f x ∂markovChainLaw ν κ =
      ∫ x, (markovChainLaw (Measure.dirac (x n)) κ).real B • f x ∂markovChainLaw ν κ := by
  set S := (shift α)^[n] ⁻¹' B
  have hS : MeasurableSet S := measurable_shift_iterate n hB
  have heq : S.indicator (1 : (ℕ → α) → ℝ) • f = S.indicator f := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  have h := TauCeti.MeasureTheory.integral_condExp_smul (f := S.indicator 1) (g := f)
    (Filtration.le _ n) ((integrable_const (1 : ℝ)).indicator hS) hf (heq ▸ hfi.indicator hS)
  calc ∫ x in S, f x ∂markovChainLaw ν κ
      = ∫ x, S.indicator 1 x • f x ∂markovChainLaw ν κ :=
        (TauCeti.integral_indicator_one_smul (𝕜 := ℝ) hS).symm
    _ = ∫ x, (markovChainLaw ν κ)[S.indicator 1 | Filtration.piLE n] x • f x
          ∂markovChainLaw ν κ := h.symm
    _ = _ := integral_congr_ae
        ((Measure.condExp_indicator_shift_iterate_markovChainLaw ν κ n hB).mono fun x hx =>
          congrArg (· • f x) hx)

/-- **The past given the future is the past given the present.** For a finite initial measure, an
integrable function `f` of the history `X 0, …, X n` and a σ-algebra `m` that contains the
information of `X n` and is contained in that of the future path `(X (n + k))ₖ`, the conditional
expectation of `f` given `m` is its conditional expectation given `X n` alone. With `m` the future
σ-algebra this is the Markov property read backwards in time; intermediate choices of `m` include
`X n` together with the tail σ-algebra. -/
theorem _root_.MeasureTheory.Measure.condExp_markovChainLaw_of_le_comap_shift_iterate
    [IsFiniteMeasure ν] {n : ℕ} {m : MeasurableSpace (ℕ → α)}
    (hnm : MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance ≤ m)
    (hm : m ≤ MeasurableSpace.comap ((shift α)^[n]) MeasurableSpace.pi) {f : (ℕ → α) → E}
    (hf : AEStronglyMeasurable[Filtration.piLE n] f (markovChainLaw ν κ))
    (hfi : Integrable f (markovChainLaw ν κ)) :
    (markovChainLaw ν κ)[f | m] =ᵐ[markovChainLaw ν κ]
      (markovChainLaw ν κ)[f | MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance] := by
  set P := markovChainLaw ν κ
  set mₙ := MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance
  have hmP : m ≤ MeasurableSpace.pi := hm.trans (measurable_shift_iterate (α := α) n).comap_le
  -- `P[f | X n]` is `m`-measurable; check its integrals over the sets `{(shift α)^[n] ∈ B}`.
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmP hfi
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono hnm)).symm
  intro S hSm _
  obtain ⟨B, hB, rfl⟩ := hm S hSm
  -- `φ x = ℙ_{x n}(B)` depends on `x` only through `x n`.
  set φ : (ℕ → α) → ℝ := fun x => (markovChainLaw (Measure.dirac (x n)) κ).real B
  have hφ : AEStronglyMeasurable[mₙ] φ P := by
    have h : Measurable fun y : α => (markovChainLaw (Measure.dirac y) κ).real B := by
      simpa only [Kernel.markovChainKernel_apply, measureReal_def] using
        (κ.markovChainKernel.measurable_coe hB).ennreal_toReal
    exact (h.comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable
  have hφf : Integrable (φ • f) P :=
    hfi.bdd_smul 1 (hφ.mono (hnm.trans hmP)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  calc ∫ x in (shift α)^[n] ⁻¹' B, (P[f | mₙ]) x ∂P
      = ∫ x, φ x • (P[f | mₙ]) x ∂P :=
        Measure.setIntegral_preimage_shift_iterate_markovChainLaw ν κ n
          (stronglyMeasurable_condExp.aestronglyMeasurable.mono
            (Filtration.adapted_piLE n).comap_le) integrable_condExp hB
    _ = ∫ x, (P[φ • f | mₙ]) x ∂P :=
        integral_congr_ae (condExp_smul_of_aestronglyMeasurable_left hφ hφf hfi).symm
    _ = ∫ x, φ x • f x ∂P := integral_condExp (hnm.trans hmP)
    _ = ∫ x in (shift α)^[n] ⁻¹' B, f x ∂P :=
        (Measure.setIntegral_preimage_shift_iterate_markovChainLaw ν κ n hf hfi hB).symm

/-- **The past given the future is the past given the present, for events.** For a finite initial
measure, an event `A` of the history `X 0, …, X n` and a σ-algebra `m` that contains the
information of `X n` and is contained in that of the future path `(X (n + k))ₖ`, conditioning `A`
on `m` is the same as conditioning it on `X n` alone. -/
theorem _root_.MeasureTheory.Measure.condExp_indicator_markovChainLaw_of_le_comap_shift_iterate
    [IsFiniteMeasure ν] {n : ℕ} {m : MeasurableSpace (ℕ → α)}
    (hnm : MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance ≤ m)
    (hm : m ≤ MeasurableSpace.comap ((shift α)^[n]) MeasurableSpace.pi) {A : Set (ℕ → α)}
    (hA : MeasurableSet[Filtration.piLE n] A) :
    (markovChainLaw ν κ)[A.indicator (1 : (ℕ → α) → ℝ) | m] =ᵐ[markovChainLaw ν κ]
      (markovChainLaw ν κ)[A.indicator 1 |
        MeasurableSpace.comap (fun x : ℕ → α => x n) inferInstance] :=
  Measure.condExp_markovChainLaw_of_le_comap_shift_iterate ν κ hnm hm
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
    ((integrable_const (1 : ℝ)).indicator (Filtration.piLE.le n _ hA))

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
theorem _root_.ProbabilityTheory.HasLaw.prefix_processShift_markovChainLaw [IsFiniteMeasure ν]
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
    [IsFiniteMeasure ν] (hX : HasLaw (fun ω n => X n ω) (markovChainLaw ν κ) μ)
    (hXm : ∀ n, Measurable (X n)) (n : ℕ) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (n + 1)) => X i ω) inferInstance] A) :
    (μ.restrict A).map (processShift X n) =
      markovChainLaw ((μ.restrict A).map (X n)) κ := by
  obtain ⟨B, hB, rfl⟩ := hA
  have hpath : Measurable (fun ω n => X n ω) := Measurable.of_eval hXm
  have hcan := Measure.markovChainLaw_restrict_map_shift_iterate ν κ n hB
  rw [← hX.map_eq, Measure.restrict_map hpath (hB.preimage (by fun_prop)),
    Measure.map_map (measurable_shift_iterate n) hpath,
    Measure.map_map (measurable_pi_apply n) hpath] at hcan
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
