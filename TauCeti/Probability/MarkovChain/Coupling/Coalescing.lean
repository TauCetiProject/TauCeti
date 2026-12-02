/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Coupling.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Coalescing Markovian couplings

Any Markovian coupling `η` of a kernel `κ` can be modified so that its two coordinates stay
together once they meet. The modification `Kernel.coalescingCoupling κ η` moves both coordinates
by the same `κ`-step from a pair on the diagonal and follows `η` off the diagonal. It is again a
Markovian coupling of `κ`, and along almost every path of its chain, `X s = Y s` implies `X t = Y t`
for every `t ≥ s`.

For such a coupling the event that the coordinates differ at time `t` is, up to a null set, the
event that they have not met by time `t`. The bound by the probability of being apart at time `t`
(`ProbabilityTheory.Kernel.tvDist_pow_apply_div_two_le_of_isMarkovCoupling`) is therefore the
bound by the probability that the coupling time exceeds `t`
(`ProbabilityTheory.Kernel.tvDist_pow_comp_le_of_isCoupling`). Taking `η = κ ∥ₖ κ` gives the
coupling that moves the coordinates independently until they meet and together afterwards.

## Main definitions

* `ProbabilityTheory.Kernel.coalescingCoupling κ η`: the transition `(κ x).diagonalCoupling` from a
  pair `(x, x)` and `η p` from a pair `p` off the diagonal.

## Main statements

* `ProbabilityTheory.Kernel.IsMarkovCoupling.coalescingCoupling`: the modification of a Markovian
  coupling is a Markovian coupling.
* `ProbabilityTheory.Kernel.coalescingCoupling_pow_apply_self`: from a pair on the diagonal, the
  coordinates move together, as one chain of `κ`.
* `ProbabilityTheory.Kernel.ae_fst_eq_snd_of_le_markovChainLaw_coalescingCoupling`: once the
  coordinates of the chain agree, they agree at every later time, almost surely.
* `ProbabilityTheory.Kernel.markovChainLaw_coalescingCoupling_setOf_forall_ne`: the probability that
  the coordinates have not met by time `t` is the probability that they differ at time `t`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 5.1, (5.2).
-/

public section

open MeasureTheory Set TauCeti TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableEq α] {κ : Kernel α α}
  {η : Kernel (α × α) (α × α)}

open Classical in
/-- The **coalescing modification** of a kernel `η` on pairs: from a pair `(x, x)` on the diagonal
both coordinates move to the same `κ`-step, with law `(κ x).diagonalCoupling`, and from a pair off
the diagonal the transition is `η`. If `η` is a Markovian coupling of `κ`, so is this kernel, and
its coordinates stay together once they meet. -/
noncomputable def coalescingCoupling (κ : Kernel α α) (η : Kernel (α × α) (α × α)) :
    Kernel (α × α) (α × α) :=
  piecewise measurableSet_diagonal ((κ.map fun y => (y, y)).comap Prod.fst measurable_fst) η

/-- From a pair on the diagonal, the coalescing modification moves both coordinates together. -/
@[simp]
theorem coalescingCoupling_apply_self (κ : Kernel α α) (η : Kernel (α × α) (α × α)) (x : α) :
    κ.coalescingCoupling η (x, x) = (κ x).diagonalCoupling := by
  classical
  simp only [coalescingCoupling, piecewise_apply, mem_diagonal, ite_true, comap_apply]
  rw [map_apply _ (by fun_prop), (Measure.measurePreserving_diagonal _).map_eq]

/-- From a pair off the diagonal, the coalescing modification of `η` follows `η`. -/
@[simp]
theorem coalescingCoupling_apply_of_ne (κ : Kernel α α) (η : Kernel (α × α) (α × α))
    {p : α × α} (hp : p.1 ≠ p.2) : κ.coalescingCoupling η p = η p := by
  classical
  simp [coalescingCoupling, piecewise_apply, hp]

instance [IsMarkovKernel κ] [IsMarkovKernel η] : IsMarkovKernel (κ.coalescingCoupling η) := by
  rw [coalescingCoupling]
  have := IsMarkovKernel.map κ (f := fun y : α => (y, y)) (by fun_prop)
  infer_instance

/-- **Coalescing a Markovian coupling.** The coalescing modification of a Markovian coupling of
`κ` is a Markovian coupling of `κ`. -/
theorem IsMarkovCoupling.coalescingCoupling (hη : κ.IsMarkovCoupling η) :
    κ.IsMarkovCoupling (κ.coalescingCoupling η) := by
  refine ⟨fun ⟨x, y⟩ => ?_⟩
  obtain rfl | hxy := eq_or_ne x y
  · rw [coalescingCoupling_apply_self]
    exact (κ x).isCoupling_diagonalCoupling
  · rw [coalescingCoupling_apply_of_ne _ _ hxy]
    exact hη.isCoupling _

omit [MeasurableEq α] in
/-- Copying the state after a step of `κ` gives the diagonal coupling of the row. -/
private theorem copy_comp_apply (κ : Kernel α α) (x : α) :
    (copy α ∘ₖ κ) x = (κ x).diagonalCoupling := by
  rw [comp_apply, ← (Measure.measurePreserving_diagonal _).map_eq,
    ← Measure.bind_dirac_eq_map _ (by fun_prop), funext (copy_apply (α := α))]

/-- The diagonal embedding intertwines `κ` with its coalescing modifications. -/
private theorem copy_comp_eq_coalescingCoupling_comp_copy (κ : Kernel α α)
    (η : Kernel (α × α) (α × α)) : copy α ∘ₖ κ = κ.coalescingCoupling η ∘ₖ copy α := by
  ext1 x
  rw [copy_comp_apply, comp_apply, copy_apply, Measure.dirac_bind (Kernel.measurable _),
    coalescingCoupling_apply_self]

/-- From a pair `(x, x)` on the diagonal, the `n`-step transition of a coalescing modification is
the diagonal coupling of `(κ ^ n) x`: the two coordinates move together as one chain of `κ`. -/
@[simp]
theorem coalescingCoupling_pow_apply_self (κ : Kernel α α) (η : Kernel (α × α) (α × α)) (n : ℕ)
    (x : α) : (κ.coalescingCoupling η ^ n) (x, x) = ((κ ^ n) x).diagonalCoupling := by
  have h := DFunLike.congr_fun (comp_pow_eq_pow_comp_of_comp_eq
    (copy_comp_eq_coalescingCoupling_comp_copy κ η) n) x
  rwa [copy_comp_apply, comp_apply, copy_apply, Measure.dirac_bind (Kernel.measurable _),
    eq_comm] at h

/-- **Coalescing chains stay together.** Along almost every path `ω = (X, Y)` of the chain of a
coalescing modification, started from any s-finite initial measure, `X s = Y s` implies
`X t = Y t` for every `t ≥ s`. The modification is a Markov kernel, as the path law requires,
whenever `κ` and `η` are. -/
theorem ae_fst_eq_snd_of_le_markovChainLaw_coalescingCoupling
    [IsMarkovKernel (κ.coalescingCoupling η)] (ρ : Measure (α × α)) [SFinite ρ] :
    ∀ᵐ ω ∂markovChainLaw ρ (κ.coalescingCoupling η),
      ∀ s t, s ≤ t → (ω s).1 = (ω s).2 → (ω t).1 = (ω t).2 := by
  set C := κ.coalescingCoupling η
  have hne : MeasurableSet {z : α × α | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  -- By the Markov property at time `s`, a diagonal state at time `s` is followed `k` steps
  -- later by a diagonal state.
  have key (s k : ℕ) : ∀ᵐ ω ∂markovChainLaw ρ C,
      (ω s).1 = (ω s).2 → (ω (s + k)).1 = (ω (s + k)).2 := by
    have hB : MeasurableSet[Filtration.piLE s] {ω : ℕ → α × α | (ω s).1 = (ω s).2} :=
      measurableSet_eq_fun (measurable_fst.comp (Filtration.adapted_piLE s))
        (measurable_snd.comp (Filtration.adapted_piLE s))
    have h0 : markovChainLaw ρ C ({ω | (ω s).1 = (ω s).2} ∩
        (fun ω => ω (s + k)) ⁻¹' {z | z.1 ≠ z.2}) = 0 := by
      rw [Measure.markovChainLaw_inter_preimage_eval_add ρ C s k hB hne]
      refine (setLIntegral_congr_fun (Filtration.le _ s _ hB) fun ω hω => ?_).trans
        (lintegral_zero (μ := (markovChainLaw ρ C).restrict _))
      rw [show ω s = ((ω s).1, (ω s).1) from Prod.ext rfl (Eq.symm hω),
        coalescingCoupling_pow_apply_self, Measure.diagonalCoupling_apply _ hne]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω hs
    by_contra hk
    exact hω ⟨hs, hk⟩
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun t => ?_
  filter_upwards [key s (t - s)] with ω hω hst hs
  simpa [Nat.add_sub_cancel' hst] using hω hs

/-- **The coupling time of a coalescing coupling.** For the chain of a coalescing modification
started from an s-finite initial measure `ρ`, the probability that the coordinates have not met
by time `t` is the probability `((η' ^ t) ∘ₘ ρ) {z | z.1 ≠ z.2}` that they differ at time `t`,
where `η' = κ.coalescingCoupling η`. -/
theorem markovChainLaw_coalescingCoupling_setOf_forall_ne
    [IsMarkovKernel (κ.coalescingCoupling η)] (ρ : Measure (α × α)) [SFinite ρ] (t : ℕ) :
    markovChainLaw ρ (κ.coalescingCoupling η) {ω | ∀ k ≤ t, (ω k).1 ≠ (ω k).2} =
      ((κ.coalescingCoupling η ^ t) ∘ₘ ρ) {z | z.1 ≠ z.2} := by
  rw [← Measure.markovChainLaw_map_eval, Measure.map_apply (measurable_pi_apply t)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [ae_fst_eq_snd_of_le_markovChainLaw_coalescingCoupling ρ] with ω hω
  exact ⟨fun h => h t le_rfl, fun h k hk hk' => h (hω k t hk hk')⟩

end ProbabilityTheory.Kernel
