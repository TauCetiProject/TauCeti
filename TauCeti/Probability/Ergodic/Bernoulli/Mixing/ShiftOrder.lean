/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Logic.Function.Iterate
import TauCeti.MeasureTheory.Measure.CorrelationApproximation
import TauCeti.Order.Filter.AtTopBot.Translate
import TauCeti.Probability.ProductMeasure

/-!
# Bernoulli shifts are mixing of every order

Let `σ : ι → ι` be injective and let `T x = x ∘ σ` act on configurations `x : ι → S`. If the
iterates of `σ` eventually move every finite set of indices off itself, then `T` is mixing of every
order `k` (`TauCeti.IsMixingOfOrder`) for the product `ν^{⊗ι}` of a probability measure `ν`
(`TauCeti.Probability.isMixingOfOrder_comp_infinitePi_const`).

The preimage of a cylinder over a finite set `I` under `T^[n]` reads only the coordinates in
`σ^[n] '' I`. When all gaps of the times `n_0 = 0 < n_1 < ⋯ < n_k` are large, the blocks
`σ^[n_i] '' I_i` are pairwise disjoint, so the preimages are independent under the product measure
and the measure of their intersection is exactly the product of the measures of the cylinders
(`TauCeti.infinitePi_iInter_preimage_reindex_eq_prod_cylinder`).
Cylinders form a ring of sets generating the product σ-algebra, so the approximation lemma
`TauCeti.tendsto_measureReal_iInter_preimage_of_isSetRing` extends this to all measurable sets.

This applies to the one-sided Bernoulli shift on `ℕ → α`
(`MeasureTheory.Measure.isMixingOfOrder_shift_infinitePi_const`) and to the two-sided Bernoulli
shift `x ↦ (n ↦ x (1 + n))` on `ℤ → A`
(`MeasureTheory.Measure.isMixingOfOrder_shift_one_infinitePi_const`).

## Main results

* `TauCeti.Probability.isMixingOfOrder_comp_infinitePi_const`: reindexing along an injective map
  whose iterates move finite sets off themselves is mixing of every order for `ν^{⊗ι}`.
* `MeasureTheory.Measure.isMixingOfOrder_shift_infinitePi_const`: the one-sided Bernoulli shift is
  mixing of every order.
* `MeasureTheory.Measure.isMixingOfOrder_shift_one_infinitePi_const`: the two-sided Bernoulli shift
  is mixing of every order.

## References

* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, Springer, 2011,
  §2.7 (mixing of Bernoulli shifts and mixing of all orders).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti

namespace Probability

variable {ι S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

/-- If the iterates of an injective `σ` eventually move every finite set of indices off itself,
then along the product of the `atTop` filters on the gaps, the blocks `σ^[n_i] '' I i` at the
partial sums `n_i` are eventually pairwise disjoint. -/
private theorem eventually_pairwise_disjoint_image_iterate {σ : ι → ι}
    (hσ : Function.Injective σ) (hmove : ∀ I : Finset ι, ∀ᶠ n in atTop, ∀ j ∈ I, σ^[n] j ∉ I)
    {k : ℕ} (I : Fin (k + 1) → Finset ι) :
    ∀ᶠ g in Filter.pi (fun _ : Fin k ↦ (atTop : Filter ℕ)),
      Pairwise (Function.onFun Disjoint fun i ↦ σ^[Fin.partialSum g i] '' (I i : Set ι)) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmove (Finset.univ.biUnion I))
  have hgaps : ∀ᶠ g in Filter.pi (fun _ : Fin k ↦ (atTop : Filter ℕ)), ∀ i, N ≤ g i :=
    eventually_all.2 fun i ↦ (tendsto_eval_pi (fun _ ↦ (atTop : Filter ℕ)) i).eventually
      (eventually_ge_atTop N)
  filter_upwards [hgaps] with g hg
  -- For `i < j`, a common point would give `σ^[d] a ∈ I i` for some `a ∈ I j`, with `d ≥ N`.
  have key {i j : Fin (k + 1)} (hij : i < j) :
      Disjoint (σ^[Fin.partialSum g i] '' (I i : Set ι))
        (σ^[Fin.partialSum g j] '' (I j : Set ι)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨b, hb, rfl⟩ ⟨a, ha, hab⟩
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_add_of_le (Fin.partialSum_add_le_of_lt (fun _ ↦ Nat.zero_le _) hg hij)
    rw [hd, add_assoc, Function.iterate_add_apply] at hab
    have hda : σ^[N + d] a = b := hσ.iterate _ hab
    refine hN (N + d) (Nat.le_add_right N d) a
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩) ?_
    rw [hda]
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hb⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · exact (key h).symm

/-- **Reindexing along an injective map whose iterates move every finite set off itself is mixing
of every order.** Let `σ : ι → ι` be injective and suppose that for every finite set `I` of
indices, eventually no `σ^[n] j` with `j ∈ I` lies in `I`. Then for a probability measure `ν` on
`S`, the map `x ↦ x ∘ σ` on `ι → S` is mixing of every order `k` for the product measure
`ν^{⊗ι}`. -/
theorem isMixingOfOrder_comp_infinitePi_const {σ : ι → ι} (hσ : Function.Injective σ)
    (hmove : ∀ I : Finset ι, ∀ᶠ n in atTop, ∀ j ∈ I, σ^[n] j ∉ I) (k : ℕ) :
    IsMixingOfOrder (fun x : ι → S ↦ x ∘ σ) (Measure.infinitePi fun _ ↦ ν) k := by
  have hmp : MeasurePreserving (fun x : ι → S ↦ x ∘ σ) (Measure.infinitePi fun _ ↦ ν)
      (Measure.infinitePi fun _ ↦ ν) :=
    measurePreserving_infinitePi_comp_of_injective (fun _ ↦ ν) hσ
  refine ⟨hmp, ?_⟩
  refine tendsto_measureReal_iInter_preimage_of_isSetRing
    (fun g i s hs ↦ (hmp.iterate _).measure_preimage hs.nullMeasurableSet)
    isSetRing_measurableCylinders
    ⟨{univ}, countable_singleton _, singleton_subset_iff.2 (univ_mem_measurableCylinders _),
      by simp⟩ generateFrom_measurableCylinders.symm fun A hA ↦ ?_
  choose I s hs hAeq using fun i ↦ (mem_measurableCylinders _).1 (hA i)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_pairwise_disjoint_image_iterate hσ hmove I] with g hg
  -- The preimage of `A i` under `T^[n_i]` reads only the coordinates `σ^[n_i] j`, `j ∈ I i`.
  have hpre (i : Fin (k + 1)) :
      (fun x : ι → S ↦ x ∘ σ)^[Fin.partialSum g i] ⁻¹' A i =
        (fun (x : ι → S) (j : I i) ↦ x (σ^[Fin.partialSum g i] j)) ⁻¹' s i := by
    ext x
    simp [hAeq i, Function.iterate_comp_right_apply, Finset.restrict_def]
  simp only [hpre]
  rw [measureReal_def, infinitePi_iInter_preimage_reindex_eq_prod_cylinder ν
    (fun _ ↦ hσ.iterate _) hg hs, ENNReal.toReal_prod]
  simp [measureReal_def, hAeq]

end Probability

end TauCeti

namespace MeasureTheory.Measure

open TauCeti.Probability

section OneSided

variable {α : Type*} [MeasurableSpace α]

/-- **The one-sided Bernoulli shift is mixing of every order.** For a probability measure `μ` on
`α`, the shift on `ℕ → α` is mixing of every order `k` for the Bernoulli measure `μ^{⊗ℕ}`. -/
theorem isMixingOfOrder_shift_infinitePi_const (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    TauCeti.IsMixingOfOrder (shift α) (Measure.infinitePi fun _ : ℕ ↦ μ) k := by
  have hshift : shift α = fun x ↦ x ∘ (· + 1) := funext fun x ↦ funext fun n ↦ shift_apply x n
  rw [hshift]
  refine isMixingOfOrder_comp_infinitePi_const (add_left_injective 1) (fun I ↦ ?_) k
  simpa only [add_right_iterate, smul_eq_mul, mul_one] using
    TauCeti.eventually_forall_add_notMem_nat I I

end OneSided

section TwoSided

open SymbolicDynamics.FullShift

variable {A : Type*} [MeasurableSpace A]

/-- **The two-sided Bernoulli shift is mixing of every order.** For a probability measure `p` on
`A`, the shift `x ↦ (n ↦ x (1 + n))` on `ℤ → A` is mixing of every order `k` for the Bernoulli
measure `p^{⊗ℤ}`. -/
theorem isMixingOfOrder_shift_one_infinitePi_const (p : Measure A) [IsProbabilityMeasure p]
    (k : ℕ) :
    TauCeti.IsMixingOfOrder (shift (A := A) (1 : ℤ)) (Measure.infinitePi fun _ : ℤ ↦ p) k := by
  have hshift : shift (A := A) (1 : ℤ) = fun x ↦ x ∘ (1 + ·) :=
    funext fun x ↦ funext fun n ↦ shift_apply 1 x n
  rw [hshift]
  refine isMixingOfOrder_comp_infinitePi_const (add_right_injective 1) (fun I ↦ ?_) k
  simpa only [add_left_iterate, nsmul_one] using TauCeti.eventually_forall_add_notMem_int I I

end TwoSided

end MeasureTheory.Measure
