/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Dynamics.Ergodic.Action.Mixing.Order
import TauCeti.Algebra.Group.Action.End
import TauCeti.Probability.Ergodic.Bernoulli.Mixing.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.Tail.ProperAction

/-!
# Bernoulli actions are mixing of every order

Let a group `Γ`, with any topology, act on a set `ι` and on configurations `ω : ι → S` by
`(g • ω) i = ω (g⁻¹ • i)` (Mathlib's `arrowAction`), and let `ν^{⊗ι}` be the product
`Measure.infinitePi fun _ => ν` of a probability measure `ν` on `S`. If every finite set of
indices is eventually moved off every finite set as the group element escapes compact sets, then
the action is mixing of every order `k`
(`TauCeti.Probability.isMixingOfOrderSMul_arrowAction_infinitePi_const`).

The translate `g • A` of a cylinder `A` over a finite set `I` of indices reads only the
coordinates in `g • I`. Along the configuration filter `TauCeti.mixingConfigurations Γ k`, the
pairwise displacements `(g i)⁻¹ * g j` escape compact sets, so the blocks `g i • I i` are
eventually pairwise disjoint. Disjoint blocks of coordinates are independent under the product
measure, so the measure of `⋂ i, g i • A i` is eventually exactly `∏ i, ν^{⊗ι}(A i)`. Cylinders
form a ring of sets generating the product σ-algebra, so the approximation test
`TauCeti.IsMixingOfOrderSMul.of_isSetRing` extends this to all measurable sets.

Finite sets are compact, so `cocompact Γ ≤ cofinite` and the hypothesis holds for every proper
action, whatever the topology of `Γ`
(`TauCeti.Probability.isMixingOfOrderSMul_arrowAction_infinitePi_const_of_proper`). This covers
the Bernoulli action of any group on `Γ → S`
(`TauCeti.Probability.isMixingOfOrderSMul_arrowAction_self_infinitePi_const`) and that of an
additive group `Λ`, through `Multiplicative Λ`, on `Λ → S`
(`TauCeti.Probability.isMixingOfOrderSMul_arrowAction_multiplicative_infinitePi_const`). For a
discrete group `cocompact Γ = cofinite`, and this is the mixing of every order of Bernoulli
actions of infinite discrete groups; for a compact group (in particular a finite discrete one)
the statements of positive order are vacuous, since the configuration filter is `⊥`.

## Main results

* `TauCeti.Probability.isMixingOfOrderSMul_arrowAction_infinitePi_const`: Bernoulli actions moving
  finite sets off finite sets along `cocompact Γ` are mixing of every order.
* `TauCeti.Probability.isMixingOfOrderSMul_arrowAction_self_infinitePi_const`: the Bernoulli
  action of a group on `Γ → S` is mixing of every order.

## References

* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, Springer, 2011,
  §2.7 (mixing of Bernoulli shifts and mixing of all orders).
* Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Chapter 1 (mixing of Bernoulli shifts, by approximation with cylinders).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Pointwise

namespace TauCeti

namespace Probability

variable {ι Γ S : Type*} [Group Γ] [TopologicalSpace Γ] [MulAction Γ ι] [MeasurableSpace S]
  {ν : Measure S} [IsProbabilityMeasure ν]

/-- If every finite set of indices is eventually moved off every finite set along `cocompact Γ`,
then along the configuration filter the translates `g i • I i` of finite sets of indices are
eventually pairwise disjoint. -/
private theorem eventually_pairwise_disjoint_smul {k : ℕ}
    (hl : ∀ F Λ : Finset ι, ∀ᶠ g in cocompact Γ, ∀ i ∈ F, g • i ∉ Λ)
    (I : Fin (k + 1) → Finset ι) :
    ∀ᶠ g in mixingConfigurations Γ k,
      Pairwise (Function.onFun Disjoint fun i ↦ g i • (I i : Set ι)) := by
  have hp (p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2}) :
      ∀ᶠ g in mixingConfigurations Γ k,
        ∀ b ∈ I p.val.2, ((g p.val.1)⁻¹ * g p.val.2) • b ∉ I p.val.1 := by
    rw [mixingConfigurations_def]
    exact mem_iInf_of_mem p (preimage_mem_comap (hl (I p.val.2) (I p.val.1)))
  filter_upwards [eventually_all.2 hp] with g hg i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.1 hxi
  obtain ⟨b, hb, hab⟩ := Set.mem_smul_set.1 hxj
  refine hg ⟨(i, j), hij⟩ b hb ?_
  rw [mul_smul, hab, inv_smul_smul]
  exact ha

/-- **Bernoulli actions are mixing of every order.** Let a group `Γ` with a topology act on a set
`ι` and on configurations by `(g • x) i = x (g⁻¹ • i)` (Mathlib's `arrowAction`). If every finite
set of indices is eventually moved off every finite set along `cocompact Γ`, then for a
probability measure `ν` on `S` this action is mixing of every order `k` for the Bernoulli measure
`ν^{⊗ι}`. -/
theorem isMixingOfOrderSMul_arrowAction_infinitePi_const
    (hl : ∀ F Λ : Finset ι, ∀ᶠ g in cocompact Γ, ∀ i ∈ F, g • i ∉ Λ) (k : ℕ) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    IsMixingOfOrderSMul Γ (ι → S) (Measure.infinitePi fun _ => ν) k := by
  let := arrowAction (G := Γ) (A := ι) (B := S)
  have : SMulInvariantMeasure Γ (ι → S) (Measure.infinitePi fun _ => ν) :=
    smulInvariantMeasure_infinitePi_const_of_reindex (σ := fun g i => g⁻¹ • i)
      (fun g => MulAction.injective g⁻¹) arrowAction_smul_eq_comp
  refine .of_isSetRing isSetRing_measurableCylinders
    ⟨{univ}, countable_singleton _, singleton_subset_iff.2 (univ_mem_measurableCylinders _),
      by simp⟩ generateFrom_measurableCylinders.symm fun A hA ↦ ?_
  choose I s hs hAeq using fun i ↦ (mem_measurableCylinders _).1 (hA i)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_pairwise_disjoint_smul hl I] with g hg
  -- The translate `g i • A i` reads only the coordinates `g i • j`, `j ∈ I i`.
  have hpre (i : Fin (k + 1)) :
      g i • A i = (fun (ω : ι → S) (j : I i) ↦ ω (g i • (j : ι))) ⁻¹' s i := by
    ext ω
    rw [hAeq i, mem_smul_set_iff_inv_smul_mem]
    simp [mem_cylinder, arrowAction_smul_apply, Finset.restrict_def]
  have hind := (iIndepFun_eval_infinitePi (fun _ : ι ↦ ν)).iIndep_blockSigma
    (B := fun i ↦ g i • (I i : Set ι)) (fun _ _ _ ↦ measurable_pi_apply _) hg
  have hmeas (i : Fin (k + 1)) :
      MeasurableSet[blockSigma (fun j (ω : ι → S) ↦ ω j) (g i • (I i : Set ι))] (g i • A i) := by
    have hf : Measurable[blockSigma (fun j (ω : ι → S) ↦ ω j) (g i • (I i : Set ι))]
        (fun (ω : ι → S) (j : I i) ↦ ω (g i • (j : ι))) := by
      exact @Measurable.of_eval _ _ _ (blockSigma (fun j (ω : ι → S) ↦ ω j) (g i • (I i : Set ι)))
        _ _ fun j : I i ↦
        measurable_blockSigma_of_mem (Z := fun j (ω : ι → S) ↦ ω j)
          (smul_mem_smul_set (Finset.mem_coe.2 j.property))
    rw [hpre]
    exact hf (hs i)
  rw [measureReal_def, hind.meas_iInter hmeas, ENNReal.toReal_prod]
  simp [measureReal_def, measure_smul]

/-- **Bernoulli actions of proper actions are mixing of every order.** If a group `Γ` with a
topology acts properly on `ι` (for finite `F, F' ⊆ ι`, only finitely many `g` move a point of `F`
into `F'`), then the Bernoulli action `arrowAction` is mixing of every order for `ν^{⊗ι}`. -/
theorem isMixingOfOrderSMul_arrowAction_infinitePi_const_of_proper
    (hproper : ∀ F F' : Finset ι, {g : Γ | ∃ i ∈ F, g • i ∈ F'}.Finite) (k : ℕ) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    IsMixingOfOrderSMul Γ (ι → S) (Measure.infinitePi fun _ => ν) k :=
  isMixingOfOrderSMul_arrowAction_infinitePi_const
    (fun F Λ ↦ cocompact_le_cofinite (eventually_cofinite_forall_smul_notMem_of_proper hproper F Λ))
    k

/-- **The Bernoulli action of a group is mixing of every order.** For a probability measure `ν` on
`S`, the action `(g • x) h = x (g⁻¹ * h)` of a group `Γ` with a topology on `Γ → S` is mixing of
every order for the Bernoulli measure `ν^{⊗Γ}`. -/
theorem isMixingOfOrderSMul_arrowAction_self_infinitePi_const (k : ℕ) :
    letI := arrowAction (G := Γ) (A := Γ) (B := S)
    IsMixingOfOrderSMul Γ (Γ → S) (Measure.infinitePi fun _ => ν) k :=
  isMixingOfOrderSMul_arrowAction_infinitePi_const_of_proper
    (finite_setOf_exists_smul_mem_of_injective fun i => mul_left_injective i) k

/-- **The Bernoulli action of an additive group is mixing of every order.** For an additive
group `Λ` with a topology, acting on itself by translation, and a probability measure `ν` on `S`,
the action `(g • x) n = x (-toAdd g + n)` of `Multiplicative Λ` on `Λ → S` is mixing of every
order for `ν^{⊗Λ}`. -/
theorem isMixingOfOrderSMul_arrowAction_multiplicative_infinitePi_const {Λ : Type*} [AddGroup Λ]
    [TopologicalSpace Λ] (k : ℕ) :
    letI := arrowAction (G := Multiplicative Λ) (A := Λ) (B := S)
    IsMixingOfOrderSMul (Multiplicative Λ) (Λ → S) (Measure.infinitePi fun _ => ν) k :=
  isMixingOfOrderSMul_arrowAction_infinitePi_const_of_proper
    finite_setOf_exists_multiplicative_smul_mem k

end Probability

end TauCeti
