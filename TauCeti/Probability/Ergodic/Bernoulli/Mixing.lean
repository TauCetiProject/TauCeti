/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.Tail.ProperAction
import TauCeti.Probability.ProductMeasure

/-!
# Mixing of Bernoulli shifts and Bernoulli actions

Let `ν` be a probability measure on a measurable space `S` and let `ν^{⊗ι}` be the product measure
`Measure.infinitePi fun _ : ι => ν` on `ι → S`. An action of `M` on `ι → S` that acts by
reindexing, `m • x = x ∘ σ m` for injective maps `σ m : ι → ι`, preserves `ν^{⊗ι}`. If moreover,
along a filter `l` on `M`, the maps `σ m` eventually move every finite set of indices off every
other finite set, then the action is mixing along `l`
(`TauCeti.Probability.mixingAlong_infinitePi_const_of_reindex`): for cylinders `A` and `B` over
finite index sets `I` and `J`, the event `(m • ·)⁻¹' B` is determined by the coordinates
`σ m '' J`, eventually disjoint from `I`, so under the product measure it is independent of `A`
and the correlation `ν^{⊗ι}(A ∩ (m • ·)⁻¹' B)` is eventually equal to `ν^{⊗ι}(A) ν^{⊗ι}(B)`.
Cylinders form a π-system generating the product σ-algebra, so the π-system test for mixing
applies. If every finite set of indices can be moved off every finite set by some `σ m`, the sets
of such `m` form a filter base, so the action is weakly mixing, hence ergodic
(`TauCeti.WeakMixingSMul.ergodicSMul`).

This covers:

* the Bernoulli action `(g • x) i = x (g⁻¹ • i)` (Mathlib's `arrowAction`) of a group `Γ` acting
  properly on `ι`, which is mixing along `cofinite`
  (`TauCeti.Probability.mixingAlong_arrowAction_infinitePi_const_of_proper`); in particular the
  Bernoulli action of any group on `Γ → S`
  (`TauCeti.Probability.mixingAlong_arrowAction_self_infinitePi_const`) and that of an additive
  group `Λ`, through `Multiplicative Λ`, on `Λ → S`
  (`TauCeti.Probability.mixingAlong_arrowAction_multiplicative_infinitePi_const`); these are
  weakly mixing when the group is infinite;
* the one-sided Bernoulli shift `shift α` on `ℕ → α`, which is strongly mixing
  (`MeasureTheory.Measure.tendsto_measureReal_inter_preimage_iterate_shift_infinitePi_const`);
* the two-sided Bernoulli shift `SymbolicDynamics.FullShift.shift 1` on `ℤ → A`, which is strongly
  mixing
  (`MeasureTheory.Measure.tendsto_measureReal_inter_preimage_iterate_shift_one_infinitePi_const`).

No countability or other hypothesis on the index set or the alphabet is needed.

## Main results

* `TauCeti.Probability.mixingAlong_infinitePi_const_of_reindex`,
  `TauCeti.Probability.weakMixingSMul_infinitePi_const_of_reindex`: reindexing actions moving
  finite sets off finite sets are mixing and weakly mixing.
* `TauCeti.Probability.mixingAlong_arrowAction_infinitePi_const`: the Bernoulli action of a group
  is mixing along every filter along which it moves finite sets off finite sets.
* `TauCeti.Probability.weakMixingSMul_arrowAction_self_infinitePi_const`: the Bernoulli action of
  an infinite group is weakly mixing.
* `MeasureTheory.Measure.mixingAlong_iterateMulAct_shift_infinitePi_const`,
  `MeasureTheory.Measure.weakMixingSMul_iterateMulAct_shift_infinitePi_const`: the one-sided
  Bernoulli shift is mixing and weakly mixing.
* `MeasureTheory.Measure.mixingAlong_iterateMulAct_shift_one_infinitePi_const`,
  `MeasureTheory.Measure.weakMixingSMul_iterateMulAct_shift_one_infinitePi_const`: the two-sided
  Bernoulli shift is mixing and weakly mixing.

## References

* Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Chapter 1 (strong mixing of Bernoulli shifts, by approximation with cylinders).
* M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, Springer, 2011,
  §2.7 (mixing of Bernoulli shifts).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti

namespace TauCeti

namespace Probability

variable {ι S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

section Reindex

variable {M : Type*} [SMul M (ι → S)] {σ : M → ι → ι}

/-- An action by injective reindexing preserves the product measure and acts measurably. -/
private theorem measurePreserving_smul_infinitePi_const_of_reindex
    (hσ : ∀ m, Function.Injective (σ m)) (hsmul : ∀ (m : M) (x : ι → S), m • x = x ∘ σ m)
    (m : M) :
    MeasurePreserving (m • · : (ι → S) → ι → S) (Measure.infinitePi fun _ => ν)
      (Measure.infinitePi fun _ => ν) := by
  rw [show (m • · : (ι → S) → ι → S) = fun x i => x (σ m i) from funext (hsmul m)]
  exact measurePreserving_infinitePi_comp_of_injective (fun _ => ν) (hσ m)

/-- An action by injective reindexing acts measurably and leaves the product measure invariant. -/
private theorem measurableConstSMul_and_smulInvariantMeasure_infinitePi_const_of_reindex
    (hσ : ∀ m, Function.Injective (σ m)) (hsmul : ∀ (m : M) (x : ι → S), m • x = x ∘ σ m) :
    MeasurableConstSMul M (ι → S) ∧
      SMulInvariantMeasure M (ι → S) (Measure.infinitePi fun _ => ν) :=
  have hmp := measurePreserving_smul_infinitePi_const_of_reindex (ν := ν) hσ hsmul
  ⟨⟨fun m => (hmp m).measurable⟩, ⟨fun m _ hs => (hmp m).measure_preimage hs.nullMeasurableSet⟩⟩

/-- **Reindexing actions on a product measure are mixing.** Let `M` act on `ι → S` by reindexing,
`m • x = x ∘ σ m` with each `σ m` injective, and let `l` be a filter on `M` along which, for all
finite sets of indices `I` and `J`, eventually no `σ m j` with `j ∈ J` lies in `I`. Then the action
is mixing along `l` for the product `ν^{⊗ι}` of a probability measure `ν`. -/
theorem mixingAlong_infinitePi_const_of_reindex (hσ : ∀ m, Function.Injective (σ m))
    (hsmul : ∀ (m : M) (x : ι → S), m • x = x ∘ σ m) {l : Filter M}
    (hl : ∀ I J : Finset ι, ∀ᶠ m in l, ∀ j ∈ J, σ m j ∉ I) :
    MixingAlong M (ι → S) (Measure.infinitePi fun _ => ν) l := by
  have hmp := measurePreserving_smul_infinitePi_const_of_reindex (ν := ν) hσ hsmul
  obtain ⟨_, _⟩ :=
    measurableConstSMul_and_smulInvariantMeasure_infinitePi_const_of_reindex (ν := ν) hσ hsmul
  refine .of_isPiSystem generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  intro _ hA _ hB
  obtain ⟨I, s, hs, rfl⟩ := (mem_measurableCylinders _).1 hA
  obtain ⟨J, t, ht, rfl⟩ := (mem_measurableCylinders _).1 hB
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl I J] with m hm
  -- The translated cylinder reads the coordinates `σ m j`, `j ∈ J`, which avoid `I`.
  have hpre : (m • ·) ⁻¹' cylinder J t = (fun (x : ι → S) (j : J) => x (σ m j)) ⁻¹' t := by
    ext x
    simp [hsmul, Finset.restrict_def]
  have hind : IndepFun I.restrict (fun (x : ι → S) (j : J) => x (σ m j))
      (Measure.infinitePi fun _ => ν) := by
    rw [Finset.restrict_def]
    refine indepFun_comp_infinitePi _ (Set.disjoint_left.2 fun a ha hb => ?_)
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have hji : σ m j = i := hj
    exact hm j j.property (hji ▸ i.property)
  have h : (Measure.infinitePi fun _ => ν) (cylinder I s ∩ (m • ·) ⁻¹' cylinder J t) =
      (Measure.infinitePi fun _ => ν) (cylinder I s) *
        (Measure.infinitePi fun _ => ν) (cylinder J t) := by
    rw [← (hmp m).measure_preimage (MeasurableSet.cylinder J ht).nullMeasurableSet, hpre]
    exact hind.measure_inter_preimage_eq_mul s t hs ht
  simp only [measureReal_def, h, ENNReal.toReal_mul]

/-- **Reindexing actions on a product measure are weakly mixing.** An action by injective
reindexing, `m • x = x ∘ σ m`, such that for all finite sets of indices `I` and `J` some `σ m`
sends no `j ∈ J` into `I`, is weakly mixing for the product `ν^{⊗ι}` of a probability measure
`ν`. -/
theorem weakMixingSMul_infinitePi_const_of_reindex (hσ : ∀ m, Function.Injective (σ m))
    (hsmul : ∀ (m : M) (x : ι → S), m • x = x ∘ σ m)
    (hmove : ∀ I J : Finset ι, ∃ m, ∀ j ∈ J, σ m j ∉ I) :
    WeakMixingSMul M (ι → S) (Measure.infinitePi fun _ => ν) := by
  classical
  obtain ⟨_, _⟩ :=
    measurableConstSMul_and_smulInvariantMeasure_infinitePi_const_of_reindex (ν := ν) hσ hsmul
  -- The sets of `m` sending no `j ∈ J` into `I` form a filter base: the set for
  -- `(I₁ ∪ I₂, J₁ ∪ J₂)` lies in those for `(I₁, J₁)` and `(I₂, J₂)`.
  let l := ⨅ p : Finset ι × Finset ι, 𝓟 {m | ∀ j ∈ p.2, σ m j ∉ p.1}
  have : l.NeBot := iInf_neBot_of_directed'
    (fun p q => ⟨(p.1 ∪ q.1, p.2 ∪ q.2),
      principal_mono.2 fun _ hm j hj hjI =>
        hm j (Finset.mem_union_left _ hj) (Finset.mem_union_left _ hjI),
      principal_mono.2 fun _ hm j hj hjI =>
        hm j (Finset.mem_union_right _ hj) (Finset.mem_union_right _ hjI)⟩)
    fun p => principal_neBot_iff.2 (hmove p.1 p.2)
  exact (mixingAlong_infinitePi_const_of_reindex (l := l) hσ hsmul
    fun I J => mem_iInf_of_mem (I, J) (mem_principal_self _)).weakMixingSMul

end Reindex

section Group

variable {Γ : Type*} [Group Γ] [MulAction Γ ι]

omit [MeasurableSpace S] in
/-- The Bernoulli action reindexes coordinates: `g • x = x ∘ (g⁻¹ • ·)`. This is the defining
equation of `arrowAction`, so it holds by `rfl`; Mathlib's simps lemma `arrowAction_smul` is stated
with a bare `SMul.smul` and does not rewrite `g • x`. -/
private theorem arrowAction_smul_eq_comp (g : Γ) (x : ι → S) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    g • x = x ∘ (g⁻¹ • ·) :=
  rfl

/-- If `g` moves `I` off `J`, then `g⁻¹` moves `J` off `I`. -/
private theorem forall_inv_smul_notMem {g : Γ} {I J : Finset ι} (hg : ∀ i ∈ I, g • i ∉ J) :
    ∀ j ∈ J, g⁻¹ • j ∉ I :=
  fun j hj hjI => hg _ hjI (by simpa using hj)

/-- **Bernoulli actions are mixing.** Let a group `Γ` act on `ι` and on configurations by
`(g • x) i = x (g⁻¹ • i)` (Mathlib's `arrowAction`). If, along a filter `l` on `Γ`, every finite
set of indices is eventually moved off every finite set, then this action is mixing along `l` for
the Bernoulli measure `ν^{⊗ι}`. -/
theorem mixingAlong_arrowAction_infinitePi_const {l : Filter Γ}
    (hl : ∀ F Λ : Finset ι, ∀ᶠ g in l, ∀ i ∈ F, g • i ∉ Λ) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    MixingAlong Γ (ι → S) (Measure.infinitePi fun _ => ν) l := by
  let := arrowAction (G := Γ) (A := ι) (B := S)
  exact mixingAlong_infinitePi_const_of_reindex (σ := fun g i => g⁻¹ • i)
    (fun g => MulAction.injective g⁻¹) arrowAction_smul_eq_comp
    fun I J => (hl I J).mono fun _ => forall_inv_smul_notMem

/-- **Bernoulli actions are weakly mixing.** If every finite set of indices can be moved off every
finite set by some element of `Γ`, then the Bernoulli action `(g • x) i = x (g⁻¹ • i)` is weakly
mixing for `ν^{⊗ι}`. -/
theorem weakMixingSMul_arrowAction_infinitePi_const
    (hmove : ∀ F Λ : Finset ι, ∃ g : Γ, ∀ i ∈ F, g • i ∉ Λ) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    WeakMixingSMul Γ (ι → S) (Measure.infinitePi fun _ => ν) := by
  let := arrowAction (G := Γ) (A := ι) (B := S)
  exact weakMixingSMul_infinitePi_const_of_reindex (σ := fun g i => g⁻¹ • i)
    (fun g => MulAction.injective g⁻¹) arrowAction_smul_eq_comp
    fun I J => (hmove I J).imp fun _ => forall_inv_smul_notMem

/-- **Bernoulli actions of proper actions are mixing along `cofinite`.** If `Γ` acts properly on
`ι` (for finite `F, F' ⊆ ι`, only finitely many `g` move a point of `F` into `F'`), then the
Bernoulli action `arrowAction` is mixing along `cofinite` for `ν^{⊗ι}`. -/
theorem mixingAlong_arrowAction_infinitePi_const_of_proper
    (hproper : ∀ F F' : Finset ι, {g : Γ | ∃ i ∈ F, g • i ∈ F'}.Finite) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    MixingAlong Γ (ι → S) (Measure.infinitePi fun _ => ν) cofinite :=
  mixingAlong_arrowAction_infinitePi_const
    (eventually_cofinite_forall_smul_notMem_of_proper hproper)

/-- **Bernoulli actions of proper actions of infinite groups are weakly mixing.** If an infinite
group `Γ` acts properly on `ι`, then the Bernoulli action `arrowAction` is weakly mixing for
`ν^{⊗ι}`. -/
theorem weakMixingSMul_arrowAction_infinitePi_const_of_proper [Infinite Γ]
    (hproper : ∀ F F' : Finset ι, {g : Γ | ∃ i ∈ F, g • i ∈ F'}.Finite) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    WeakMixingSMul Γ (ι → S) (Measure.infinitePi fun _ => ν) :=
  weakMixingSMul_arrowAction_infinitePi_const (exists_forall_smul_notMem_of_proper hproper)

/-- **The Bernoulli action of a group is mixing along `cofinite`.** For a probability measure `ν`
on `S`, the action `(g • x) h = x (g⁻¹ * h)` of a group `Γ` on `Γ → S` is mixing along `cofinite`
for the Bernoulli measure `ν^{⊗Γ}`. -/
theorem mixingAlong_arrowAction_self_infinitePi_const :
    letI := arrowAction (G := Γ) (A := Γ) (B := S)
    MixingAlong Γ (Γ → S) (Measure.infinitePi fun _ => ν) cofinite :=
  mixingAlong_arrowAction_infinitePi_const_of_proper
    (finite_setOf_exists_smul_mem_of_injective fun i => mul_left_injective i)

/-- **The Bernoulli action of an infinite group is weakly mixing.** For a probability measure `ν`
on `S`, the action `(g • x) h = x (g⁻¹ * h)` of an infinite group `Γ` on `Γ → S` is weakly mixing
for the Bernoulli measure `ν^{⊗Γ}`. -/
theorem weakMixingSMul_arrowAction_self_infinitePi_const [Infinite Γ] :
    letI := arrowAction (G := Γ) (A := Γ) (B := S)
    WeakMixingSMul Γ (Γ → S) (Measure.infinitePi fun _ => ν) :=
  weakMixingSMul_arrowAction_infinitePi_const_of_proper
    (finite_setOf_exists_smul_mem_of_injective fun i => mul_left_injective i)

end Group

section Multiplicative

variable {Λ : Type*} [AddGroup Λ]

/-- **The Bernoulli action of an additive group is mixing along `cofinite`.** For an additive
group `Λ` acting on itself by translation, and a probability measure `ν` on `S`, the action
`(g • x) n = x (-toAdd g + n)` of `Multiplicative Λ` on `Λ → S` is mixing along `cofinite` for
`ν^{⊗Λ}`. -/
theorem mixingAlong_arrowAction_multiplicative_infinitePi_const :
    letI := arrowAction (G := Multiplicative Λ) (A := Λ) (B := S)
    MixingAlong (Multiplicative Λ) (Λ → S) (Measure.infinitePi fun _ => ν) cofinite :=
  mixingAlong_arrowAction_infinitePi_const_of_proper finite_setOf_exists_multiplicative_smul_mem

/-- **The Bernoulli action of an infinite additive group is weakly mixing.** For an infinite
additive group `Λ` acting on itself by translation, and a probability measure `ν` on `S`, the
action `(g • x) n = x (-toAdd g + n)` of `Multiplicative Λ` on `Λ → S` is weakly mixing for
`ν^{⊗Λ}`. -/
theorem weakMixingSMul_arrowAction_multiplicative_infinitePi_const [Infinite Λ] :
    letI := arrowAction (G := Multiplicative Λ) (A := Λ) (B := S)
    WeakMixingSMul (Multiplicative Λ) (Λ → S) (Measure.infinitePi fun _ => ν) :=
  weakMixingSMul_arrowAction_infinitePi_const_of_proper finite_setOf_exists_multiplicative_smul_mem

end Multiplicative

end Probability

end TauCeti

namespace MeasureTheory.Measure

section OneSided

open TauCeti.Probability

variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
/-- Translation by `n` eventually moves every finite set of natural numbers off every finite
set. -/
private theorem eventually_forall_add_notMem_nat (I J : Finset ℕ) :
    ∀ᶠ n : IterateMulAct (shift α) in Filter.map IterateMulAct.mk atTop,
      ∀ j ∈ J, j + n.val ∉ I := by
  rw [eventually_map]
  filter_upwards [eventually_gt_atTop (I.sup id)] with n hn j _ hjI
  have := Finset.le_sup (f := id) hjI
  simp only [id] at this
  omega

omit [MeasurableSpace α] in
/-- The `n`th iterate of the one-sided shift reindexes coordinates by `k ↦ k + n`. -/
private theorem iterateMulAct_shift_smul_eq_comp (n : IterateMulAct (shift α)) (x : ℕ → α) :
    n • x = x ∘ fun k => k + n.val := by
  obtain ⟨n⟩ := n
  ext k
  simp only [IterateMulAct.mk_smul, shift_iterate_apply, Function.comp_apply]

/-- **The one-sided Bernoulli shift is mixing.** For a probability measure `μ` on `α`, the action
of the iterates of the shift on `ℕ → α` is mixing along `atTop` for the Bernoulli measure
`μ^{⊗ℕ}`. -/
theorem mixingAlong_iterateMulAct_shift_infinitePi_const (μ : Measure α) [IsProbabilityMeasure μ] :
    MixingAlong (IterateMulAct (shift α)) (ℕ → α) (Measure.infinitePi fun _ : ℕ => μ)
      (Filter.map IterateMulAct.mk atTop) :=
  mixingAlong_infinitePi_const_of_reindex (σ := fun n k => k + n.val)
    (fun _ => add_left_injective _) iterateMulAct_shift_smul_eq_comp
    eventually_forall_add_notMem_nat

/-- **The one-sided Bernoulli shift is strongly mixing.** For a probability measure `μ` on `α` and
measurable sets `A`, `B` of one-sided sequences, `μ^{⊗ℕ}(A ∩ shift^[n]⁻¹' B)` tends to
`μ^{⊗ℕ}(A) μ^{⊗ℕ}(B)` as `n → ∞`. -/
theorem tendsto_measureReal_inter_preimage_iterate_shift_infinitePi_const (μ : Measure α)
    [IsProbabilityMeasure μ] {A B : Set (ℕ → α)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => μ).real (A ∩ (shift α)^[n] ⁻¹' B))
      atTop (𝓝 ((Measure.infinitePi fun _ : ℕ => μ).real A *
        (Measure.infinitePi fun _ : ℕ => μ).real B)) :=
  mixingAlong_iterateMulAct_iff.1 (mixingAlong_iterateMulAct_shift_infinitePi_const μ) hA hB

/-- **The one-sided Bernoulli shift is weakly mixing.** For a probability measure `μ` on `α`, the
action of the iterates of the shift on `ℕ → α` is weakly mixing for `μ^{⊗ℕ}`. -/
theorem weakMixingSMul_iterateMulAct_shift_infinitePi_const (μ : Measure α)
    [IsProbabilityMeasure μ] :
    WeakMixingSMul (IterateMulAct (shift α)) (ℕ → α) (Measure.infinitePi fun _ : ℕ => μ) :=
  weakMixingSMul_infinitePi_const_of_reindex (σ := fun n k => k + n.val)
    (fun _ => add_left_injective _) iterateMulAct_shift_smul_eq_comp
    fun I J => (eventually_forall_add_notMem_nat I J).exists

end OneSided

section TwoSided

open SymbolicDynamics.FullShift TauCeti.Probability

variable {A : Type*} [MeasurableSpace A]

omit [MeasurableSpace A] in
/-- Translation by `n` eventually moves every finite set of integers off every finite set. -/
private theorem eventually_forall_add_notMem_int (I J : Finset ℤ) :
    ∀ᶠ n : IterateMulAct (shift (A := A) (1 : ℤ)) in Filter.map IterateMulAct.mk atTop,
      ∀ j ∈ J, (n.val : ℤ) + j ∉ I := by
  rw [eventually_map, ← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  refine ((finite_setOf_exists_multiplicative_smul_mem J I).preimage
    (Multiplicative.ofAdd.injective.comp Nat.cast_injective).injOn).subset fun n hn => ?_
  -- `Multiplicative ℤ` acts on `ℤ` by translation: `ofAdd a • b = a + b`.
  simpa only [mem_preimage, Function.comp_apply, mem_ofPred_eq, ofAdd_smul, vadd_eq_add,
    not_forall, not_not, exists_prop] using hn

omit [MeasurableSpace A] in
/-- The `n`th iterate of the two-sided shift `shift 1` reindexes coordinates by `k ↦ n + k`. -/
private theorem iterateMulAct_shift_one_smul_eq_comp
    (n : IterateMulAct (shift (A := A) (1 : ℤ))) (x : ℤ → A) :
    n • x = x ∘ fun k => (n.val : ℤ) + k := by
  obtain ⟨n⟩ := n
  ext k
  simp only [IterateMulAct.mk_smul, SymbolicDynamics.FullShift.shift_iterate, Int.nsmul_eq_mul,
    mul_one, SymbolicDynamics.FullShift.shift_apply, Function.comp_apply]

/-- **The two-sided Bernoulli shift is mixing.** For a probability measure `p` on `A`, the action
of the iterates of the shift `x ↦ (n ↦ x (1 + n))` on `ℤ → A` is mixing along `atTop` for the
Bernoulli measure `p^{⊗ℤ}`. -/
theorem mixingAlong_iterateMulAct_shift_one_infinitePi_const (p : Measure A)
    [IsProbabilityMeasure p] :
    MixingAlong (IterateMulAct (shift (A := A) (1 : ℤ))) (ℤ → A)
      (Measure.infinitePi fun _ : ℤ => p) (Filter.map IterateMulAct.mk atTop) :=
  mixingAlong_infinitePi_const_of_reindex (σ := fun n k => (n.val : ℤ) + k)
    (fun _ => add_right_injective _) iterateMulAct_shift_one_smul_eq_comp
    eventually_forall_add_notMem_int

/-- **The two-sided Bernoulli shift is strongly mixing.** For a probability measure `p` on `A` and
measurable sets `B`, `C` of two-sided sequences, `p^{⊗ℤ}(B ∩ (shift 1)^[n]⁻¹' C)` tends to
`p^{⊗ℤ}(B) p^{⊗ℤ}(C)` as `n → ∞`. -/
theorem tendsto_measureReal_inter_preimage_iterate_shift_one_infinitePi_const (p : Measure A)
    [IsProbabilityMeasure p] {B C : Set (ℤ → A)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Tendsto (fun n : ℕ =>
        (Measure.infinitePi fun _ : ℤ => p).real (B ∩ (shift (A := A) (1 : ℤ))^[n] ⁻¹' C))
      atTop (𝓝 ((Measure.infinitePi fun _ : ℤ => p).real B *
        (Measure.infinitePi fun _ : ℤ => p).real C)) :=
  mixingAlong_iterateMulAct_iff.1 (mixingAlong_iterateMulAct_shift_one_infinitePi_const p) hB hC

/-- **The two-sided Bernoulli shift is weakly mixing.** For a probability measure `p` on `A`, the
action of the iterates of the shift `x ↦ (n ↦ x (1 + n))` on `ℤ → A` is weakly mixing for
`p^{⊗ℤ}`. -/
theorem weakMixingSMul_iterateMulAct_shift_one_infinitePi_const (p : Measure A)
    [IsProbabilityMeasure p] :
    WeakMixingSMul (IterateMulAct (shift (A := A) (1 : ℤ))) (ℤ → A)
      (Measure.infinitePi fun _ : ℤ => p) :=
  weakMixingSMul_infinitePi_const_of_reindex (σ := fun n k => (n.val : ℤ) + k)
    (fun _ => add_right_injective _) iterateMulAct_shift_one_smul_eq_comp
    fun I J => (eventually_forall_add_notMem_int I J).exists

end TwoSided

end MeasureTheory.Measure
