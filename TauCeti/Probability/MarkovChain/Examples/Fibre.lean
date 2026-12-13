/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.VectorPartition.MarkovBasis
public import TauCeti.Probability.Kernel.MetropolisHastings
public import TauCeti.Probability.MarkovChain.Invariant
import TauCeti.Probability.Kernel.ClosedClass.Basic
import TauCeti.Probability.Kernel.Invariance

/-!
# Metropolis–Hastings sampling on a fibre

The nonnegative integer solutions of `A x = b` form the fibre `A.vectorPartitions b`.
To sample from this fibre, choose a vector and a sign uniformly, stay put if the proposed
point is infeasible, and otherwise apply the Metropolis–Hastings acceptance rule.
The two signs make the proposal symmetric even when the set of vectors is asymmetric.

* `Matrix.fibreProposal` is the signed proposal kernel. An empty set of vectors gives the
  zero proposal, so the resulting `Matrix.fibreChain` stays put.
* `Matrix.isReversible_fibreChain` gives detailed balance for finite target weights.
* `Matrix.isIrreducible_fibreChain_iff` identifies irreducibility for positive finite weights
  with connectivity inside this one fibre. No condition on other fibres is needed.
* `Matrix.isProbabilityMeasure_and_invariant_fibreChain_iff` identifies the unique invariant
  probability on a nonempty connected fibre with positive weights of finite total mass.

## References

* M. Drton, B. Sturmfels and S. Sullivant, *Lectures on Algebraic Statistics*,
  Algorithm 1.1.13 and Theorem 1.1.14, for the sampler of Diaconis and Sturmfels.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Matrix

variable {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ} {b : κ → ℤ}
  {x y : A.vectorPartitions b} {v : ι → ℤ}

/-- Try to add `v` to a point of the fibre, staying at the current point if the result
is outside the fibre. -/
def fibreStep (A : Matrix κ ι ℤ) {b : κ → ℤ} (x : A.vectorPartitions b) (v : ι → ℤ) :
    A.vectorPartitions b := by
  classical
  exact if h : ∃ y : A.vectorPartitions b, ∀ j, (y.val j : ℤ) = x.val j + v j then
    h.choose else x

/-- A feasible displacement takes the chain to the specified point. -/
theorem fibreStep_eq_of_add (h : ∀ j, (y.val j : ℤ) = x.val j + v j) :
    A.fibreStep x v = y := by
  have hex : ∃ z : A.vectorPartitions b, ∀ j, (z.val j : ℤ) = x.val j + v j := ⟨y, h⟩
  rw [fibreStep, dite_eq_left hex]
  exact Subtype.ext (funext fun j => Int.ofNat_inj.mp ((hex.choose_spec j).trans (h j).symm))

/-- An infeasible displacement leaves the chain at its current point. -/
theorem fibreStep_eq_self_of_not_exists
    (h : ¬ ∃ y : A.vectorPartitions b, ∀ j, (y.val j : ℤ) = x.val j + v j) :
    A.fibreStep x v = x := by
  rw [fibreStep, dite_eq_right h]

@[simp] theorem fibreStep_zero (x : A.vectorPartitions b) : A.fibreStep x 0 = x :=
  fibreStep_eq_of_add fun _ => by simp

/-- A proposed step leaves the point fixed exactly for zero or infeasible displacements. -/
theorem fibreStep_eq_self_iff :
    A.fibreStep x v = x ↔
      v = 0 ∨ ¬ ∃ y : A.vectorPartitions b, ∀ j, (y.val j : ℤ) = x.val j + v j := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hv ⟨y, hy⟩ => hv ?_
    have hyx := (fibreStep_eq_of_add hy).symm.trans h
    subst y
    simpa [funext_iff] using hy
  · rintro (rfl | h)
    · exact fibreStep_zero x
    · exact fibreStep_eq_self_of_not_exists h

/-- Away from the starting point, a proposed step must realize the given displacement. -/
theorem fibreStep_eq_iff_of_ne (hxy : x ≠ y) :
    A.fibreStep x v = y ↔ ∀ j, (y.val j : ℤ) = x.val j + v j := by
  refine ⟨fun h => ?_, fibreStep_eq_of_add⟩
  by_cases hex : ∃ z : A.vectorPartitions b, ∀ j, (z.val j : ℤ) = x.val j + v j
  · rw [← h, fibreStep_eq_of_add hex.choose_spec]
    exact hex.choose_spec
  · exact (hxy ((fibreStep_eq_self_of_not_exists hex).symm.trans h)).elim

/-- A nontrivial step with displacement `-v` reverses a step with displacement `v`. -/
theorem fibreStep_neg_eq_iff_of_ne (hxy : x ≠ y) :
    A.fibreStep x (-v) = y ↔ A.fibreStep y v = x := by
  rw [fibreStep_eq_iff_of_ne hxy, fibreStep_eq_iff_of_ne hxy.symm]
  simp only [Pi.neg_apply, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact forall_congr' fun _ => eq_comm

/-- The proposal chooses a vector of `M` and a sign uniformly. The two summands count both
signs even if they propose the same point. The empty proposal has mass zero. -/
def fibreProposal (A : Matrix κ ι ℤ) (b : κ → ℤ) (M : Finset (ι → ℤ)) :
    Kernel (A.vectorPartitions b) (A.vectorPartitions b) :=
  Kernel.ofFunOfCountable fun x =>
    ((M.card : ℝ≥0∞) * 2)⁻¹ • ∑ m ∈ M,
      (Measure.dirac (A.fibreStep x m) + Measure.dirac (A.fibreStep x (-m)))

variable {M : Finset (ι → ℤ)}

/-- The proposal law is the average of the Dirac masses at the signed steps. -/
theorem fibreProposal_apply (x : A.vectorPartitions b) :
    A.fibreProposal b M x = ((M.card : ℝ≥0∞) * 2)⁻¹ • ∑ m ∈ M,
      (Measure.dirac (A.fibreStep x m) + Measure.dirac (A.fibreStep x (-m))) := (rfl)

@[simp] theorem fibreProposal_empty (A : Matrix κ ι ℤ) (b : κ → ℤ) :
    A.fibreProposal b ∅ = 0 := by
  ext x : 1
  simp [fibreProposal_apply]

/-- A nonempty proposal set gives a probability measure at every point. -/
theorem isMarkovKernel_fibreProposal (A : Matrix κ ι ℤ) (b : κ → ℤ) (hM : M.Nonempty) :
    IsMarkovKernel (A.fibreProposal b M) := by
  refine ⟨fun x => ⟨?_⟩⟩
  have hcard : (M.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.card_pos.ne'
  simp only [fibreProposal_apply, _root_.smul_apply, smul_eq_mul, sum_apply, _root_.add_apply,
    measure_univ, one_add_one_eq_two, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.inv_mul_cancel (mul_ne_zero hcard two_ne_zero) (by finiteness)

/-- The proposal has mass at most one, including for an empty move set. -/
instance instIsFiniteKernelFibreProposal (A : Matrix κ ι ℤ) (b : κ → ℤ) (M : Finset (ι → ℤ)) :
    IsFiniteKernel (A.fibreProposal b M) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun x => ?_⟩⟩
  rcases M.eq_empty_or_nonempty with rfl | hM
  · simp
  · exact ((isMarkovKernel_fibreProposal A b hM).isProbabilityMeasure x).measure_univ.le

/-- Reversing the sign exchanges the proposals between distinct endpoints. -/
theorem fibreProposal_apply_singleton_comm (x y : A.vectorPartitions b) :
    A.fibreProposal b M x {y} = A.fibreProposal b M y {x} := by
  classical
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  simp only [fibreProposal_apply, _root_.smul_apply, smul_eq_mul, sum_apply, _root_.add_apply,
    Measure.dirac_apply, indicator_apply, mem_singleton_iff, Pi.one_apply,
    fibreStep_neg_eq_iff_of_ne hxy, fibreStep_neg_eq_iff_of_ne hxy.symm]
  simp only [add_comm]

/-- The off-diagonal support of the proposal consists exactly of the move steps. -/
theorem fibreProposal_apply_singleton_pos_iff (hxy : x ≠ y) :
    0 < A.fibreProposal b M x {y} ↔ (M : Set (ι → ℤ)).IsMoveStep x.val y.val := by
  classical
  have hfin : (M.card : ℝ≥0∞) * 2 ≠ ∞ := by finiteness
  simp [fibreProposal_apply, sum_apply, ENNReal.inv_pos, hfin,
    Finset.sum_pos_iff, add_pos_iff, indicator_apply, apply_ite (0 < · : ℝ≥0∞ → Prop),
    fibreStep_neg_eq_iff_of_ne hxy, fibreStep_eq_iff_of_ne hxy,
    fibreStep_eq_iff_of_ne hxy.symm, Set.isMoveStep_iff]

/-- The Metropolis–Hastings chain with proposal `A.fibreProposal b M` and target weights `p`
relative to counting measure. -/
def fibreChain (A : Matrix κ ι ℤ) (b : κ → ℤ) (M : Finset (ι → ℤ))
    (p : A.vectorPartitions b → ℝ≥0∞) :
    Kernel (A.vectorPartitions b) (A.vectorPartitions b) :=
  (A.fibreProposal b M).metropolisHastings fun x y =>
    min 1 (p y * A.fibreProposal b M y {x} / (p x * A.fibreProposal b M x {y}))

variable {p : A.vectorPartitions b → ℝ≥0∞}

/-- The acceptance ratio compares the proposed flows in the two directions. -/
theorem fibreChain_def (A : Matrix κ ι ℤ) (b : κ → ℤ) (M : Finset (ι → ℤ))
    (p : A.vectorPartitions b → ℝ≥0∞) :
    A.fibreChain b M p = (A.fibreProposal b M).metropolisHastings fun x y =>
      min 1 (p y * A.fibreProposal b M y {x} / (p x * A.fibreProposal b M x {y})) := (rfl)

@[simp] theorem fibreChain_empty (A : Matrix κ ι ℤ) (b : κ → ℤ)
    (p : A.vectorPartitions b → ℝ≥0∞) : A.fibreChain b ∅ p = Kernel.id := by
  simp [fibreChain_def, Kernel.metropolisHastings_def]

/-- Rejected proposals leave the state unchanged, so the chain always has total mass one. -/
instance instIsMarkovKernelFibreChain (A : Matrix κ ι ℤ) (b : κ → ℤ) (M : Finset (ι → ℤ))
    (p : A.vectorPartitions b → ℝ≥0∞) : IsMarkovKernel (A.fibreChain b M p) := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · rw [fibreChain_empty]
    infer_instance
  · let := isMarkovKernel_fibreProposal A b hM
    rw [fibreChain_def]
    exact Kernel.isMarkovKernel_metropolisHastings _ fun _ _ => min_le_left _ _

/-- Between distinct states the proposal factors cancel in the acceptance ratio. -/
theorem fibreChain_apply_singleton_of_ne (hxy : x ≠ y) :
    A.fibreChain b M p x {y} = min 1 (p y / p x) * A.fibreProposal b M x {y} := by
  rw [fibreChain_def, Kernel.metropolisHastings_apply_of_not_mem _ _ _
    (measurableSet_singleton _) hxy, Kernel.withDensity_apply' _ (measurable_of_countable _),
    lintegral_singleton, fibreProposal_apply_singleton_comm y x]
  by_cases h : A.fibreProposal b M x {y} = 0
  · simp [h]
  · rw [ENNReal.mul_div_mul_right _ _ h (measure_ne_top _ _)]

/-- At finite weight the flux between distinct points is the proposal mass times the
smaller weight. -/
theorem mul_fibreChain_apply_singleton_of_ne (hxy : x ≠ y) (hx : p x ≠ ∞) :
    p x * A.fibreChain b M p x {y} = min (p x) (p y) * A.fibreProposal b M x {y} := by
  rw [fibreChain_apply_singleton_of_ne hxy, ← mul_assoc]
  rcases eq_or_ne (p x) 0 with h | h
  · simp [h]
  · rw [mul_min, mul_one, ENNReal.mul_div_cancel h hx]

/-- The chain is reversible for the measure of weights `p`, even if some weights vanish or
the fibre is infinite. -/
theorem isReversible_fibreChain (hp : ∀ x, p x ≠ ∞) :
    (A.fibreChain b M p).IsReversible (Measure.count.withDensity p) := by
  refine Kernel.isReversible_iff_singleton.mpr fun x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  simp only [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one]
  rw [mul_fibreChain_apply_singleton_of_ne hxy (hp x),
    mul_fibreChain_apply_singleton_of_ne hxy.symm (hp y),
    min_comm, fibreProposal_apply_singleton_comm x y]

/-- A transition to a distinct point is possible exactly along a move step with finite
starting weight and positive destination weight. -/
theorem fibreChain_apply_singleton_pos_iff (hxy : x ≠ y) :
    0 < A.fibreChain b M p x {y} ↔
      p y ≠ 0 ∧ p x ≠ ∞ ∧ (M : Set (ι → ℤ)).IsMoveStep x.val y.val := by
  rw [fibreChain_apply_singleton_of_ne hxy, ENNReal.mul_pos_iff,
    fibreProposal_apply_singleton_pos_iff hxy, lt_min_iff, ENNReal.div_pos_iff]
  simp only [zero_lt_one, true_and, and_assoc]

/-- The chain cannot leave a connected component of the move graph, for any weights. -/
theorem reflTransGen_isMoveStep_of_reaches_fibreChain
    (h : (A.fibreChain b M p).Reaches x y) :
    Relation.ReflTransGen (fun u v : A.vectorPartitions b =>
      (M : Set (ι → ℤ)).IsMoveStep u.val v.val) x y := by
  let C := {z | Relation.ReflTransGen (fun u v : A.vectorPartitions b =>
    (M : Set (ι → ℤ)).IsMoveStep u.val v.val) x z}
  have hC : (A.fibreChain b M p).IsClosedSet C := by
    rw [Kernel.isClosedSet_def]
    intro u hu
    apply (measure_null_iff_singleton (to_countable Cᶜ)).mpr
    intro v hv
    have huv : u ≠ v := fun he => hv (he ▸ hu)
    by_contra hpos
    exact hv (Relation.ReflTransGen.tail hu
      ((fibreChain_apply_singleton_pos_iff huv).mp (pos_iff_ne_zero.mpr hpos)).2.2)
  exact hC.mem_of_reaches (to_countable C).measurableSet Relation.ReflTransGen.refl h

/-- With positive finite weights, reachability is connectivity by feasible move steps. -/
theorem reaches_fibreChain_iff (hp₀ : ∀ z, p z ≠ 0) (hp : ∀ z, p z ≠ ∞) :
    (A.fibreChain b M p).Reaches x y ↔
      Relation.ReflTransGen (fun u v : A.vectorPartitions b =>
        (M : Set (ι → ℤ)).IsMoveStep u.val v.val) x y := by
  refine ⟨reflTransGen_isMoveStep_of_reaches_fibreChain, fun h => ?_⟩
  induction h with
  | refl => exact Kernel.Reaches.refl _
  | @tail u v _ huv ih =>
    rcases eq_or_ne u v with rfl | hne
    · exact ih
    exact ih.trans (Kernel.reaches_of_pos
      ((fibreChain_apply_singleton_pos_iff hne).mpr ⟨hp₀ v, hp u, huv⟩))

/-- The chain with positive finite weights is irreducible for counting measure exactly
when the signed moves connect this fibre. -/
theorem isIrreducible_fibreChain_iff (hp₀ : ∀ z, p z ≠ 0) (hp : ∀ z, p z ≠ ∞) :
    Kernel.IsIrreducible Measure.count (A.fibreChain b M p) ↔
      ∀ x y : A.vectorPartitions b, Relation.ReflTransGen (fun u v : A.vectorPartitions b =>
        (M : Set (ι → ℤ)).IsMoveStep u.val v.val) x y := by
  simp only [Kernel.isIrreducible_count_iff_forall_reaches, reaches_fibreChain_iff hp₀ hp]

/-- A Markov basis gives an irreducible chain on every fibre for positive finite weights. -/
theorem IsMarkovBasis.isIrreducible_fibreChain (hM : A.IsMarkovBasis M)
    (hp₀ : ∀ z, p z ≠ 0) (hp : ∀ z, p z ≠ ∞) :
    Kernel.IsIrreducible Measure.count (A.fibreChain b M p) :=
  (isIrreducible_fibreChain_iff hp₀ hp).mpr (isMarkovBasis_iff.mp hM b)

variable (hconn : ∀ x y : A.vectorPartitions b,
  Relation.ReflTransGen (fun u v : A.vectorPartitions b =>
    (M : Set (ι → ℤ)).IsMoveStep u.val v.val) x y)

include hconn in
/-- On a connected nonempty fibre with positive weights of finite total mass, the invariant
probability is precisely the normalization of the weight measure. -/
theorem isProbabilityMeasure_and_invariant_fibreChain_iff [Nonempty (A.vectorPartitions b)]
    (hp₀ : ∀ z, p z ≠ 0) (hsum : ∑' z, p z ≠ ∞) (π : Measure (A.vectorPartitions b)) :
    IsProbabilityMeasure π ∧ (A.fibreChain b M p).Invariant π ↔
      π = (∑' z, p z)⁻¹ • Measure.count.withDensity p := by
  have hp := ne_top_of_tsum_ne_top hsum
  have := (isIrreducible_fibreChain_iff hp₀ hp).mpr hconn
  have hinv := (isReversible_fibreChain (M := M) hp).invariant.smul (∑' z, p z)⁻¹
  have hprob : IsProbabilityMeasure ((∑' z, p z)⁻¹ • Measure.count.withDensity p) := by
    obtain ⟨x⟩ := ‹Nonempty (A.vectorPartitions b)›
    have hn : ∑' z, p z ≠ 0 := fun h => hp₀ x (tsum_eq_zero_iff.mp h x)
    constructor
    rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_count, ENNReal.inv_mul_cancel hn hsum]
  constructor
  · rintro ⟨hπ, hπinv⟩
    exact Kernel.invariant_eq_of_isProbabilityMeasure hπinv hinv
  · rintro rfl
    exact ⟨hprob, hinv⟩

include hconn in
/-- On a finite nonempty fibre, connecting moves and positive finite weights give exactly
one invariant probability. -/
theorem existsUnique_invariant_probability_fibreChain [Finite (A.vectorPartitions b)]
    [Nonempty (A.vectorPartitions b)] (hp₀ : ∀ z, p z ≠ 0) (hp : ∀ z, p z ≠ ∞) :
    ∃! π : Measure (A.vectorPartitions b),
      IsProbabilityMeasure π ∧ (A.fibreChain b M p).Invariant π := by
  have := (isIrreducible_fibreChain_iff hp₀ hp).mpr hconn
  exact Kernel.existsUnique_invariant_probability _

end Matrix
