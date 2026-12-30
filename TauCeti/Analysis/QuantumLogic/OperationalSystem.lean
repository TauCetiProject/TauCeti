/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import TauCeti.MeasureTheory.Measure.Real
public import TauCeti.Order.Orthomodular.Probability

/-!
# Operational quantum systems and questions

An *operational system* consists of a nonempty type of states `S`, a nonempty type of observables
`O`, and for each pair `(A, α)` a Borel probability measure `outcomeLaw A α` on `ℝ`, subject to:

* separation of observables by states and of states by observables;
* closure under measurable real post-processing (giving a functorial Borel calculus `borelApply`,
  constant observables, squaring `sq`, complementation `oneSub`, and indicators `indicator`);
* closure under countable convex mixtures of states (`mix`);
* existence of least upper bounds for countable pairwise orthogonal sequences of questions,
  together with the orthomodular poset bridge on questions;
* realization of every normalized question-valued Borel measure on `ℝ` by an observable.

A *question* is an observable whose outcome law is supported on `{0, 1}` in every state
(`OperationalSystem.IsQuestion`). By `MeasureTheory.Measure.map_sq_eq_self_iff_pair_zero_one`,
questions are precisely the idempotent observables (`OperationalSystem.isQuestion_iff_sq_eq`).
The type `OperationalSystem.Question` forms a nontrivial σ-orthomodular poset.

The main result is `OperationalSystem.stateEval_hasSum_of_pairwise_isOrtho`: each state
evaluation `q ↦ outcomeLaw q.val α {1}` is automatically countably additive on pairwise orthogonal
sequences of questions (bundled as `OperationalSystem.stateEvalProb`). This is derived from
countable additivity of outcome laws, Borel functional calculus, and realization of discrete
question-valued measures built via `OrthomodularBorelMeasure.ofPairwiseOrtho`.

We also construct `OperationalSystem.ofLogic` from any σ-orthomodular poset equipped
with a nonempty, full, countably convex family of probabilities, and instantiate it on `Set Bool`
(`OperationalSystem.boolSystem`) as a concrete nontrivial witness.

## References

* G. W. Mackey, *Mathematical Foundations of Quantum Mechanics*, W. A. Benjamin, 1963, Chapter 2.
* V. S. Varadarajan, *Geometry of Quantum Theory*, 2nd ed., Springer, 1985.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- An operational system with states `S` and observables `O`, determined solely by its family
of Borel probability outcome laws `outcomeLaw A α` on `ℝ`. -/
structure OperationalSystem (S O : Type*) where
  /-- The outcome probability measure of observable `A` in state `α`. -/
  outcomeLaw : O → S → Measure ℝ
  /-- There is at least one state. -/
  nonempty_state : Nonempty S
  /-- There is at least one observable. -/
  nonempty_observable : Nonempty O
  /-- Every outcome law is a Borel probability measure. -/
  isProbabilityMeasure : ∀ A α, IsProbabilityMeasure (outcomeLaw A α)
  /-- Observables are separated by their outcome laws across all states. -/
  observable_sep : ∀ A B, (∀ α, outcomeLaw A α = outcomeLaw B α) → A = B
  /-- States are separated by their outcome laws across all observables. -/
  state_sep : ∀ α β, (∀ A, outcomeLaw A α = outcomeLaw A β) → α = β
  /-- Closure under measurable real post-processing. -/
  exists_borelApply :
    ∀ (f : ℝ → ℝ), Measurable f → ∀ A : O, ∃ B : O, ∀ α, outcomeLaw B α = (outcomeLaw A α).map f
  /-- Closure under countable convex mixtures of states. -/
  exists_mix :
    ∀ (α : ℕ → S) (t : ℕ → ℝ≥0∞), ∑' i, t i = 1 →
      ∃ β : S, ∀ A, outcomeLaw A β = Measure.sum fun i ↦ t i • outcomeLaw A (α i)
  /-- Every countable pairwise orthogonal sequence of questions has a least upper bound among
  questions. -/
  exists_question_lub_of_pairwise_ortho :
    ∀ q : ℕ → O,
      (∀ n α, outcomeLaw (q n) α {0, 1} = 1) →
      Pairwise (fun i j ↦ ∀ α, outcomeLaw (q i) α {1} + outcomeLaw (q j) α {1} ≤ 1) →
      ∃ s : O, (∀ α, outcomeLaw s α {0, 1} = 1) ∧
        (∀ n α, outcomeLaw (q n) α {1} ≤ outcomeLaw s α {1}) ∧
        (∀ u : O, (∀ α, outcomeLaw u α {0, 1} = 1) →
          (∀ n α, outcomeLaw (q n) α {1} ≤ outcomeLaw u α {1}) →
          ∀ α, outcomeLaw s α {1} ≤ outcomeLaw u α {1})
  /-- Every question lying above both `q` and its complement `1 - q` has probability `1` in
  every state. -/
  question_compl_lub :
    ∀ q q' u : O,
      (∀ α, outcomeLaw q α {0, 1} = 1) →
      (∀ α, outcomeLaw q' α = (outcomeLaw q α).map (fun x ↦ 1 - x)) →
      (∀ α, outcomeLaw u α {0, 1} = 1) →
      (∀ α, outcomeLaw q α {1} ≤ outcomeLaw u α {1}) →
      (∀ α, outcomeLaw q' α {1} ≤ outcomeLaw u α {1}) →
      ∀ α, outcomeLaw u α {1} = 1
  /-- Orthomodular law on questions: if `q ≤ r` and every question `w ≤ r` orthogonal to `q`
  has probability `0` in every state, then `q = r`. -/
  question_orthomodular :
    ∀ q r : O,
      (∀ α, outcomeLaw q α {0, 1} = 1) →
      (∀ α, outcomeLaw r α {0, 1} = 1) →
      (∀ α, outcomeLaw q α {1} ≤ outcomeLaw r α {1}) →
      (∀ w : O, (∀ α, outcomeLaw w α {0, 1} = 1) →
        (∀ α, outcomeLaw w α {1} ≤ outcomeLaw r α {1}) →
        (∀ α, outcomeLaw w α {1} + outcomeLaw q α {1} ≤ 1) →
        ∀ α, outcomeLaw w α {1} = 0) →
      q = r
  /-- Realization of every normalized question-valued Borel measure on `ℝ` by an observable. -/
  exists_realization :
    ∀ Q : (∀ E : Set ℝ, MeasurableSet E → O),
      (∀ E hE α, outcomeLaw (Q E hE) α {0, 1} = 1) →
      (∀ α, outcomeLaw (Q ∅ MeasurableSet.empty) α {1} = 0) →
      (∀ α, outcomeLaw (Q Set.univ MeasurableSet.univ) α {1} = 1) →
      (∀ E F hE hF, Disjoint E F →
        ∀ α, outcomeLaw (Q E hE) α {1} + outcomeLaw (Q F hF) α {1} ≤ 1) →
      (∀ (E : ℕ → Set ℝ) (hE : ∀ n, MeasurableSet (E n)),
        Pairwise (Function.onFun Disjoint E) →
        (∀ n α, outcomeLaw (Q (E n) (hE n)) α {1} ≤
          outcomeLaw (Q (⋃ n, E n) (MeasurableSet.iUnion hE)) α {1}) ∧
        (∀ u : O, (∀ α, outcomeLaw u α {0, 1} = 1) →
          (∀ n α, outcomeLaw (Q (E n) (hE n)) α {1} ≤ outcomeLaw u α {1}) →
          ∀ α, outcomeLaw (Q (⋃ n, E n) (MeasurableSet.iUnion hE)) α {1} ≤
            outcomeLaw u α {1})) →
      ∃ A : O, ∀ E hE α, outcomeLaw (Q E hE) α =
        (outcomeLaw A α).map (E.indicator fun _ ↦ (1 : ℝ))

attribute [instance] OperationalSystem.isProbabilityMeasure

namespace OperationalSystem

variable {S O : Type*}

@[ext]
theorem ext {sys₁ sys₂ : OperationalSystem S O} (h : sys₁.outcomeLaw = sys₂.outcomeLaw) :
    sys₁ = sys₂ := by
  cases sys₁
  cases sys₂
  cases h
  rfl

/-! ### Borel functional calculus and mixing -/

/-- Apply a measurable real function `f` to an observable `A`. -/
noncomputable def borelApply (sys : OperationalSystem S O) (f : ℝ → ℝ) (hf : Measurable f)
    (A : O) : O :=
  Classical.choose (sys.exists_borelApply f hf A)

@[simp]
theorem outcomeLaw_borelApply (sys : OperationalSystem S O) (f : ℝ → ℝ) (hf : Measurable f)
    (A : O) (α : S) :
    sys.outcomeLaw (sys.borelApply f hf A) α = (sys.outcomeLaw A α).map f :=
  Classical.choose_spec (sys.exists_borelApply f hf A) α

theorem borelApply_eq_iff (sys : OperationalSystem S O) (f : ℝ → ℝ) (hf : Measurable f)
    (A B : O) :
    sys.borelApply f hf A = B ↔ ∀ α, sys.outcomeLaw B α = (sys.outcomeLaw A α).map f := by
  constructor
  · rintro rfl α
    exact sys.outcomeLaw_borelApply f hf A α
  · intro h
    exact sys.observable_sep _ _ fun α ↦ (sys.outcomeLaw_borelApply f hf A α).trans (h α).symm

@[simp]
theorem borelApply_id (sys : OperationalSystem S O) (A : O) :
    sys.borelApply id measurable_id A = A :=
  (sys.borelApply_eq_iff id measurable_id A A).2 fun _ ↦ (Measure.map_id).symm

theorem borelApply_comp (sys : OperationalSystem S O) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (A : O) :
    sys.borelApply (g ∘ f) (hg.comp hf) A = sys.borelApply g hg (sys.borelApply f hf A) := by
  refine (sys.borelApply_eq_iff _ _ _ _).2 fun α ↦ ?_
  rw [sys.outcomeLaw_borelApply, sys.outcomeLaw_borelApply, Measure.map_map hg hf]

/-- The constant observable taking the real value `c` with certainty in every state. -/
noncomputable def constObservable (sys : OperationalSystem S O) (c : ℝ) : O :=
  sys.borelApply (fun _ ↦ c) measurable_const (Classical.choice sys.nonempty_observable)

@[simp]
theorem outcomeLaw_constObservable (sys : OperationalSystem S O) (c : ℝ) (α : S) :
    sys.outcomeLaw (sys.constObservable c) α = Measure.dirac c := by
  rw [constObservable, sys.outcomeLaw_borelApply, Measure.map_const, measure_univ, one_smul]

theorem borelApply_const (sys : OperationalSystem S O) (c : ℝ) (A : O) :
    sys.borelApply (fun _ ↦ c) measurable_const A = sys.constObservable c :=
  (sys.borelApply_eq_iff _ _ _ _).2 fun α ↦ by
    rw [sys.outcomeLaw_constObservable, Measure.map_const, measure_univ, one_smul]

/-- The square observable `A² = (x ↦ x²)(A)`. -/
noncomputable def sq (sys : OperationalSystem S O) (A : O) : O :=
  sys.borelApply (fun x ↦ x ^ 2) (measurable_id.pow_const 2) A

@[simp]
theorem outcomeLaw_sq (sys : OperationalSystem S O) (A : O) (α : S) :
    sys.outcomeLaw (sys.sq A) α = (sys.outcomeLaw A α).map (fun x ↦ x ^ 2) :=
  sys.outcomeLaw_borelApply _ _ A α

/-- The complementary observable `1 - A`. -/
noncomputable def oneSub (sys : OperationalSystem S O) (A : O) : O :=
  sys.borelApply (fun x ↦ 1 - x) (measurable_const.sub measurable_id) A

@[simp]
theorem outcomeLaw_oneSub (sys : OperationalSystem S O) (A : O) (α : S) :
    sys.outcomeLaw (sys.oneSub A) α = (sys.outcomeLaw A α).map (fun x ↦ 1 - x) :=
  sys.outcomeLaw_borelApply _ _ A α

@[simp]
theorem oneSub_oneSub (sys : OperationalSystem S O) (A : O) :
    sys.oneSub (sys.oneSub A) = A := by
  rw [oneSub, oneSub, ← sys.borelApply_comp]
  have hcomp : ((fun x : ℝ ↦ 1 - x) ∘ fun x : ℝ ↦ 1 - x) = id := by
    funext x
    simp
  simpa only [hcomp] using sys.borelApply_id A

/-- The indicator observable `1_E(A)` for a measurable set `E ⊆ ℝ`. -/
noncomputable def indicator (sys : OperationalSystem S O) (E : Set ℝ) (hE : MeasurableSet E)
    (A : O) : O :=
  sys.borelApply (E.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hE) A

@[simp]
theorem outcomeLaw_indicator (sys : OperationalSystem S O) (E : Set ℝ) (hE : MeasurableSet E)
    (A : O) (α : S) :
    sys.outcomeLaw (sys.indicator E hE A) α =
      (sys.outcomeLaw A α).map (E.indicator fun _ ↦ (1 : ℝ)) :=
  sys.outcomeLaw_borelApply _ _ A α

/-- The countable convex mixture of states `α` with weights `t`. -/
noncomputable def mix (sys : OperationalSystem S O) (α : ℕ → S) (t : ℕ → ℝ≥0∞)
    (ht : ∑' i, t i = 1) : S :=
  Classical.choose (sys.exists_mix α t ht)

@[simp]
theorem outcomeLaw_mix (sys : OperationalSystem S O) (α : ℕ → S) (t : ℕ → ℝ≥0∞)
    (ht : ∑' i, t i = 1) (A : O) :
    sys.outcomeLaw A (sys.mix α t ht) = Measure.sum fun i ↦ t i • sys.outcomeLaw A (α i) :=
  Classical.choose_spec (sys.exists_mix α t ht) A

/-! ### Questions and the idempotence characterization -/

/-- An observable `Q` is a *question* when its outcome law is supported on `{0, 1}` in every
state. -/
def IsQuestion (sys : OperationalSystem S O) (Q : O) : Prop :=
  ∀ α : S, sys.outcomeLaw Q α {0, 1} = 1

/-- In an operational system, an observable is a question if and only if it is idempotent
(`Q² = Q`). -/
theorem isQuestion_iff_sq_eq (sys : OperationalSystem S O) (Q : O) :
    sys.IsQuestion Q ↔ sys.sq Q = Q := by
  constructor
  · intro hQ
    exact sys.observable_sep _ _ fun α ↦ by
      rw [sys.outcomeLaw_sq]
      exact (Measure.map_sq_eq_self_iff_pair_zero_one).2 (hQ α)
  · intro hsq α
    refine (Measure.map_sq_eq_self_iff_pair_zero_one).1 ?_
    rw [← sys.outcomeLaw_sq, hsq]

private theorem measurableSet_pair_zero_one : MeasurableSet ({0, 1} : Set ℝ) :=
  (measurableSet_singleton 0).union (measurableSet_singleton 1)

theorem isQuestion_constObservable_zero (sys : OperationalSystem S O) :
    sys.IsQuestion (sys.constObservable 0) := fun α ↦ by
  rw [sys.outcomeLaw_constObservable, Measure.dirac_apply' _ measurableSet_pair_zero_one]
  simp

theorem isQuestion_constObservable_one (sys : OperationalSystem S O) :
    sys.IsQuestion (sys.constObservable 1) := fun α ↦ by
  rw [sys.outcomeLaw_constObservable, Measure.dirac_apply' _ measurableSet_pair_zero_one]
  simp

theorem isQuestion_oneSub (sys : OperationalSystem S O) {Q : O} (hQ : sys.IsQuestion Q) :
    sys.IsQuestion (sys.oneSub Q) := fun α ↦ by
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' {0, 1} = {0, 1} := by
    ext x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff]
    constructor <;> rintro (h | h) <;> [exact .inr (by linarith); exact .inl (by linarith);
      exact .inr (by linarith); exact .inl (by linarith)]
  rw [sys.outcomeLaw_oneSub, Measure.map_apply (by fun_prop) measurableSet_pair_zero_one,
    hpre, hQ α]

theorem isQuestion_indicator (sys : OperationalSystem S O) (E : Set ℝ) (hE : MeasurableSet E)
    (A : O) : sys.IsQuestion (sys.indicator E hE A) := fun α ↦ by
  have hpre : (E.indicator fun _ ↦ (1 : ℝ)) ⁻¹' {0, 1} = Set.univ := by
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [sys.outcomeLaw_indicator,
    Measure.map_apply (measurable_const.indicator hE) measurableSet_pair_zero_one,
    hpre, measure_univ]

theorem outcomeLaw_question_add_zero_one (sys : OperationalSystem S O) {Q : O}
    (hQ : sys.IsQuestion Q) (α : S) :
    sys.outcomeLaw Q α {0} + sys.outcomeLaw Q α {1} = 1 := by
  have hdisj : Disjoint ({0} : Set ℝ) {1} := by simp
  have hunion : ({0} : Set ℝ) ∪ {1} = {0, 1} := by ext x; simp [or_comm]
  rw [← measure_union hdisj (measurableSet_singleton 1), hunion, hQ α]

theorem outcomeLaw_question_eq_add_dirac (sys : OperationalSystem S O) {Q : O}
    (hQ : sys.IsQuestion Q) (α : S) :
    sys.outcomeLaw Q α =
      sys.outcomeLaw Q α {0} • Measure.dirac 0 + sys.outcomeLaw Q α {1} • Measure.dirac 1 := by
  have hnull : sys.outcomeLaw Q α ({0, 1}ᶜ) = 0 :=
    (prob_compl_eq_zero_iff measurableSet_pair_zero_one).2 (hQ α)
  ext E hE
  have hsplit : E = (E ∩ {0, 1}) ∪ (E ∩ {0, 1}ᶜ) := (inter_union_compl E {0, 1}).symm
  have hEnull : sys.outcomeLaw Q α (E ∩ {0, 1}ᶜ) = 0 :=
    measure_mono_null inter_subset_right hnull
  have hpart : E ∩ {0, 1} = (E ∩ {0}) ∪ (E ∩ {1}) := by ext x; simp [and_or_left]
  have hdisj : Disjoint (E ∩ {0}) (E ∩ {1}) :=
    disjoint_left.2 fun _ h0 h1 ↦ by
      have hx0 : _ = (0 : ℝ) := h0.2
      have hx1 : _ = (1 : ℝ) := h1.2
      norm_num [hx0] at hx1
  calc sys.outcomeLaw Q α E
      = sys.outcomeLaw Q α (E ∩ {0, 1}) + sys.outcomeLaw Q α (E ∩ {0, 1}ᶜ) := by
          conv_lhs => rw [hsplit]
          exact measure_union (disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2)
            (hE.inter measurableSet_pair_zero_one.compl)
    _ = sys.outcomeLaw Q α (E ∩ {0}) + sys.outcomeLaw Q α (E ∩ {1}) := by
          rw [hEnull, add_zero, hpart, measure_union hdisj (hE.inter (measurableSet_singleton 1))]
    _ = (sys.outcomeLaw Q α {0} • (Measure.dirac (0 : ℝ)) +
          sys.outcomeLaw Q α {1} • (Measure.dirac (1 : ℝ))) E := by
          simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
          by_cases h0 : (0 : ℝ) ∈ E <;> by_cases h1 : (1 : ℝ) ∈ E <;> simp [h0, h1]

theorem question_eq_of_forall_apply_one_eq (sys : OperationalSystem S O) {Q R : O}
    (hQ : sys.IsQuestion Q) (hR : sys.IsQuestion R)
    (h : ∀ α, sys.outcomeLaw Q α {1} = sys.outcomeLaw R α {1}) : Q = R := by
  refine sys.observable_sep _ _ fun α ↦ ?_
  have h0 : sys.outcomeLaw Q α {0} = sys.outcomeLaw R α {0} := by
    have hq := sys.outcomeLaw_question_add_zero_one hQ α
    have hr := sys.outcomeLaw_question_add_zero_one hR α
    rw [h α, add_comm] at hq
    rw [add_comm] at hr
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 (hq.trans hr.symm)
  rw [sys.outcomeLaw_question_eq_add_dirac hQ α, sys.outcomeLaw_question_eq_add_dirac hR α,
    h0, h α]

theorem outcomeLaw_oneSub_singleton_one (sys : OperationalSystem S O) {Q : O}
    (hQ : sys.IsQuestion Q) (α : S) :
    sys.outcomeLaw (sys.oneSub Q) α {1} = 1 - sys.outcomeLaw Q α {1} := by
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' {1} = {0} := by ext x; simp [sub_eq_self]
  rw [sys.outcomeLaw_oneSub, Measure.map_apply (by fun_prop) (measurableSet_singleton 1), hpre]
  have hsum := sys.outcomeLaw_question_add_zero_one hQ α
  calc sys.outcomeLaw Q α {0}
      = (sys.outcomeLaw Q α {0} + sys.outcomeLaw Q α {1}) - sys.outcomeLaw Q α {1} := by
          rw [ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
    _ = 1 - sys.outcomeLaw Q α {1} := by rw [hsum]

theorem outcomeLaw_indicator_singleton_one (sys : OperationalSystem S O) (E : Set ℝ)
    (hE : MeasurableSet E) (A : O) (α : S) :
    sys.outcomeLaw (sys.indicator E hE A) α {1} = sys.outcomeLaw A α E := by
  have hpre : (E.indicator fun _ ↦ (1 : ℝ)) ⁻¹' {1} = E := by ext x; simp
  rw [sys.outcomeLaw_indicator, Measure.map_apply (measurable_const.indicator hE)
    (measurableSet_singleton 1), hpre]

/-! ### The σ-orthomodular poset of questions -/

/-- The type of questions of an operational system, bundled as a dedicated structure so that
it carries only the operational order determined by state evaluations. -/
@[ext]
structure Question (sys : OperationalSystem S O) where
  /-- The underlying observable. -/
  val : O
  /-- Proof that `val` is a question in `sys`. -/
  property : sys.IsQuestion val

private theorem question_le_compl_iff (sys : OperationalSystem S O) (q r : sys.Question) :
    (∀ α, sys.outcomeLaw q.val α {1} ≤ sys.outcomeLaw (sys.oneSub r.val) α {1}) ↔
      ∀ α, sys.outcomeLaw q.val α {1} + sys.outcomeLaw r.val α {1} ≤ 1 := by
  refine forall_congr' fun α ↦ ?_
  rw [sys.outcomeLaw_oneSub_singleton_one r.property α]
  exact ENNReal.le_sub_iff_add_le_right (measure_ne_top _ _) prob_le_one

private theorem question_exists_lub_pair (sys : OperationalSystem S O) {q r : sys.Question}
    (hortho : ∀ α, sys.outcomeLaw q.val α {1} ≤ sys.outcomeLaw (sys.oneSub r.val) α {1}) :
    ∃ s : sys.Question,
      (∀ α, sys.outcomeLaw q.val α {1} ≤ sys.outcomeLaw s.val α {1}) ∧
      (∀ α, sys.outcomeLaw r.val α {1} ≤ sys.outcomeLaw s.val α {1}) ∧
      ∀ u : sys.Question,
        (∀ α, sys.outcomeLaw q.val α {1} ≤ sys.outcomeLaw u.val α {1}) →
        (∀ α, sys.outcomeLaw r.val α {1} ≤ sys.outcomeLaw u.val α {1}) →
        ∀ α, sys.outcomeLaw s.val α {1} ≤ sys.outcomeLaw u.val α {1} := by
  let seq : ℕ → O
    | 0 => q.val
    | 1 => r.val
    | _ + 2 => sys.constObservable 0
  have hqseq : ∀ n α, sys.outcomeLaw (seq n) α {0, 1} = 1 := by
    rintro (_ | _ | _) α
    · exact q.property α
    · exact r.property α
    · exact sys.isQuestion_constObservable_zero α
  have hortho' := (question_le_compl_iff sys q r).1 hortho
  have hpair : Pairwise (fun i j ↦
      ∀ α, sys.outcomeLaw (seq i) α {1} + sys.outcomeLaw (seq j) α {1} ≤ 1) := by
    intro i j hij
    match i, j with
    | 0, 1 => exact hortho'
    | 1, 0 => intro α; rw [add_comm]; exact hortho' α
    | 0, _ + 2 | 1, _ + 2 | _ + 2, _ =>
      intro α; simpa [seq, sys.outcomeLaw_constObservable] using
        (prob_le_one (μ := sys.outcomeLaw _ α) (s := {1}))
  obtain ⟨s, hsQ, hs_ge, hs_min⟩ := sys.exists_question_lub_of_pairwise_ortho seq hqseq hpair
  refine ⟨⟨s, hsQ⟩, hs_ge 0, hs_ge 1, fun u hqu hru ↦ hs_min u.val u.property ?_⟩
  rintro (_ | _ | _) α
  · exact hqu α
  · exact hru α
  · simp [seq, sys.outcomeLaw_constObservable]

private theorem question_exists_lub_range (sys : OperationalSystem S O) (q : ℕ → sys.Question)
    (hq : Pairwise fun i j ↦
      ∀ α, sys.outcomeLaw (q i).val α {1} ≤ sys.outcomeLaw (sys.oneSub (q j).val) α {1}) :
    ∃ s : sys.Question,
      (∀ n α, sys.outcomeLaw (q n).val α {1} ≤ sys.outcomeLaw s.val α {1}) ∧
      ∀ u : sys.Question,
        (∀ n α, sys.outcomeLaw (q n).val α {1} ≤ sys.outcomeLaw u.val α {1}) →
        ∀ α, sys.outcomeLaw s.val α {1} ≤ sys.outcomeLaw u.val α {1} := by
  have hpair : Pairwise (fun i j ↦
      ∀ α, sys.outcomeLaw (q i).val α {1} + sys.outcomeLaw (q j).val α {1} ≤ 1) :=
    fun i j hij ↦ (question_le_compl_iff sys (q i) (q j)).1 (hq hij)
  obtain ⟨s, hsQ, hs_ge, hs_min⟩ :=
    sys.exists_question_lub_of_pairwise_ortho (fun n ↦ (q n).val) (fun n ↦ (q n).property) hpair
  exact ⟨⟨s, hsQ⟩, hs_ge, fun u hu ↦ hs_min u.val u.property hu⟩

noncomputable instance instSigmaOrthomodularPosetQuestion (sys : OperationalSystem S O) :
    SigmaOrthomodularPoset sys.Question where
  le q r := ∀ α, sys.outcomeLaw q.val α {1} ≤ sys.outcomeLaw r.val α {1}
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 α := (h1 α).trans (h2 α)
  le_antisymm q r h1 h2 :=
    Question.ext (sys.question_eq_of_forall_apply_one_eq q.property r.property
      fun α ↦ le_antisymm (h1 α) (h2 α))
  bot := ⟨sys.constObservable 0, sys.isQuestion_constObservable_zero⟩
  top := ⟨sys.constObservable 1, sys.isQuestion_constObservable_one⟩
  bot_le q α := by simp [sys.outcomeLaw_constObservable]
  le_top q α := by
    simpa [sys.outcomeLaw_constObservable] using
      (prob_le_one (μ := sys.outcomeLaw q.val α) (s := {1}))
  compl q := ⟨sys.oneSub q.val, sys.isQuestion_oneSub q.property⟩
  compl_compl q := Question.ext (sys.oneSub_oneSub q.val)
  compl_anti {q r} hqr α := by
    simp only
    rw [sys.outcomeLaw_oneSub_singleton_one r.property α,
      sys.outcomeLaw_oneSub_singleton_one q.property α]
    exact tsub_le_tsub_left (hqr α) 1
  isLUB_pair_compl q := by
    refine ⟨?_, fun u hu α ↦ ?_⟩
    · rintro x (hx | hx) α
      · rw [hx]
        simpa [sys.outcomeLaw_constObservable] using
          (prob_le_one (μ := sys.outcomeLaw q.val α) (s := {1}))
      · rw [hx]
        simpa [sys.outcomeLaw_constObservable] using
          (prob_le_one (μ := sys.outcomeLaw (sys.oneSub q.val) α) (s := {1}))
    · have h1 := sys.question_compl_lub q.val (sys.oneSub q.val) u.val q.property
        (fun β ↦ sys.outcomeLaw_oneSub q.val β) u.property
        (hu (Set.mem_insert q _)) (hu (Set.mem_insert_of_mem q rfl)) α
      simp [sys.outcomeLaw_constObservable, h1]
  exists_isLUB_pair_of_isOrtho {q r} hortho := by
    obtain ⟨s, hqs, hrs, hmin⟩ := question_exists_lub_pair sys hortho
    exact ⟨s, by rintro _ (rfl | rfl) <;> assumption,
      fun u hu ↦ hmin u (hu (Set.mem_insert q _)) (hu (Set.mem_insert_of_mem q rfl))⟩
  eq_of_le_of_isGLB_compl_bot {q r} hqr hglb := by
    refine Question.ext (sys.question_orthomodular q.val r.val q.property r.property hqr ?_)
    intro w hw hwr hortho α
    have hwb := @hglb.2 ⟨w, hw⟩ fun x hx ↦ by
      rcases hx with hx | hx
      · rw [hx]; exact hwr
      · rw [hx]; exact (question_le_compl_iff sys ⟨w, hw⟩ q).2 hortho
    simpa [sys.outcomeLaw_constObservable] using hwb α
  exists_isLUB_range_of_pairwise_isOrtho q hq := by
    obtain ⟨s, hs_ge, hs_min⟩ := question_exists_lub_range sys q (fun _ _ hij ↦ hq hij)
    exact ⟨s, by rintro _ ⟨n, rfl⟩; exact hs_ge n, fun u hu ↦ hs_min u fun n ↦ hu ⟨n, rfl⟩⟩

theorem question_le_iff (sys : OperationalSystem S O) {q r : sys.Question} :
    q ≤ r ↔ ∀ α, sys.outcomeLaw q.val α {1} ≤ sys.outcomeLaw r.val α {1} :=
  Iff.rfl

theorem question_bot_val (sys : OperationalSystem S O) :
    (⊥ : sys.Question).val = sys.constObservable 0 :=
  (rfl)

theorem question_top_val (sys : OperationalSystem S O) :
    (⊤ : sys.Question).val = sys.constObservable 1 :=
  (rfl)

theorem question_compl_val (sys : OperationalSystem S O) (q : sys.Question) :
    (qᶜ).val = sys.oneSub q.val :=
  (rfl)

instance (sys : OperationalSystem S O) : Nontrivial sys.Question := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  let α := Classical.choice sys.nonempty_state
  have := congrArg (fun q : sys.Question ↦ sys.outcomeLaw q.val α {1}) h
  rw [sys.question_bot_val, sys.question_top_val] at this
  simp [sys.outcomeLaw_constObservable] at this

/-- Unique realization of a normalized question-valued Borel measure on `ℝ` by an observable. -/
theorem existsUnique_realization (sys : OperationalSystem S O)
    (L : OrthomodularBorelMeasure sys.Question) :
    ∃! A : O, ∀ E hE, (L.apply E hE).val = sys.indicator E hE A := by
  have hreal := sys.exists_realization (fun E hE ↦ (L.apply E hE).val)
    (fun E hE ↦ (L.apply E hE).property)
    (fun α ↦ by
      rw [L.apply_empty, sys.question_bot_val]
      simp [sys.outcomeLaw_constObservable])
    (fun α ↦ by
      rw [L.apply_univ, sys.question_top_val]
      simp [sys.outcomeLaw_constObservable])
    (fun E F hE hF hdisj ↦ by
      have hle := (isOrtho_def.1 (L.isOrtho_of_disjoint hE hF hdisj))
      rw [sys.question_le_iff, sys.question_compl_val] at hle
      exact (question_le_compl_iff sys _ _).1 hle)
    (fun E hE hdisj ↦ by
      have hlub := L.isLUB_iUnion E hE hdisj
      refine ⟨fun n ↦ sys.question_le_iff.1 (hlub.1 ⟨n, rfl⟩), fun u hu hle ↦ ?_⟩
      have hub : (⟨u, hu⟩ : sys.Question) ∈
          upperBounds (Set.range fun n ↦ L.apply (E n) (hE n)) := by
        rintro _ ⟨n, rfl⟩
        exact sys.question_le_iff.2 (hle n)
      exact sys.question_le_iff.1 (hlub.2 hub))
  obtain ⟨A, hA⟩ := hreal
  have hAeq : ∀ E hE, (L.apply E hE).val = sys.indicator E hE A := fun E hE ↦
    sys.observable_sep _ _ fun α ↦ by rw [hA E hE α, sys.outcomeLaw_indicator]
  refine ⟨A, hAeq, fun B hB ↦ sys.observable_sep _ _ fun α ↦ ?_⟩
  ext E hE
  have hAB : sys.indicator E hE B = sys.indicator E hE A := (hB E hE).symm.trans (hAeq E hE)
  rw [← sys.outcomeLaw_indicator_singleton_one E hE B α,
    ← sys.outcomeLaw_indicator_singleton_one E hE A α, hAB]

/-! ### Derived countable additivity of state evaluations -/

/-- Evaluate state `α` on question `q` as the probability of outcome `1`. -/
def stateEval (sys : OperationalSystem S O) (α : S) (q : sys.Question) : ℝ≥0∞ :=
  sys.outcomeLaw q.val α {1}

theorem stateEval_def (sys : OperationalSystem S O) (α : S) (q : sys.Question) :
    sys.stateEval α q = sys.outcomeLaw q.val α {1} :=
  (rfl)

/-- **Derived countable additivity of state evaluations.** In any operational system satisfying
the orthomodular bridge on questions, every state evaluation `q ↦ outcomeLaw q.val α {1}` is
countably additive on pairwise orthogonal sequences of questions. -/
theorem stateEval_hasSum_of_pairwise_isOrtho (sys : OperationalSystem S O) (α : S)
    {q : ℕ → sys.Question} (hq : Pairwise (Function.onFun IsOrtho q))
    {s : sys.Question} (hs : IsLUB (Set.range q) s) :
    HasSum (fun n ↦ sys.stateEval α (q n)) (sys.stateEval α s) := by
  let r : ℕ → sys.Question
    | 0 => sᶜ
    | n + 1 => q n
  obtain ⟨hr, htop, hrange⟩ :=
    OrthomodularBorelMeasure.ofPairwiseOrtho_apply_range_succ q hq hs
  let L : OrthomodularBorelMeasure sys.Question :=
    OrthomodularBorelMeasure.ofPairwiseOrtho r hr htop
  obtain ⟨A, hA, -⟩ := sys.existsUnique_realization L
  have heval (E : Set ℝ) (hE : MeasurableSet E) :
      sys.stateEval α (L.apply E hE) = sys.outcomeLaw A α E := by
    rw [stateEval_def, hA E hE, sys.outcomeLaw_indicator_singleton_one E hE A α]
  let E : ℕ → Set ℝ := fun n ↦ {((n + 1 : ℕ) : ℝ)}
  have hE : ∀ n, MeasurableSet (E n) := fun _ ↦ measurableSet_singleton _
  have hdisj : Pairwise (Function.onFun Disjoint E) := fun _ _ hij ↦ by
    simp [E, Function.onFun, Nat.cast_inj, hij]
  have hunion : (⋃ n, E n) = Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) := by
    ext x; simp [E, eq_comm]
  have hsum : ∑' n, sys.outcomeLaw A α (E n) = sys.outcomeLaw A α (⋃ n, E n) :=
    (measure_iUnion hdisj hE).symm
  have hterm (n : ℕ) : sys.outcomeLaw A α (E n) = sys.stateEval α (q n) := by
    rw [← heval (E n) (hE n)]
    congr 1
    exact OrthomodularBorelMeasure.ofPairwiseOrtho_apply_natCast r hr htop (n + 1)
  have htot : sys.outcomeLaw A α (⋃ n, E n) = sys.stateEval α s := by
    rw [← heval (⋃ n, E n) (MeasurableSet.iUnion hE)]
    congr 1
    exact (L.apply_congr (MeasurableSet.iUnion hE)
      (Set.countable_range _).measurableSet hunion).trans hrange
  refine CompleteLattice.summable.hasSum_iff.2 ?_
  simp_rw [← hterm, ← htot]
  exact hsum

/-- The state evaluation `q ↦ outcomeLaw q.val α {1}` bundled as a countably additive probability
on `sys.Question`. -/
noncomputable def stateEvalProb (sys : OperationalSystem S O) (α : S) :
    OrthomodularProbability sys.Question where
  toFun := sys.stateEval α
  map_bot' := by
    rw [stateEval_def, sys.question_bot_val]
    simp [sys.outcomeLaw_constObservable]
  map_top' := by
    rw [stateEval_def, sys.question_top_val]
    simp [sys.outcomeLaw_constObservable]
  hasSum_of_pairwise_isOrtho' _ hq _ hs := sys.stateEval_hasSum_of_pairwise_isOrtho α hq hs

@[simp]
theorem stateEvalProb_apply (sys : OperationalSystem S O) (α : S) (q : sys.Question) :
    sys.stateEvalProb α q = sys.outcomeLaw q.val α {1} :=
  (rfl)

/-! ### Construction from a σ-orthomodular poset and a concrete witness -/

private theorem apply_eq_of_inter_pair_zero_one_eq {L : Type*} [SigmaOrthomodularPoset L]
    (J : Set (OrthomodularProbability L))
    (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b)
    (μ : OrthomodularBorelMeasure L)
    (hμ : ∀ m ∈ J, m.toMeasure μ {0, 1} = 1)
    (E F : Set ℝ) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ {0, 1} = F ∩ {0, 1}) : μ.apply E hE = μ.apply F hF := by
  have hmeq (m : OrthomodularProbability L) (hm : m ∈ J) :
      m (μ.apply E hE) = m (μ.apply F hF) := by
    have hnull : m.toMeasure μ ({0, 1}ᶜ) = 0 :=
      (prob_compl_eq_zero_iff measurableSet_pair_zero_one).2 (hμ m hm)
    have hstep (G : Set ℝ) (hG : MeasurableSet G) :
        m.toMeasure μ G = m.toMeasure μ (G ∩ {0, 1}) := by
      have hsplit : G = (G ∩ {0, 1}) ∪ (G ∩ {0, 1}ᶜ) := (inter_union_compl G {0, 1}).symm
      conv_lhs => rw [hsplit]
      rw [measure_union (disjoint_left.2 fun _ (h1 : _ ∈ G ∩ {0, 1}) (h2 : _ ∈ G ∩ {0, 1}ᶜ) ↦
        h2.2 h1.2) (hG.inter measurableSet_pair_zero_one.compl),
        measure_mono_null inter_subset_right hnull, add_zero]
    rw [← m.toMeasure_apply μ hE, ← m.toMeasure_apply μ hF, hstep E hE, hstep F hF, h]
  exact le_antisymm (hfull _ _ fun m hm ↦ (hmeq m hm).le) (hfull _ _ fun m hm ↦ (hmeq m hm).ge)

private theorem eq_binary_of_pair_zero_one {L : Type*} [SigmaOrthomodularPoset L]
    (J : Set (OrthomodularProbability L))
    (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b)
    (μ : OrthomodularBorelMeasure L)
    (hμ : ∀ m ∈ J, m.toMeasure μ {0, 1} = 1) :
    μ = OrthomodularBorelMeasure.binary (μ.apply {1} (measurableSet_singleton 1)) := by
  have h01 : μ.apply {0, 1} measurableSet_pair_zero_one = ⊤ :=
    (apply_eq_of_inter_pair_zero_one_eq J hfull μ hμ {0, 1} Set.univ
      measurableSet_pair_zero_one MeasurableSet.univ (by simp)).trans μ.apply_univ
  have h0 : μ.apply {0} (measurableSet_singleton 0) =
      (μ.apply {1} (measurableSet_singleton 1))ᶜ := by
    have hset : ({0} : Set ℝ) ∩ {0, 1} = ({1}ᶜ : Set ℝ) ∩ {0, 1} := by
      ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff, mem_insert_iff]
      exact ⟨fun ⟨hx, _⟩ ↦ ⟨by rw [hx]; norm_num, .inl hx⟩,
        fun ⟨hne, h⟩ ↦ ⟨h.resolve_right hne, h⟩⟩
    exact (apply_eq_of_inter_pair_zero_one_eq J hfull μ hμ {0} ({1}ᶜ)
      (measurableSet_singleton 0) (measurableSet_singleton 1).compl hset).trans
      (μ.apply_compl (measurableSet_singleton 1))
  ext E hE
  by_cases h1E : (1 : ℝ) ∈ E <;> by_cases h0E : (0 : ℝ) ∈ E
  · rw [OrthomodularBorelMeasure.binary_apply_of_mem_of_mem _ hE h1E h0E]
    refine (apply_eq_of_inter_pair_zero_one_eq J hfull μ hμ E {0, 1}
      hE measurableSet_pair_zero_one ?_).trans h01
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨h, h⟩, fun ⟨h, _⟩ ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
  · rw [OrthomodularBorelMeasure.binary_apply_of_mem_of_notMem _ hE h1E h0E]
    refine apply_eq_of_inter_pair_zero_one_eq J hfull μ hμ E {1} hE (measurableSet_singleton 1) ?_
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨h.resolve_left fun h0 ↦ h0E (h0 ▸ hx), h⟩,
      fun ⟨hx, _⟩ ↦ ⟨hx ▸ h1E, .inr hx⟩⟩
  · rw [OrthomodularBorelMeasure.binary_apply_of_notMem_of_mem _ hE h1E h0E]
    refine (apply_eq_of_inter_pair_zero_one_eq J hfull μ hμ E {0}
      hE (measurableSet_singleton 0) ?_).trans h0
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨h.resolve_right fun h1 ↦ h1E (h1 ▸ hx), h⟩,
      fun ⟨hx, _⟩ ↦ ⟨hx ▸ h0E, .inl hx⟩⟩
  · rw [OrthomodularBorelMeasure.binary_apply_of_notMem_of_notMem _ hE h1E h0E]
    refine (apply_eq_of_inter_pair_zero_one_eq J hfull μ hμ E ∅ hE MeasurableSet.empty ?_).trans
      μ.apply_empty
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, empty_inter,
      mem_empty_iff_false, iff_false, not_and]
    rintro hx (rfl | rfl) <;> contradiction

private theorem prob_apply_zero_add_one {L : Type*} [SigmaOrthomodularPoset L]
    (m : OrthomodularProbability L) (q : OrthomodularBorelMeasure L)
    (hq : m.toMeasure q {0, 1} = 1) :
    m (q.apply {0} (measurableSet_singleton 0)) +
      m (q.apply {1} (measurableSet_singleton 1)) = 1 := by
  have hunion : ({0} : Set ℝ) ∪ {1} = {0, 1} := by ext x; simp [or_comm]
  rw [← m.toMeasure_apply q (measurableSet_singleton 0),
    ← m.toMeasure_apply q (measurableSet_singleton 1),
    ← measure_union (by simp : Disjoint ({0} : Set ℝ) {1}) (measurableSet_singleton 1),
    hunion, hq]

private theorem map_indicator_eq_binary {L : Type*} [SigmaOrthomodularPoset L]
    (A : OrthomodularBorelMeasure L) {E : Set ℝ} (hE : MeasurableSet E) :
    A.map (E.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hE) =
      OrthomodularBorelMeasure.binary (A.apply E hE) := by
  ext F hF
  rw [OrthomodularBorelMeasure.map_apply]
  by_cases h1F : (1 : ℝ) ∈ F <;> by_cases h0F : (0 : ℝ) ∈ F
  · have hpre : (E.indicator fun _ ↦ (1 : ℝ)) ⁻¹' F = Set.univ := by
      ext x; by_cases hx : x ∈ E <;> simp [hx, h1F, h0F]
    rw [OrthomodularBorelMeasure.binary_apply_of_mem_of_mem _ hF h1F h0F]
    exact (A.apply_congr _ MeasurableSet.univ hpre).trans A.apply_univ
  · have hpre : (E.indicator fun _ ↦ (1 : ℝ)) ⁻¹' F = E := by
      ext x; by_cases hx : x ∈ E <;> simp [hx, h1F, h0F]
    rw [OrthomodularBorelMeasure.binary_apply_of_mem_of_notMem _ hF h1F h0F]
    exact A.apply_congr _ hE hpre
  · have hpre : (E.indicator fun _ ↦ (1 : ℝ)) ⁻¹' F = Eᶜ := by
      ext x; by_cases hx : x ∈ E <;> simp [hx, h1F, h0F]
    rw [OrthomodularBorelMeasure.binary_apply_of_notMem_of_mem _ hF h1F h0F]
    exact (A.apply_congr _ hE.compl hpre).trans (A.apply_compl hE)
  · have hpre : (E.indicator fun _ ↦ (1 : ℝ)) ⁻¹' F = ∅ := by
      ext x; by_cases hx : x ∈ E <;> simp [hx, h1F, h0F]
    rw [OrthomodularBorelMeasure.binary_apply_of_notMem_of_notMem _ hF h1F h0F]
    exact (A.apply_congr _ MeasurableSet.empty hpre).trans A.apply_empty

private theorem ofLogic_exists_question_lub {L : Type*} [SigmaOrthomodularPoset L]
    (J : Set (OrthomodularProbability L)) (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b)
    (q : ℕ → OrthomodularBorelMeasure L)
    (hpair : Pairwise fun i j ↦ ∀ α : J,
      (α.val.toMeasure (q i)) {1} + (α.val.toMeasure (q j)) {1} ≤ 1) :
    ∃ s : OrthomodularBorelMeasure L, (∀ α : J, α.val.toMeasure s {0, 1} = 1) ∧
      (∀ n (α : J), α.val.toMeasure (q n) {1} ≤ α.val.toMeasure s {1}) ∧
      (∀ u : OrthomodularBorelMeasure L, (∀ α : J, α.val.toMeasure u {0, 1} = 1) →
        (∀ n (α : J), α.val.toMeasure (q n) {1} ≤ α.val.toMeasure u {1}) →
        ∀ α : J, α.val.toMeasure s {1} ≤ α.val.toMeasure u {1}) := by
  let a : ℕ → L := fun n ↦ (q n).apply {1} (measurableSet_singleton 1)
  have ha : Pairwise (Function.onFun IsOrtho a) := fun i j hij ↦ by
    change IsOrtho (a i) (a j)
    rw [isOrtho_def]
    refine hfull _ _ fun m hm ↦ ?_
    have hsum := hpair hij ⟨m, hm⟩
    rw [m.toMeasure_apply _ (measurableSet_singleton 1),
      m.toMeasure_apply _ (measurableSet_singleton 1)] at hsum
    rw [m.map_compl]
    exact (ENNReal.le_sub_iff_add_le_right (m.map_ne_top _) (m.map_le_one _)).2 hsum
  refine ⟨OrthomodularBorelMeasure.binary (orthoSup a ha),
    fun m ↦ m.val.toMeasure_binary_pair_zero_one _, ?_, ?_⟩
  · intro n m
    rw [m.val.toMeasure_binary_singleton_one, m.val.toMeasure_apply _ (measurableSet_singleton 1)]
    exact m.val.map_mono (le_orthoSup a ha n)
  · intro u _ hle m
    rw [m.val.toMeasure_binary_singleton_one, m.val.toMeasure_apply _ (measurableSet_singleton 1)]
    refine m.val.map_mono ((orthoSup_le_iff ha).2 fun n ↦ hfull _ _ fun m' hm' ↦ ?_)
    simpa only [m'.toMeasure_apply _ (measurableSet_singleton 1)] using hle n ⟨m', hm'⟩

private theorem ofLogic_question_compl_lub {L : Type*} [SigmaOrthomodularPoset L]
    (J : Set (OrthomodularProbability L)) (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b)
    (q q' u : OrthomodularBorelMeasure L)
    (hq : ∀ α : J, α.val.toMeasure q {0, 1} = 1)
    (hq' : ∀ α : J, α.val.toMeasure q' = (α.val.toMeasure q).map (fun x ↦ 1 - x))
    (hqu : ∀ α : J, α.val.toMeasure q {1} ≤ α.val.toMeasure u {1})
    (hq'u : ∀ α : J, α.val.toMeasure q' {1} ≤ α.val.toMeasure u {1}) (m : J) :
    m.val.toMeasure u {1} = 1 := by
  have hm1 : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' {1} = {0} := by ext x; simp [sub_eq_self]
  have hle : q.apply {1} hm1 ≤ u.apply {1} hm1 := hfull _ _ fun m' hm' ↦ by
    simpa only [m'.toMeasure_apply _ hm1] using hqu ⟨m', hm'⟩
  have hle' : (q.apply {1} hm1)ᶜ ≤ u.apply {1} hm1 := hfull _ _ fun m' hm' ↦ by
    have hstep := hq'u ⟨m', hm'⟩
    rw [hq' ⟨m', hm'⟩, Measure.map_apply (by fun_prop) hm1, hpre,
      m'.toMeasure_apply q (measurableSet_singleton 0), m'.toMeasure_apply u hm1] at hstep
    have hsum := prob_apply_zero_add_one m' q (hq ⟨m', hm'⟩)
    rwa [m'.map_compl, ← hsum, ENNReal.add_sub_cancel_right (m'.map_ne_top _)]
  have htop : u.apply {1} hm1 = ⊤ :=
    le_antisymm le_top ((OrthocomplementedPoset.isLUB_pair_compl (q.apply {1} hm1)).2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hle
      · exact hle')
  rw [m.val.toMeasure_apply u hm1, htop, m.val.map_top]

private theorem ofLogic_question_orthomodular {L : Type*} [SigmaOrthomodularPoset L]
    (J : Set (OrthomodularProbability L)) (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b)
    (q r : OrthomodularBorelMeasure L)
    (hq : ∀ α : J, α.val.toMeasure q {0, 1} = 1) (hr : ∀ α : J, α.val.toMeasure r {0, 1} = 1)
    (hqr : ∀ α : J, α.val.toMeasure q {1} ≤ α.val.toMeasure r {1})
    (hortho : ∀ w : OrthomodularBorelMeasure L, (∀ α : J, α.val.toMeasure w {0, 1} = 1) →
      (∀ α : J, α.val.toMeasure w {1} ≤ α.val.toMeasure r {1}) →
      (∀ α : J, α.val.toMeasure w {1} + α.val.toMeasure q {1} ≤ 1) →
      ∀ α : J, α.val.toMeasure w {1} = 0) : q = r := by
  have hm1 : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  have hq_bin := eq_binary_of_pair_zero_one J hfull q fun m hm ↦ hq ⟨m, hm⟩
  have hr_bin := eq_binary_of_pair_zero_one J hfull r fun m hm ↦ hr ⟨m, hm⟩
  have hle : q.apply {1} hm1 ≤ r.apply {1} hm1 := hfull _ _ fun m hm ↦ by
    simpa only [m.toMeasure_apply _ hm1] using hqr ⟨m, hm⟩
  have hglb : IsGLB {r.apply {1} hm1, (q.apply {1} hm1)ᶜ} ⊥ := by
    refine ⟨fun _ _ ↦ bot_le, fun w hw ↦ ?_⟩
    have hw0 := hortho (OrthomodularBorelMeasure.binary w)
      (fun m ↦ m.val.toMeasure_binary_pair_zero_one w)
      (fun m ↦ by
        rw [m.val.toMeasure_binary_singleton_one, m.val.toMeasure_apply r hm1]
        exact m.val.map_mono (hw (Set.mem_insert _ _)))
      (fun m ↦ by
        rw [m.val.toMeasure_binary_singleton_one, m.val.toMeasure_apply q hm1]
        have h := m.val.map_mono (hw (Set.mem_insert_of_mem _ rfl))
        rw [m.val.map_compl] at h
        exact (ENNReal.le_sub_iff_add_le_right (m.val.map_ne_top _) (m.val.map_le_one _)).1 h)
    exact hfull _ _ fun m hm ↦ by
      simpa [m.toMeasure_binary_singleton_one] using (hw0 ⟨m, hm⟩).le
  rw [hq_bin, hr_bin, OrthomodularPoset.eq_of_le_of_isGLB_compl_bot hle hglb]

private theorem ofLogic_exists_realization {L : Type*} [SigmaOrthomodularPoset L]
    (J : Set (OrthomodularProbability L)) (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b)
    (Q : ∀ E : Set ℝ, MeasurableSet E → OrthomodularBorelMeasure L)
    (hLQ : ∀ E hE (α : J), α.val.toMeasure (Q E hE) {0, 1} = 1)
    (hL0 : ∀ α : J, α.val.toMeasure (Q ∅ MeasurableSet.empty) {1} = 0)
    (hL1 : ∀ α : J, α.val.toMeasure (Q Set.univ MeasurableSet.univ) {1} = 1)
    (hLdisj : ∀ E F hE hF, Disjoint E F →
      ∀ α : J, α.val.toMeasure (Q E hE) {1} + α.val.toMeasure (Q F hF) {1} ≤ 1)
    (hLiUnion : ∀ (E : ℕ → Set ℝ) (hE : ∀ n, MeasurableSet (E n)),
      Pairwise (Function.onFun Disjoint E) →
      (∀ n (α : J), α.val.toMeasure (Q (E n) (hE n)) {1} ≤
        α.val.toMeasure (Q (⋃ n, E n) (MeasurableSet.iUnion hE)) {1}) ∧
      (∀ u : OrthomodularBorelMeasure L, (∀ α : J, α.val.toMeasure u {0, 1} = 1) →
        (∀ n (α : J), α.val.toMeasure (Q (E n) (hE n)) {1} ≤ α.val.toMeasure u {1}) →
        ∀ α : J, α.val.toMeasure (Q (⋃ n, E n) (MeasurableSet.iUnion hE)) {1} ≤
          α.val.toMeasure u {1})) :
    ∃ A : OrthomodularBorelMeasure L, ∀ E hE (α : J),
      α.val.toMeasure (Q E hE) = (α.val.toMeasure A).map (E.indicator fun _ ↦ (1 : ℝ)) := by
  have hm1 : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  let A : OrthomodularBorelMeasure L :=
    { apply := fun E hE ↦ (Q E hE).apply {1} hm1
      apply_empty' := le_bot_iff.1 (hfull _ _ fun m hm ↦ by
        simpa only [m.toMeasure_apply _ hm1, m.map_bot] using (hL0 ⟨m, hm⟩).le)
      apply_univ' := top_le_iff.1 (hfull _ _ fun m hm ↦ by
        simpa only [m.toMeasure_apply _ hm1, m.map_top] using (hL1 ⟨m, hm⟩).ge)
      isOrtho_of_disjoint' := fun hE hF hEF ↦ hfull _ _ fun m hm ↦ by
        have hsum := hLdisj _ _ hE hF hEF ⟨m, hm⟩
        rw [m.toMeasure_apply _ hm1, m.toMeasure_apply _ hm1] at hsum
        rw [m.map_compl]
        exact (ENNReal.le_sub_iff_add_le_right (m.map_ne_top _) (m.map_le_one _)).2 hsum
      isLUB_iUnion' := fun E hE hd ↦ by
        obtain ⟨hge, hmin⟩ := hLiUnion E hE hd
        refine ⟨?_, fun u hu ↦ hfull _ _ fun m hm ↦ ?_⟩
        · rintro _ ⟨n, rfl⟩
          exact hfull _ _ fun m hm ↦ by
            simpa only [m.toMeasure_apply _ hm1] using hge n ⟨m, hm⟩
        · have h := hmin (OrthomodularBorelMeasure.binary u)
            (fun m' ↦ m'.val.toMeasure_binary_pair_zero_one u)
            (fun n m' ↦ by
              rw [m'.val.toMeasure_binary_singleton_one, m'.val.toMeasure_apply _ hm1]
              exact m'.val.map_mono (hu ⟨n, rfl⟩)) ⟨m, hm⟩
          simpa only [m.toMeasure_binary_singleton_one, m.toMeasure_apply _ hm1] using h }
  refine ⟨A, fun E hE m ↦ ?_⟩
  rw [eq_binary_of_pair_zero_one J hfull (Q E hE) (fun m' hm' ↦ hLQ E hE ⟨m', hm'⟩),
    ← m.val.toMeasure_map A (E.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hE),
    map_indicator_eq_binary A hE]

/-- Construct an operational system from a σ-orthomodular poset `L` and a nonempty,
full, countably convex family `J` of countably additive probabilities on `L`. -/
noncomputable def ofLogic {L : Type*} [SigmaOrthomodularPoset L]
    (J : Set (OrthomodularProbability L)) (hne : J.Nonempty)
    (hfull : ∀ a b : L, (∀ m ∈ J, m a ≤ m b) → a ≤ b)
    (hconv : ∀ (m : ℕ → J) (t : ℕ → ℝ≥0∞) (ht : ∑' i, t i = 1),
      OrthomodularProbability.mix (fun i ↦ (m i).val) t ht ∈ J) :
    OperationalSystem J (OrthomodularBorelMeasure L) where
  outcomeLaw μ m := m.val.toMeasure μ
  nonempty_state := hne.to_subtype
  nonempty_observable := ⟨OrthomodularBorelMeasure.binary ⊥⟩
  isProbabilityMeasure _ _ := inferInstance
  observable_sep _ _ h := by
    ext E hE
    exact le_antisymm
      (hfull _ _ fun m hm ↦ by
        simpa [OrthomodularProbability.toMeasure_apply _ _ hE] using
          (congrArg (fun ρ : Measure ℝ ↦ ρ E) (h ⟨m, hm⟩)).le)
      (hfull _ _ fun m hm ↦ by
        simpa [OrthomodularProbability.toMeasure_apply _ _ hE] using
          (congrArg (fun ρ : Measure ℝ ↦ ρ E) (h ⟨m, hm⟩)).ge)
  state_sep _ _ h := by
    ext a
    simpa [OrthomodularProbability.toMeasure_binary_singleton_one] using
      congrArg (fun ρ : Measure ℝ ↦ ρ {1}) (h (OrthomodularBorelMeasure.binary a))
  exists_borelApply f hf μ := ⟨μ.map f hf, fun m ↦ m.val.toMeasure_map μ f hf⟩
  exists_mix m t ht :=
    ⟨⟨OrthomodularProbability.mix (fun i ↦ (m i).val) t ht, hconv m t ht⟩,
      fun μ ↦ OrthomodularProbability.toMeasure_mix _ t ht μ⟩
  exists_question_lub_of_pairwise_ortho q _ hpair := ofLogic_exists_question_lub J hfull q hpair
  question_compl_lub q q' u hq hq' _ hqu hq'u m :=
    ofLogic_question_compl_lub J hfull q q' u hq hq' hqu hq'u m
  question_orthomodular q r hq hr hqr hortho :=
    ofLogic_question_orthomodular J hfull q r hq hr hqr hortho
  exists_realization Q hLQ hL0 hL1 hLdisj hLiUnion :=
    ofLogic_exists_realization J hfull Q hLQ hL0 hL1 hLdisj hLiUnion

/-- The Dirac probability on the Boolean σ-orthomodular poset `Set Bool` at `b : Bool`. -/
noncomputable def boolDiracProb (b : Bool) : OrthomodularProbability (Set Bool) where
  toFun s :=
    letI := Classical.propDecidable
    if b ∈ s then 1 else 0
  map_bot' := by simp
  map_top' := by simp
  hasSum_of_pairwise_isOrtho' q hq s hs := by
    classical
    have hseq : s = ⋃ n, q n := hs.unique isLUB_iSup
    rw [hseq]
    by_cases hb : b ∈ ⋃ n, q n
    · obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hb
      have hother : ∀ n ≠ n₀, b ∉ q n := fun n hn hbn ↦ by
        have hdisj : Disjoint (q n) (q n₀) := disjoint_iff_inf_le.2 fun _ hx ↦
          (isOrtho_def.1 (hq hn)) hx.1 hx.2
        exact Set.disjoint_left.1 hdisj hbn hn₀
      simp only [hb, ↓reduceIte]
      have hsum : HasSum (fun n ↦ if b ∈ q n then (1 : ℝ≥0∞) else 0)
          (if b ∈ q n₀ then 1 else 0) :=
        hasSum_single n₀ fun n hn ↦ by simp [hother n hn]
      simpa [hn₀] using hsum
    · have hnone : ∀ n, b ∉ q n := fun n hbn ↦ hb (mem_iUnion.2 ⟨n, hbn⟩)
      simp only [hb, ↓reduceIte, hnone]
      exact hasSum_zero

/-- Concrete nontrivial witness of an `OperationalSystem`: the Boolean logic `Set Bool` with all
countably additive probabilities. -/
noncomputable def boolSystem :
    OperationalSystem (Set.univ : Set (OrthomodularProbability (Set Bool)))
      (OrthomodularBorelMeasure (Set Bool)) :=
  ofLogic Set.univ ⟨boolDiracProb true, trivial⟩
    (fun a b h x hx ↦ by
      have hle : boolDiracProb x a ≤ boolDiracProb x b := h (boolDiracProb x) trivial
      change (letI := Classical.propDecidable; if x ∈ a then (1 : ℝ≥0∞) else 0) ≤
        (letI := Classical.propDecidable; if x ∈ b then (1 : ℝ≥0∞) else 0) at hle
      by_contra hxb
      simp [hx, hxb] at hle)
    (fun _ _ _ ↦ trivial)

end OperationalSystem

end TauCeti
