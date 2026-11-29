/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Countable

/-!
# The natural-extension law on the sequence space

For a probability-preserving endomorphism `T`, a finite set of history coordinates is sampled
by drawing the coordinate at its largest index from `μ` and using forward iterates of `T` for
the earlier coordinates. Measure preservation makes the finite laws projective. The resulting
law on `ℕ → X` has every coordinate distributed as `μ` and is concentrated on compatible histories.
It is the unique compatible law invariant under the backward shift with coordinate zero law `μ`.

## Reference

* O. Sarig, *Lecture Notes on Ergodic Theory* (2023), Definition 1.17 and Lemma 1.2, p. 24:
  the natural extension constructed from the measure on compatible backward histories.
-/

public section

open MeasureTheory Set Filter
open scoped Function

namespace TauCeti

variable {X : Type*} {T : X → X}

/-- Produce the coordinates in a finite window from the state at its largest index. For the
empty window the result is the unique empty tuple. -/
def naturalExtensionWindow (T : X → X) (I : Finset ℕ) (x : X) (i : I) : X :=
  T^[I.sup id - i.val] x

@[simp]
theorem naturalExtensionWindow_apply (T : X → X) (I : Finset ℕ) (x : X) (i : I) :
    naturalExtensionWindow T I x i = T^[I.sup id - i.val] x :=
  (rfl)

/-- Restricting a history window amounts to first advancing the largest-index state to the
largest index of the smaller window. -/
theorem restrict_naturalExtensionWindow (T : X → X) {I J : Finset ℕ} (hJI : J ⊆ I) :
    Finset.restrict₂ (π := fun _ : ℕ ↦ X) hJI ∘ naturalExtensionWindow T I =
      naturalExtensionWindow T J ∘ T^[I.sup id - J.sup id] := by
  funext x j
  have hj : j.val ≤ J.sup id := Finset.le_sup (f := id) j.property
  have hmax : J.sup id ≤ I.sup id := Finset.sup_mono hJI
  have hdiff : I.sup id - j.val = J.sup id - j.val + (I.sup id - J.sup id) := by omega
  simp only [Function.comp_apply, Finset.restrict₂, naturalExtensionWindow_apply]
  rw [hdiff, Function.iterate_add_apply]

variable [MeasurableSpace X] {μ : Measure X}

theorem measurable_naturalExtensionWindow (hT : Measurable T) (I : Finset ℕ) :
    Measurable (naturalExtensionWindow T I) :=
  measurable_pi_iff.2 fun i ↦ hT.iterate (I.sup id - i.val)

/-- The law of the coordinates in a finite history window. -/
noncomputable def naturalExtensionWindowLaw (μ : Measure X) (T : X → X) (I : Finset ℕ) :
    Measure (I → X) :=
  μ.map (naturalExtensionWindow T I)

theorem naturalExtensionWindowLaw_def (μ : Measure X) (T : X → X) (I : Finset ℕ) :
    naturalExtensionWindowLaw μ T I = μ.map (naturalExtensionWindow T I) :=
  (rfl)

theorem isProbabilityMeasure_naturalExtensionWindowLaw [IsProbabilityMeasure μ]
    (hT : Measurable T) (I : Finset ℕ) :
    IsProbabilityMeasure (naturalExtensionWindowLaw μ T I) := by
  rw [naturalExtensionWindowLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_naturalExtensionWindow hT I).aemeasurable).2 inferInstance

/-- The finite backward-history laws are projective for a measure-preserving endomorphism. -/
theorem isProjectiveMeasureFamily_naturalExtensionWindowLaw (hT : MeasurePreserving T μ μ) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ X) (naturalExtensionWindowLaw μ T) := by
  intro I J hJI
  have hr : Measurable (Finset.restrict₂ (π := fun _ : ℕ ↦ X) hJI) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply (⟨j.val, hJI j.property⟩ : I)
  simp only [naturalExtensionWindowLaw_def]
  rw [Measure.map_map hr (measurable_naturalExtensionWindow hT.measurable I),
    restrict_naturalExtensionWindow T hJI, ← Measure.map_map
      (measurable_naturalExtensionWindow hT.measurable J) (hT.measurable.iterate _),
    (hT.iterate _).map_eq]

section Probability

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

/-- The projective family of history windows has a probability realization on sequences. -/
theorem exists_naturalExtensionSequenceLaw (hT : MeasurePreserving T μ μ) :
    ∃ ρ : Measure (ℕ → X), IsProbabilityMeasure ρ ∧
      IsProjectiveLimit ρ (naturalExtensionWindowLaw μ T) := by
  let _ (I : Finset ℕ) := isProbabilityMeasure_naturalExtensionWindowLaw (μ := μ) hT.measurable I
  exact TauCeti.Measure.exists_isProjectiveLimit_of_countable (X := fun _ : ℕ ↦ X)
    (naturalExtensionWindowLaw μ T) (isProjectiveMeasureFamily_naturalExtensionWindowLaw hT)

/-- The projective-limit probability on the space of all backward sequences. -/
noncomputable def naturalExtensionSequenceLaw (hT : MeasurePreserving T μ μ) : Measure (ℕ → X) :=
  Classical.choose (exists_naturalExtensionSequenceLaw hT)

theorem isProbabilityMeasure_naturalExtensionSequenceLaw (hT : MeasurePreserving T μ μ) :
    IsProbabilityMeasure (naturalExtensionSequenceLaw hT) :=
  (Classical.choose_spec (exists_naturalExtensionSequenceLaw hT)).1

/-- The sequence law has the prescribed finite-window marginals. -/
theorem isProjectiveLimit_naturalExtensionSequenceLaw (hT : MeasurePreserving T μ μ) :
    IsProjectiveLimit (naturalExtensionSequenceLaw hT) (naturalExtensionWindowLaw μ T) :=
  (Classical.choose_spec (exists_naturalExtensionSequenceLaw hT)).2

end Probability

/-- Each coordinate of any realization of the finite-window family has the original law. -/
theorem measurePreserving_eval_of_naturalExtensionWindowLaw {ρ : Measure (ℕ → X)}
    (hρ : IsProjectiveLimit ρ (naturalExtensionWindowLaw μ T)) (n : ℕ) :
    MeasurePreserving (fun x : ℕ → X ↦ x n) ρ μ := by
  let I : Finset ℕ := {n}
  let i : I := ⟨n, Finset.mem_singleton_self _⟩
  have h : (fun x : ℕ → X ↦ x n) = (fun y : I → X ↦ y i) ∘ I.restrict := rfl
  have hr : Measurable (I.restrict : (ℕ → X) → I → X) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.val
  -- Every index of a singleton window is its maximum, so only the zeroth iterate occurs.
  have hw : naturalExtensionWindow T I = fun x _ ↦ x := by
    funext x j
    have hj : j.val = n := Finset.mem_singleton.1 j.property
    simp [naturalExtensionWindow_apply, I, hj]
  have hm : Measurable (fun (x : X) (_ : I) ↦ x) :=
    measurable_pi_iff.2 fun _ ↦ measurable_id
  refine ⟨measurable_pi_apply n, ?_⟩
  rw [h, ← Measure.map_map (measurable_pi_apply i) hr, hρ I, naturalExtensionWindowLaw_def,
    hw, Measure.map_map (measurable_pi_apply i) hm]
  exact Measure.map_id

/-- A sequence drawn from the finite-window laws satisfies all backward compatibility equations
almost surely. -/
theorem ae_naturalExtensionCompatibility_of_projectiveLimit [MeasurableEq X] (hT : Measurable T)
    {ρ : Measure (ℕ → X)}
    (hρ : IsProjectiveLimit ρ (naturalExtensionWindowLaw μ T)) :
    ∀ᵐ x ∂ρ, ∀ n : ℕ, T (x (n + 1)) = x n := by
  rw [ae_all_iff]
  intro n
  let I : Finset ℕ := {n, n + 1}
  let i : I := ⟨n, Finset.mem_insert_self _ _⟩
  let j : I := ⟨n + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hr : Measurable (I.restrict : (ℕ → X) → I → X) :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.val
  let p (y : I → X) : Prop := T (y j) = y i
  have hp : MeasurableSet {y | p y} :=
    measurableSet_eq_fun (hT.comp (measurable_pi_apply j)) (measurable_pi_apply i)
  refine (ae_map_iff hr.aemeasurable hp).1 ?_
  rw [hρ I, naturalExtensionWindowLaw_def]
  refine (ae_map_iff (measurable_naturalExtensionWindow hT I).aemeasurable hp).2
    (.of_forall fun x ↦ ?_)
  have hmax : I.sup id = n + 1 := by simp [I]
  simp only [p, naturalExtensionWindow_apply, hmax, i, j, Nat.sub_self, Nat.add_sub_cancel_left,
    Function.iterate_zero_apply, Function.iterate_one]

/-- Every history coordinate pushes the canonical sequence law to the base probability. -/
theorem measurePreserving_eval_naturalExtensionSequenceLaw
    [StandardBorelSpace X] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (n : ℕ) :
    MeasurePreserving (fun x : ℕ → X ↦ x n) (naturalExtensionSequenceLaw hT) μ :=
  measurePreserving_eval_of_naturalExtensionWindowLaw
    (isProjectiveLimit_naturalExtensionSequenceLaw hT) n

/-- The canonical law is concentrated on compatible backward sequences. -/
theorem ae_naturalExtensionCompatibility [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂naturalExtensionSequenceLaw hT, ∀ n : ℕ, T (x (n + 1)) = x n :=
  ae_naturalExtensionCompatibility_of_projectiveLimit hT.measurable
    (isProjectiveLimit_naturalExtensionSequenceLaw hT)

/-- A law on compatible sequences with the base measure at every coordinate realizes the
finite-window family, because the latest coordinate determines each finite window. -/
theorem isProjectiveLimit_naturalExtensionWindowLaw_of_ae (hT : Measurable T)
    {ρ : Measure (ℕ → X)} (hρ : ∀ᵐ x ∂ρ, ∀ n : ℕ, T (x (n + 1)) = x n)
    (hcoord : ∀ n, MeasurePreserving (fun x : ℕ → X ↦ x n) ρ μ) :
    IsProjectiveLimit ρ (naturalExtensionWindowLaw μ T) := by
  intro I
  have hwin : I.restrict =ᵐ[ρ] naturalExtensionWindow T I ∘ fun x ↦ x (I.sup id) := by
    filter_upwards [hρ] with x hx
    have hiter (n k : ℕ) : T^[k] (x (n + k)) = x n := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, ← Nat.add_assoc, hx (n + k)]
        exact ih
    funext i
    have hi : i.val ≤ I.sup id := Finset.le_sup (f := id) i.property
    have he : i.val + (I.sup id - i.val) = I.sup id := by omega
    simpa only [Finset.restrict, Function.comp_apply, naturalExtensionWindow_apply, he] using
      (hiter i.val (I.sup id - i.val)).symm
  rw [Measure.map_congr hwin, ← Measure.map_map (measurable_naturalExtensionWindow hT I)
    (measurable_pi_apply (I.sup id)), (hcoord (I.sup id)).map_eq, naturalExtensionWindowLaw_def]

/-- The canonical sequence law is the unique law supported on compatible histories with the base
law at every coordinate. -/
theorem eq_naturalExtensionSequenceLaw_of_ae [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ρ : Measure (ℕ → X)}
    (hρ : ∀ᵐ x ∂ρ, ∀ n : ℕ, T (x (n + 1)) = x n)
    (hcoord : ∀ n, MeasurePreserving (fun x : ℕ → X ↦ x n) ρ μ) :
    ρ = naturalExtensionSequenceLaw hT := by
  let _ (I : Finset ℕ) := isProbabilityMeasure_naturalExtensionWindowLaw (μ := μ) hT.measurable I
  exact (isProjectiveLimit_naturalExtensionWindowLaw_of_ae hT.measurable hρ hcoord).unique
    (isProjectiveLimit_naturalExtensionSequenceLaw hT)

/-- The canonical sequence law is invariant under dropping the first coordinate. -/
theorem measurePreserving_drop_naturalExtensionSequenceLaw [StandardBorelSpace X]
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (fun (x : ℕ → X) n ↦ x (n + 1))
      (naturalExtensionSequenceLaw hT) (naturalExtensionSequenceLaw hT) := by
  let drop (x : ℕ → X) (n : ℕ) := x (n + 1)
  have hdrop : Measurable drop := measurable_pi_iff.2 fun n ↦ measurable_pi_apply (n + 1)
  refine ⟨hdrop, eq_naturalExtensionSequenceLaw_of_ae hT ?_ ?_⟩
  · rw [ae_all_iff]
    intro n
    have hp : MeasurableSet {y : ℕ → X | T (y (n + 1)) = y n} :=
      measurableSet_eq_fun (hT.measurable.comp (measurable_pi_apply (n + 1)))
        (measurable_pi_apply n)
    exact (ae_map_iff hdrop.aemeasurable hp).2 <|
      (ae_naturalExtensionCompatibility hT).mono fun x hx ↦ hx (n + 1)
  · intro n
    refine ⟨measurable_pi_apply n, ?_⟩
    rw [Measure.map_map (measurable_pi_apply n) hdrop]
    exact (measurePreserving_eval_naturalExtensionSequenceLaw hT (n + 1)).map_eq

/-- Among laws concentrated on compatible sequences, the sequence law is characterized by
invariance under the backward shift and the law of coordinate zero. -/
theorem existsUnique_naturalExtensionSequenceLaw [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    ∃! ρ : Measure (ℕ → X),
      (∀ᵐ x ∂ρ, ∀ n : ℕ, T (x (n + 1)) = x n) ∧
      MeasurePreserving (fun (x : ℕ → X) n ↦ x (n + 1)) ρ ρ ∧
      MeasurePreserving (fun x : ℕ → X ↦ x 0) ρ μ := by
  refine ⟨naturalExtensionSequenceLaw hT, ⟨ae_naturalExtensionCompatibility hT,
    measurePreserving_drop_naturalExtensionSequenceLaw hT,
    measurePreserving_eval_naturalExtensionSequenceLaw hT 0⟩, ?_⟩
  rintro ρ ⟨hcompat, hshift, hzero⟩
  apply eq_naturalExtensionSequenceLaw_of_ae hT hcompat
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih => exact ih.comp hshift

end TauCeti
