/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.ModelExistence.ConsistencyProperty

/-!
# Regression examples: the consistency property of satisfiable instances

These examples exercise `ConsistencyProperty.ofSatisfiable` from a downstream module, through
public statements only. Its members are the satisfiable theories of `L[[ℕ]]` made of the image of a
theory `T` and finitely many instances of members of a formation-closed fragment `A`:

* for an unsatisfiable `T` the family is empty. In particular `T = {∀ x, ⊥}`, which holds exactly
  in the empty structure, gives the empty family, since models are nonempty;
* for a satisfiable `T`, the image of `T` itself is a member (no instances added);
* for a unary relation symbol `R`, `T = ∅` and any formation-closed `A`, the theory
  `{R(c₀), ¬R(c₁)}` is a member: interpret `c₀` as an element in `R` and `c₁` as one outside it.
  No member contains both `R(c₀)` and `¬R(c₀)`.

The family is the one of the proof of Theorem 4.9 in D. Marker, *Lectures on Infinitary Model
Theory*, Cambridge University Press, 2016, Chapter 4, with no types to omit.
-/

public section

universe u v

namespace TauCeti.SatisfiableInstancesExample

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}}

/-! ### Unsatisfiable theories give the empty family -/

-- For an unsatisfiable theory the family has no member.
example {A : Fragment L} (hA : A.FormationClosed) {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (h : ¬T.IsSatisfiable) :
    (ConsistencyProperty.ofSatisfiable T A hA hT).sets = ∅ :=
  Set.not_nonempty_iff_eq_empty.1 (mt ConsistencyProperty.ofSatisfiable_sets_nonempty_iff.1 h)

/-- The sentence `∀ x, ⊥`. -/
def allFalsum (L : Language.{u, v}) : L.Sentenceω :=
  (⊥ : L.BoundedFormulaω Empty 1).all

/-- `∀ x, ⊥` holds exactly in the empty structure. -/
theorem realize_allFalsum_iff (M : Type*) [L.Structure M] :
    SentenceInf.Realize (allFalsum L) M ↔ IsEmpty M := by
  simp [allFalsum, SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_all,
    BoundedFormulaInf.realize_bot, isEmpty_iff]

-- Since models are nonempty, `{∀ x, ⊥}` is unsatisfiable, and over the top fragment its family is
-- empty.
example : (ConsistencyProperty.ofSatisfiable {allFalsum L} ⊤ Fragment.formationClosed_top
    fun _ _ => Fragment.mem_top _).sets = ∅ := by
  refine Set.not_nonempty_iff_eq_empty.1 fun h => ?_
  obtain ⟨M, _, hne, hM⟩ := Theoryω.isSatisfiable_iff.1
    (ConsistencyProperty.ofSatisfiable_sets_nonempty_iff.1 h)
  exact not_isEmpty_of_nonempty M ((realize_allFalsum_iff M).1 (hM.realize_of_mem rfl))

/-! ### Satisfiable theories are members -/

-- The empty theory is satisfiable, over every language, so the empty theory of `L[[ℕ]]` (its image,
-- with no instances added) is a member of its family over every formation-closed fragment.
example {A : Fragment L} (hA : A.FormationClosed) :
    (∅ : L[[ℕ]].Theoryω) ∈ (ConsistencyProperty.ofSatisfiable ∅ A hA fun _ h => h.elim).sets := by
  have h := ConsistencyProperty.onTheoryω_mem_ofSatisfiable (T := ∅) (A := A) (hA := hA)
    (hT := fun _ h => h.elim) Theoryω.isSatisfiable_empty
  rwa [LHom.onTheoryω_def, Set.image_empty] at h

/-! ### A unary relation symbol at two constants -/

section UnaryRelation

/-- The sentence `R(c)` of `L[[ℕ]]`, for a unary relation symbol `R` of `L` and the Henkin
constant `c`. -/
def relCon (R : L.Relations 1) (c : ℕ) : L[[ℕ]].Sentenceω :=
  .rel ((L.lhomWithConstants ℕ).onRelation R) ![(L.con c).term]

/-- An `L`-structure on `Bool` whose function symbols are constantly `false` and in which the
relation symbol `R` holds of `true` only, all other relation symbols being empty. -/
@[instance_reducible]
def boolStructure (R : L.Relations 1) : L.Structure Bool where
  funMap _ _ := false
  RelMap {n} r xs := (⟨n, r⟩ : Σ n, L.Relations n) = ⟨1, R⟩ ∧ ∀ i, xs i = true

/-- In `boolStructure R`, a relation symbol holds of a tuple exactly when it is `R` and every
entry of the tuple is `true`. -/
theorem relMap_boolStructure (R : L.Relations 1) {n : ℕ} (r : L.Relations n) (xs : Fin n → Bool) :
    letI := boolStructure R
    Structure.RelMap r xs ↔ (⟨n, r⟩ : Σ n, L.Relations n) = ⟨1, R⟩ ∧ ∀ i, xs i = true :=
  Iff.rfl

/-- In `boolStructure R`, expanded by interpreting the Henkin constants by `e`, the sentence
`R(c)` holds exactly when `e c = true`. -/
theorem realize_relCon_boolStructure (R : L.Relations 1) (e : ℕ → Bool) (c : ℕ) :
    letI := boolStructure R
    letI := constantsOn.structure e
    SentenceInf.Realize (relCon R c) Bool ↔ e c = true := by
  let := boolStructure R
  let := constantsOn.structure e
  simp only [relCon, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_rel, LHom.map_onRelation]
  simp [relMap_boolStructure]

-- With `T = ∅`, the theory `{R(c₀), ¬R(c₁)}` is a member over every formation-closed fragment.
example (R : L.Relations 1) {A : Fragment L} (hA : A.FormationClosed) :
    ({relCon R 0, (relCon R 1).not} : L[[ℕ]].Theoryω) ∈
      (ConsistencyProperty.ofSatisfiable ∅ A hA fun _ h => h.elim).sets := by
  refine ConsistencyProperty.mem_ofSatisfiable_iff.2
    ⟨⟨{relCon R 0, (relCon R 1).not}, by simp, ?_, by simp [LHom.onTheoryω_def]⟩, ?_⟩
  · have hR : ∀ c, relCon R c ∈ A.instances ℕ := fun c =>
      hA.mem_instances_of_isAtomic (.rel _ _)
    simpa [Set.insert_subset_iff, hA.not_mem_instances_iff] using ⟨hR 0, hR 1⟩
  · let := boolStructure R
    let := constantsOn.structure fun c : ℕ => decide (c = 0)
    refine Theoryω.Model.isSatisfiable (M := Bool) (Theoryω.model_iff.2 ?_)
    rintro φ (rfl | rfl)
    · exact (realize_relCon_boolStructure R _ 0).2 rfl
    · simp [SentenceInf.realize_not, realize_relCon_boolStructure]

-- No member contains both `R(c₀)` and `¬R(c₀)`.
example (R : L.Relations 1) {A : Fragment L} (hA : A.FormationClosed) {T : L.Theoryω}
    (hT : ∀ φ ∈ T, (⟨0, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) {s : L[[ℕ]].Theoryω}
    (hs : s ∈ (ConsistencyProperty.ofSatisfiable T A hA hT).sets) :
    ¬({relCon R 0, (relCon R 0).not} : L[[ℕ]].Theoryω) ⊆ s := fun h =>
  (ConsistencyProperty.ofSatisfiable T A hA hT).no_contradiction s hs _
    (h (Set.mem_insert _ _)) (h (Set.mem_insert_of_mem _ rfl))

end UnaryRelation

end TauCeti.SatisfiableInstancesExample
