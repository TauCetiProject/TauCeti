/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Exchange

/-!
# Mutation words and reachable seeds

A word of mutable directions can be evaluated whenever each successive exchange element
is a unit in the ambient algebra. The labelled relation records the initial and final
seeds of such an evaluation. Forgetting the labels gives seed reachability, an equivalence
relation because each admitted exchange can be reversed.

On a total class every word acts, following the left-fold convention of
`TauCeti.YSeed.mutationWord`. The action projects to mutation of the exchange data.
In a division semiring the admissible seeds form a total class (`isTotal_admissible`),
so every word acts on them.

On any total class, reachability from a seed agrees with the orbit of the word action
(`IsTotal.reachable_iff`) and with `TauCeti.FoldReachable` (`IsTotal.reachable_iff_foldReachable`).
This lets callers compare reachable seeds and their charts by following finite mutation words.
Frozen coordinates are invariant along these words and quasi-commute with normalized monomials
and coordinates of every reachable seed.

Admitted words and reachability transport forward along injective ambient algebra homomorphisms
and coefficient-system morphisms, and reachability lifts back along injective local ambient maps
and coefficient-system morphisms (`reachable_map_iff`, `reachable_mapCoefficients_iff`).

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Definition 2.4, for the
  classical total labelled seed-pattern convention generalized by total classes here, in contrast
  with the partial-word relation and reachability closure that track exchange-element
  invertibility at each step.
-/

public section

namespace TauCeti.Seed

open Relation

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

variable {s t v : Seed c row u B} {w w' : List K} {k : K}

/-- One admitted exchange, with its direction forgotten. -/
def Step (s t : Seed c row u B) : Prop := ∃ k, s.IsMutation k t

/-- An unlabelled step is witnessed by a mutation direction. -/
theorem step_iff : Step s t ↔ ∃ k, s.IsMutation k t := (Iff.rfl)

/-- Every labelled mutation gives a step. -/
@[grind →]
theorem IsMutation.step (h : s.IsMutation k t) : s.Step t := step_iff.mpr ⟨k, h⟩

instance : Std.Symm (Step (c := c) (row := row) (u := u) (B := B)) where
  symm _ _ h := by
    obtain ⟨k, hk⟩ := step_iff.mp h
    exact hk.symm.step

/-- The reflexive transitive closure of admitted exchanges. -/
def Reachable (s t : Seed c row u B) : Prop := ReflTransGen Step s t

/-- Read reachability as the reflexive transitive closure of the step relation. -/
theorem reachable_def : Reachable s t ↔ ReflTransGen Step s t := (Iff.rfl)

/-- A single step gives a reachable seed. -/
@[grind →]
theorem Step.reachable (h : s.Step t) : s.Reachable t := reachable_def.mpr (.single h)

/-- Every seed is reachable from itself. -/
@[refl, simp]
theorem Reachable.refl (s : Seed c row u B) : s.Reachable s := reachable_def.mpr .refl

/-- Reverse a path of admitted exchanges. -/
@[symm]
theorem Reachable.symm (h : s.Reachable t) : t.Reachable s :=
  reachable_def.mpr (_root_.symm (reachable_def.mp h))

/-- Compose two paths of admitted exchanges. -/
@[trans]
theorem Reachable.trans (h : s.Reachable t) (h' : t.Reachable v) : s.Reachable v :=
  reachable_def.mpr ((reachable_def.mp h).trans (reachable_def.mp h'))

/-- Seed reachability is an equivalence relation. -/
theorem reachable_equivalence : Equivalence (Reachable (c := c) (row := row) (u := u) (B := B)) :=
  ⟨Reachable.refl, Reachable.symm, Reachable.trans⟩

/-- Re-rooting at a reachable seed gives the same set of reachable seeds. -/
theorem Reachable.reachable_iff (h : s.Reachable t) : t.Reachable v ↔ s.Reachable v :=
  ⟨h.trans, h.symm.trans⟩

/-- Induction along a path of admitted exchanges from a fixed root seed. -/
@[elab_as_elim]
theorem Reachable.induction_on {motive : Seed c row u B → Prop} (h : s.Reachable t)
    (refl : motive s)
    (step : ∀ ⦃a b : Seed c row u B⦄ ⦃k : K⦄,
      s.Reachable a → a.IsMutation k b → motive a → motive b) :
    motive t := by
  rw [reachable_def] at h
  induction h with
  | refl => exact refl
  | tail ha hab ih =>
    obtain ⟨k, hk⟩ := step_iff.mp hab
    exact step (reachable_def.mpr ha) hk ih

/-- A set closed under admitted one-step mutations is closed under reachability. -/
theorem Reachable.mem_of_forall_isMutation {S : Set (Seed c row u B)} (h : s.Reachable t)
    (hs : s ∈ S) (hS : ∀ ⦃a b k⦄, a ∈ S → a.IsMutation k b → b ∈ S) : t ∈ S :=
  h.induction_on hs fun _ _ _ _ hab ha ↦ hS ha hab

/-- Word evaluation by successive admitted exchanges, in reading order. -/
inductive IsMutationWord : Seed c row u B → List K → Seed c row u B → Prop
  | nil (s : Seed c row u B) : IsMutationWord s [] s
  | cons {s t v : Seed c row u B} {k : K} {w : List K} :
      s.IsMutation k t → IsMutationWord t w v → IsMutationWord s (k :: w) v

/-- The empty word keeps its initial seed. -/
@[simp]
theorem isMutationWord_nil_iff : s.IsMutationWord [] t ↔ s = t := by
  refine ⟨?_, fun h ↦ h ▸ .nil s⟩
  intro h
  cases h
  rfl

/-- A nonempty admitted word consists of its first mutation and an admitted tail. -/
theorem isMutationWord_cons_iff :
    s.IsMutationWord (k :: w) v ↔ ∃ t, s.IsMutation k t ∧ t.IsMutationWord w v := by
  constructor
  · intro h
    cases h with
    | cons h ht => exact ⟨_, h, ht⟩
  · rintro ⟨_, h, ht⟩
    exact .cons h ht

/-- A one-letter word is a single admitted mutation. -/
@[simp]
theorem isMutationWord_singleton_iff : s.IsMutationWord [k] t ↔ s.IsMutation k t := by
  simp [isMutationWord_cons_iff]

/-- Words with matching endpoints concatenate. -/
theorem IsMutationWord.append (h : s.IsMutationWord w t) (h' : t.IsMutationWord w' v) :
    s.IsMutationWord (w ++ w') v := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

/-- An admitted concatenation can be split at the end of its first word. -/
theorem isMutationWord_append_iff :
    s.IsMutationWord (w ++ w') v ↔ ∃ t, s.IsMutationWord w t ∧ t.IsMutationWord w' v := by
  refine ⟨?_, fun ⟨_, h, h'⟩ ↦ h.append h'⟩
  induction w generalizing s with
  | nil => exact fun h ↦ ⟨s, .nil s, h⟩
  | cons k w ih =>
    intro h
    obtain ⟨t, hst, htv⟩ := isMutationWord_cons_iff.mp h
    obtain ⟨r, htr, hrv⟩ := ih htv
    exact ⟨r, .cons hst htr, hrv⟩

/-- Reversing the list reverses an admitted word. -/
theorem IsMutationWord.reverse (h : s.IsMutationWord w t) : t.IsMutationWord w.reverse s := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    rw [List.reverse_cons]
    exact ih.append (isMutationWord_singleton_iff.mpr h.symm)

/-- Evaluating a fixed word from the same seed determines its endpoint. -/
theorem IsMutationWord.eq (h : s.IsMutationWord w t) (h' : s.IsMutationWord w v) : t = v := by
  induction h with
  | nil => exact isMutationWord_nil_iff.mp h'
  | cons h _ ih =>
    obtain ⟨_, h₁, h₂⟩ := isMutationWord_cons_iff.mp h'
    exact ih (h.eq h₁ ▸ h₂)

/-- Repeating the first direction twice leaves the endpoint unchanged. Insertion of
the pair requires that the exchange in that direction be defined at the initial seed. -/
@[simp]
theorem isMutationWord_cons_cons_self_iff :
    s.IsMutationWord (k :: k :: w) t ↔ IsUnit (s.exchangeElement k) ∧ s.IsMutationWord w t := by
  constructor
  · intro h
    obtain ⟨r, hsr, hrt⟩ := isMutationWord_cons_iff.mp h
    obtain ⟨v, hrv, hvt⟩ := isMutationWord_cons_iff.mp hrt
    exact ⟨hsr.isUnit_exchangeElement, hrv.eq hsr.symm ▸ hvt⟩
  · rintro ⟨hu, h⟩
    have hm := s.isMutation_mutation k hu
    exact .cons hm (.cons hm.symm h)

/-- Cancelling two adjacent copies of a direction preserves an admitted evaluation. -/
theorem IsMutationWord.append_of_append_cons_cons_self
    (h : s.IsMutationWord (w ++ k :: k :: w') t) : s.IsMutationWord (w ++ w') t := by
  obtain ⟨v, hsv, hvt⟩ := isMutationWord_append_iff.mp h
  exact hsv.append (isMutationWord_cons_cons_self_iff.mp hvt).2

/-- An admitted word projects to exchange-data mutation along that word. -/
theorem IsMutationWord.state_eq (h : s.IsMutationWord w t) :
    t.state = s.state.mutationWord c w := by
  induction h with
  | nil => simp
  | cons h _ ih => rw [ih, ExchangeData.mutationWord_cons, h.state_eq]

/-- Admissibility is invariant along every admitted word. -/
theorem IsMutationWord.admissible_iff (h : s.IsMutationWord w t) :
    t.Admissible ↔ s.Admissible := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact ih.trans h.admissible_iff

/-- A word preserves monomials whose exponents vanish at all its mutation directions. -/
theorem IsMutationWord.monomial_eq_of_apply_eq_zero (h : s.IsMutationWord w t) {a : I →₀ ℤ}
    (ha : ∀ k ∈ w, a (row k) = 0) : t.chart.monomial a = s.chart.monomial a := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    exact (ih fun k hk ↦ ha k (List.mem_cons_of_mem _ hk)).trans
      (h.monomial_eq_of_apply_eq_zero (ha _ (List.mem_cons_self ..)))

/-- The endpoint of an admitted word is reachable. -/
theorem IsMutationWord.reachable (h : s.IsMutationWord w t) : s.Reachable t := by
  induction h with
  | nil => exact .refl _
  | cons h _ ih => exact h.step.reachable.trans ih

/-- A reachable seed is the endpoint of some admitted word. -/
theorem reachable_iff_exists_isMutationWord : s.Reachable t ↔ ∃ w, s.IsMutationWord w t := by
  refine ⟨?_, fun ⟨_, h⟩ ↦ h.reachable⟩
  intro h
  rw [reachable_def] at h
  induction h with
  | refl => exact ⟨[], .nil _⟩
  | tail _ h ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨k, hk⟩ := step_iff.mp h
    exact ⟨w ++ [k], hw.append (isMutationWord_singleton_iff.mpr hk)⟩

/-- Admissibility is invariant along reachability. -/
theorem Reachable.admissible_iff (h : s.Reachable t) : t.Admissible ↔ s.Admissible := by
  obtain ⟨_, hw⟩ := reachable_iff_exists_isMutationWord.mp h
  exact hw.admissible_iff

/-- Frozen coordinates are constant across the reachable seeds. -/
theorem Reachable.frozen_coordinate_eq (h : s.Reachable t) {i : I} (hi : i ∉ Set.range row) :
    t.chart.monomial (Finsupp.single i 1) = s.chart.monomial (Finsupp.single i 1) := by
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp h
  exact hw.monomial_eq_of_apply_eq_zero fun k _ ↦
    Finsupp.single_eq_of_ne (fun he ↦ hi ⟨k, he⟩)

/-- Every frozen coordinate quasi-commutes with every normalized monomial of every reachable seed,
using the alternating form of the target seed. -/
theorem Reachable.frozen_coordinate_mul_monomial_eq_smul_mul (h : s.Reachable t) {j : I}
    (hj : j ∉ Set.range row) (a : I →₀ ℤ) :
    (s.chart.monomial (Finsupp.single j 1) : B) * (t.chart.monomial a : B) =
      ((u ^ (2 * t.form (Finsupp.single j 1) a) : Rˣ) : R) •
        ((t.chart.monomial a : B) * (s.chart.monomial (Finsupp.single j 1) : B)) := by
  rw [← h.frozen_coordinate_eq hj]
  exact t.chart.val_monomial_mul_monomial_eq_smul_mul t.isAlt (Finsupp.single j 1) a

/-- Unit-level form of frozen quasi-commutation with every normalized monomial of a reachable
seed. -/
theorem Reachable.frozen_coordinate_mul_monomial_eq_map_mul (h : s.Reachable t) {j : I}
    (hj : j ∉ Set.range row) (a : I →₀ ℤ) :
    s.chart.monomial (Finsupp.single j 1) * t.chart.monomial a =
      Units.map (algebraMap R B) (u ^ (2 * t.form (Finsupp.single j 1) a)) *
        (t.chart.monomial a * s.chart.monomial (Finsupp.single j 1)) := by
  rw [← h.frozen_coordinate_eq hj]
  exact t.chart.monomial_mul_monomial_eq_map_mul t.isAlt (Finsupp.single j 1) a

/-- Every frozen coordinate quasi-commutes with every coordinate of every reachable seed, with
exponent `2 * t.formMatrix j i`. -/
theorem Reachable.frozen_coordinate_mul_coordinate_eq_smul_mul (h : s.Reachable t) {j : I}
    (hj : j ∉ Set.range row) (i : I) :
    (s.chart.monomial (Finsupp.single j 1) : B) * (t.chart.monomial (Finsupp.single i 1) : B) =
      ((u ^ (2 * t.formMatrix j i) : Rˣ) : R) •
        ((t.chart.monomial (Finsupp.single i 1) : B) *
          (s.chart.monomial (Finsupp.single j 1) : B)) := by
  rw [t.formMatrix_apply j i]
  exact h.frozen_coordinate_mul_monomial_eq_smul_mul hj (Finsupp.single i 1)

/-- Conjugating any coordinate of a reachable seed by a frozen coordinate rescales it by
`u ^ (2 * t.formMatrix j i)`. -/
theorem Reachable.frozen_coordinate_mul_coordinate_mul_inv_eq_smul (h : s.Reachable t) {j : I}
    (hj : j ∉ Set.range row) (i : I) :
    (s.chart.monomial (Finsupp.single j 1) : B) * (t.chart.monomial (Finsupp.single i 1) : B) *
        ((s.chart.monomial (Finsupp.single j 1))⁻¹ : Bˣ) =
      ((u ^ (2 * t.formMatrix j i) : Rˣ) : R) •
        (t.chart.monomial (Finsupp.single i 1) : B) := by
  rw [← h.frozen_coordinate_eq hj, t.formMatrix_apply]
  exact t.chart.val_monomial_mul_monomial_mul_inv_eq_smul t.isAlt _ _

/-- Conjugating any coordinate of a reachable seed by the inverse of a frozen coordinate rescales
it by `u ^ (-(2 * t.formMatrix j i))`. -/
theorem Reachable.inv_frozen_coordinate_mul_coordinate_mul_eq_smul (h : s.Reachable t) {j : I}
    (hj : j ∉ Set.range row) (i : I) :
    ((s.chart.monomial (Finsupp.single j 1))⁻¹ : Bˣ) *
        (t.chart.monomial (Finsupp.single i 1) : B) *
        (s.chart.monomial (Finsupp.single j 1) : B) =
      ((u ^ (-(2 * t.formMatrix j i)) : Rˣ) : R) •
        (t.chart.monomial (Finsupp.single i 1) : B) := by
  rw [← h.frozen_coordinate_eq hj, t.formMatrix_apply]
  simpa only [← t.chart.monomial_inv t.isAlt, inv_inv, map_neg, LinearMap.neg_apply, mul_neg] using
    t.chart.val_monomial_mul_monomial_mul_inv_eq_smul t.isAlt
      (-Finsupp.single j 1) (Finsupp.single i 1)

/-! ### Total classes -/

/-- A class is total when all exchange elements of its members are units and their
mutations stay in the class. -/
structure IsTotal (S : Set (Seed c row u B)) : Prop where
  isUnit_exchangeElement : ∀ ⦃s⦄, s ∈ S → ∀ k, IsUnit (s.exchangeElement k)
  mem_of_isMutation : ∀ ⦃s t k⦄, s ∈ S → s.IsMutation k t → t ∈ S

/-- In a zero-sum-free semifield, all seeds of any coefficient system form a total class. -/
theorem isTotal_univ_of_subsingleton_addUnits {𝕂 R I K F : Type*} [CommMonoidWithZero 𝕂]
    [CommSemiring R] [Fintype I] [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R}
    {row : K ↪ I} {u : Rˣ} [Semifield F] [Subsingleton (AddUnits F)] [Algebra R F] :
    IsTotal (Set.univ : Set (Seed c row u F)) where
  isUnit_exchangeElement := fun {s} _ k ↦ s.isUnit_exchangeElement_of_subsingleton_addUnits k
  mem_of_isMutation := fun {_ _ _} _ _ ↦ Set.mem_univ _

namespace IsTotal

variable {S : Set (Seed c row u B)}

/-- Total classes are closed under reachability. -/
theorem mem_of_reachable (hS : IsTotal S) (hs : s ∈ S) (h : s.Reachable t) : t ∈ S :=
  h.mem_of_forall_isMutation hs hS.mem_of_isMutation

variable (hS : IsTotal S)

/-- Mutation restricted to a total class. -/
noncomputable def mutation (s : S) (k : K) : S :=
  ⟨s.val.mutation k (hS.isUnit_exchangeElement s.prop k),
    hS.mem_of_isMutation s.prop (s.val.isMutation_mutation k _)⟩

/-- The underlying seed of a total mutation is the admitted one-step mutation. -/
theorem val_mutation (s : S) (k : K) :
    (hS.mutation s k).val = s.val.mutation k (hS.isUnit_exchangeElement s.prop k) :=
  (rfl)

/-- The total mutation satisfies the one-step relation. -/
theorem isMutation_mutation (s : S) (k : K) :
    s.val.IsMutation k (hS.mutation s k).val := by
  rw [hS.val_mutation]
  exact s.val.isMutation_mutation k _

/-- Each direction acts on a total class by an involution. -/
theorem mutation_involutive (k : K) : Function.Involutive (fun s ↦ hS.mutation s k) := by
  intro s
  exact Subtype.ext ((hS.isMutation_mutation _ k).eq (hS.isMutation_mutation s k).symm)

/-- Mutating twice in the same direction recovers the seed in a total class. -/
@[simp]
theorem mutation_mutation (s : S) (k : K) : hS.mutation (hS.mutation s k) k = s :=
  hS.mutation_involutive k s

/-- Act by a word of mutations on a total class in reading order. -/
noncomputable def mutationWord (s : S) (w : List K) : S := w.foldl hS.mutation s

/-- The word action is the left fold of the one-step action. -/
theorem mutationWord_eq_foldl (s : S) (w : List K) :
    hS.mutationWord s w = w.foldl hS.mutation s :=
  (rfl)

/-- The empty word leaves a seed in the total class unchanged. -/
@[simp]
theorem mutationWord_nil (s : S) : hS.mutationWord s [] = s := by
  rw [mutationWord_eq_foldl, List.foldl_nil]

/-- A nonempty word applies its head mutation before evaluating its tail. -/
@[simp]
theorem mutationWord_cons (s : S) (k : K) (w : List K) :
    hS.mutationWord s (k :: w) = hS.mutationWord (hS.mutation s k) w := by
  rw [mutationWord_eq_foldl, List.foldl_cons, ← mutationWord_eq_foldl]

/-- Concatenated words act successively on the total class. -/
@[simp]
theorem mutationWord_append (s : S) (w w' : List K) :
    hS.mutationWord s (w ++ w') = hS.mutationWord (hS.mutationWord s w) w' := by
  rw [mutationWord_eq_foldl, mutationWord_eq_foldl, mutationWord_eq_foldl]
  exact List.foldl_append

/-- Appending one direction to a word mutates its final seed in that direction. -/
theorem isMutation_mutationWord_append_singleton (s : S) (w : List K) (k : K) :
    (hS.mutationWord s w).val.IsMutation k (hS.mutationWord s (w ++ [k])).val := by
  simpa using hS.isMutation_mutation (hS.mutationWord s w) k

/-- Adjacent equal directions cancel in the total word action. -/
theorem mutationWord_append_cons_cons_self (s : S) (w w' : List K) (k : K) :
    hS.mutationWord s (w ++ k :: k :: w') = hS.mutationWord s (w ++ w') := by
  rw [mutationWord_eq_foldl, mutationWord_eq_foldl]
  exact foldl_append_cons_cons_of_involutive _ (hS.mutation_involutive k) w w' s

/-- Reversing a word undoes its action on the total class. -/
@[simp]
theorem mutationWord_mutationWord_reverse (s : S) (w : List K) :
    hS.mutationWord (hS.mutationWord s w) w.reverse = s := by
  rw [mutationWord_eq_foldl, mutationWord_eq_foldl]
  exact foldl_reverse_foldl_of_involutive _ hS.mutation_involutive w s

/-- Evaluating a reversed word followed by the original word recovers the seed. -/
@[simp]
theorem mutationWord_reverse_mutationWord (s : S) (w : List K) :
    hS.mutationWord (hS.mutationWord s w.reverse) w = s := by
  rw [mutationWord_eq_foldl, mutationWord_eq_foldl]
  exact foldl_foldl_reverse_of_involutive _ hS.mutation_involutive w s

/-- A word gives a permutation of the total class. -/
noncomputable def mutationWordEquiv (w : List K) : Equiv.Perm S :=
  foldlEquiv _ hS.mutation_involutive w

/-- Applying the word permutation evaluates the word action on the total class. -/
@[simp]
theorem mutationWordEquiv_apply (w : List K) (s : S) :
    hS.mutationWordEquiv w s = hS.mutationWord s w := by
  unfold mutationWordEquiv
  rw [foldlEquiv_apply, mutationWord_eq_foldl]

/-- The inverse of a word permutation is the permutation of the reversed word. -/
@[simp]
theorem mutationWordEquiv_symm (w : List K) :
    (hS.mutationWordEquiv w).symm = hS.mutationWordEquiv w.reverse := by
  unfold mutationWordEquiv
  exact foldlEquiv_symm _ _ _

/-- The empty word acts by the identity permutation. -/
@[simp]
theorem mutationWordEquiv_nil : hS.mutationWordEquiv [] = Equiv.refl S := by
  unfold mutationWordEquiv
  exact foldlEquiv_nil _ _

/-- Word concatenation acts by composition of the corresponding permutations. -/
theorem mutationWordEquiv_append (w w' : List K) :
    hS.mutationWordEquiv (w ++ w') = (hS.mutationWordEquiv w).trans (hS.mutationWordEquiv w') := by
  unfold mutationWordEquiv
  exact foldlEquiv_append _ _ _ _

/-- The word action on the total class evaluates the labelled mutation relation. -/
theorem isMutationWord_mutationWord (s : S) (w : List K) :
    s.val.IsMutationWord w (hS.mutationWord s w).val := by
  induction w generalizing s with
  | nil =>
    rw [hS.mutationWord_nil]
    exact .nil _
  | cons k w ih =>
    rw [hS.mutationWord_cons]
    exact .cons (hS.isMutation_mutation s k) (ih (hS.mutation s k))

/-- An admitted word starting in the total class ends at the value of the word action. -/
theorem isMutationWord_iff (s : S) (t : Seed c row u B) (w : List K) :
    s.val.IsMutationWord w t ↔ (hS.mutationWord s w).val = t :=
  ⟨(hS.isMutationWord_mutationWord s w).eq, fun h ↦ h ▸ hS.isMutationWord_mutationWord s w⟩

/-- Reachability from a member of the total class is the orbit of its word action. -/
theorem reachable_iff (s : S) (t : Seed c row u B) :
    s.val.Reachable t ↔ ∃ w, (hS.mutationWord s w).val = t := by
  simp only [reachable_iff_exists_isMutationWord, hS.isMutationWord_iff]

/-- On a total class, seed reachability coincides with `FoldReachable` of the total action. -/
theorem reachable_iff_foldReachable (s t : S) :
    s.val.Reachable t.val ↔ FoldReachable hS.mutation s t := by
  simp only [hS.reachable_iff, foldReachable_def, ← hS.mutationWord_eq_foldl, Subtype.ext_iff]

/-- A map intertwining single mutations with any step action intertwines entire words. -/
theorem map_mutationWord {A K' : Type*} (f : S → A) (μ : A → K' → A) (g : K → K')
    (hf : ∀ s k, f (hS.mutation s k) = μ (f s) (g k)) (s : S) (w : List K) :
    f (hS.mutationWord s w) = (w.map g).foldl μ (f s) := by
  rw [hS.mutationWord_eq_foldl, List.foldl_map]
  exact (List.foldl_hom f (fun s k ↦ (hf s k).symm)).symm

/-- Exchange data evolve by their own mutation-word action. -/
@[simp]
theorem mutationWord_state (s : S) (w : List K) :
    (hS.mutationWord s w).val.state = s.val.state.mutationWord c w := by
  rw [ExchangeData.mutationWord_eq_foldl]
  simpa only [List.map_id] using
    hS.map_mutationWord (fun t : S ↦ t.val.state) (fun d k ↦ d.mutation c k) id
      (fun t k ↦ (hS.isMutation_mutation t k).state_eq) s w

end IsTotal

/-- Admissible seeds in a division semiring form a total class for every coefficient system. -/
theorem isTotal_admissible {D : Type*} [DivisionSemiring D] [Algebra R D] :
    IsTotal {s : Seed c row u D | s.Admissible} where
  isUnit_exchangeElement := fun {s} hs ↦ (admissible_iff_isUnit_exchangeElement s).mp hs
  mem_of_isMutation := fun {_ _ _} hs h ↦ h.admissible_iff.mpr hs

/-! ### Transport of words -/

section Map

variable {𝕂' R' I' K' B' : Type*} [CommMonoidWithZero 𝕂'] [CommSemiring R'] [Fintype I']
  [DecidableEq I'] [DecidableEq K'] [Semiring B'] [Algebra R' B']
  {c' : CoefficientSystem 𝕂' R'} {row' : K' ↪ I'} {u' : R'ˣ}

/-- Intertwining single mutations transports an admitted word and its endpoints. -/
theorem IsMutationWord.lift (h : s.IsMutationWord w t) (f : Seed c row u B → Seed c' row' u' B')
    (g : K → K') (hf : ∀ ⦃s t k⦄, s.IsMutation k t → (f s).IsMutation (g k) (f t)) :
    (f s).IsMutationWord (w.map g) (f t) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (hf h) ih

/-- A map intertwining steps sends reachable seeds to reachable seeds. -/
theorem Reachable.lift (h : s.Reachable t) (f : Seed c row u B → Seed c' row' u' B')
    (hf : ∀ s t, s.Step t → (f s).Step (f t)) : (f s).Reachable (f t) :=
  reachable_def.mpr ((reachable_def.mp h).lift f hf)

/-- If a relation between seeds lifts every single mutation from the source side to a step on
the target side, then it lifts reachability along the same path. -/
theorem Reachable.exists_of_lift_isMutation {s' : Seed c' row' u' B'}
    (h : s.Reachable t) (P : Seed c row u B → Seed c' row' u' B' → Prop) (hP : P s s')
    (hstep : ∀ ⦃a b a' k⦄, P a a' → a.IsMutation k b → ∃ b', a'.Step b' ∧ P b b') :
    ∃ t', s'.Reachable t' ∧ P t t' := by
  refine h.induction_on ⟨s', .refl s', hP⟩ ?_
  rintro a b k _ hab ⟨a', hsa', ha⟩
  obtain ⟨b', hab', hb⟩ := hstep ha hab
  exact ⟨b', hsa'.trans hab'.reachable, hb⟩

end Map

/-- Injective ambient algebra maps transport admitted words. -/
theorem IsMutationWord.map {B' : Type*} [Semiring B'] [Algebra R B']
    (h : s.IsMutationWord w t) (f : B →ₐ[R] B') (hf : Function.Injective f) :
    (s.map f hf).IsMutationWord w (t.map f hf) := by
  simpa only [List.map_id] using h.lift (fun s ↦ s.map f hf) id (fun {_ _ _} h ↦ h.map f hf)

/-- Coefficient-system morphisms transport admitted words. -/
theorem IsMutationWord.mapCoefficients {𝕂' : Type*} [CommMonoidWithZero 𝕂']
    {c' : CoefficientSystem 𝕂' R} (h : s.IsMutationWord w t) (f : c.Hom c') :
    (s.mapCoefficients f).IsMutationWord w (t.mapCoefficients f) := by
  simpa only [List.map_id] using h.lift (fun s ↦ s.mapCoefficients f) id (fun {_ _ _} h ↦
    h.mapCoefficients f)

/-- Injective ambient algebra maps transport reachability. -/
theorem Reachable.map {B' : Type*} [Semiring B'] [Algebra R B']
    (h : s.Reachable t) (f : B →ₐ[R] B') (hf : Function.Injective f) :
    (s.map f hf).Reachable (t.map f hf) :=
  h.lift (fun s ↦ s.map f hf) fun _ _ hst ↦
    let ⟨_, hk⟩ := step_iff.mp hst
    (hk.map f hf).step

/-- Coefficient-system morphisms transport reachability. -/
theorem Reachable.mapCoefficients {𝕂' : Type*} [CommMonoidWithZero 𝕂']
    {c' : CoefficientSystem 𝕂' R} (h : s.Reachable t) (f : c.Hom c') :
    (s.mapCoefficients f).Reachable (t.mapCoefficients f) :=
  h.lift (fun s ↦ s.mapCoefficients f) fun _ _ hst ↦
    let ⟨_, hk⟩ := step_iff.mp hst
    (hk.mapCoefficients f).step

/-- Under an injective local homomorphism, the reachable seeds of a mapped seed are the
images of the reachable seeds of the source seed. -/
theorem reachable_map_iff {B' : Type*} [Semiring B'] [Algebra R B'] (f : B →ₐ[R] B')
    (hf : Function.Injective f) [IsLocalHom f] {v : Seed c row u B'} :
    (s.map f hf).Reachable v ↔ ∃ t, t.map f hf = v ∧ s.Reachable t := by
  constructor
  · intro h
    obtain ⟨t, ht, htv⟩ := h.exists_of_lift_isMutation (fun a' a ↦ a' = a.map f hf) rfl
      fun _ _ _ _ ha hstep ↦
        let ⟨b, hba, hb⟩ := (ha ▸ hstep).exists_of_map_of_isLocalHom
        ⟨b, hb.step, hba.symm⟩
    exact ⟨t, htv.symm, ht⟩
  · rintro ⟨t, rfl, ht⟩
    exact ht.map f hf

/-- The seeds reachable from a coefficient-transported seed are exactly the transports of seeds
reachable from the source seed. -/
theorem reachable_mapCoefficients_iff {𝕂' : Type*} [CommMonoidWithZero 𝕂']
    {c' : CoefficientSystem 𝕂' R} (g : c.Hom c') {v : Seed c' row u B} :
    (s.mapCoefficients g).Reachable v ↔ ∃ t, t.mapCoefficients g = v ∧ s.Reachable t := by
  constructor
  · intro h
    obtain ⟨t, ht, htv⟩ := h.exists_of_lift_isMutation (fun a' a ↦ a' = a.mapCoefficients g) rfl
      fun _ _ _ _ ha hstep ↦
        let ⟨b, hba, hb⟩ := (ha ▸ hstep).exists_of_mapCoefficients
        ⟨b, hb.step, hba.symm⟩
    exact ⟨t, htv.symm, ht⟩
  · rintro ⟨t, rfl, ht⟩
    exact ht.mapCoefficients g

end TauCeti.Seed
