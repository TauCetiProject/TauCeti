/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Exchange

/-!
# Mutation paths and reachable seeds

Seed mutation is partial: it is defined in direction `k` exactly when the exchange element is
a unit of the ambient algebra. A mutation path `Seed.IsMutationWord s w t` therefore records
that each successive exchange element along the word `w`, read from left to right, is a unit,
and that the resulting seed is `t`. Paths compose, reverse, cancel adjacent equal directions
and determine their endpoint. The reachable-seed relation `Seed.Reachable` is the reflexive
transitive closure of the one-step relation `Seed.Step`; since every mutation can be reversed,
it is an equivalence relation, and a seed is reachable exactly when it is the endpoint of a
mutation path.

Along a path the state is the iterated mutation of exchange data, while the compatibility
weights, the frozen coordinates and admissibility are unchanged. A map of seeds intertwining
one-step mutations transports paths; if it also reflects invertibility of the exchange elements
of the reachable seeds, every path from the image seed is the image of a path. Injective ambient
algebra maps reflecting invertibility of these exchange elements, such as those reflecting all
units, and morphisms of coefficient systems are instances.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, Journal of the American
  Mathematical Society 15 (2002), §2, for seed patterns on the regular tree.
* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §4, for mutation-equivalent quantum seeds.
-/

public section

namespace TauCeti.Seed

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {s t t' v : Seed c row u B} {k : K} {w w' : List K}

/-! ### Mutation paths -/

/-- `s.IsMutationWord w t` says that mutating `s` successively in the directions of `w`, read
from left to right, is defined at every step and ends at `t`. -/
inductive IsMutationWord : Seed c row u B → List K → Seed c row u B → Prop
  /-- The empty word is a mutation path from every seed to itself. -/
  | nil (s : Seed c row u B) : IsMutationWord s [] s
  /-- A mutation in direction `k` followed by a path along `w` is a path along `k :: w`. -/
  | cons {s t v : Seed c row u B} {k : K} {w : List K} :
      s.IsMutation k t → IsMutationWord t w v → IsMutationWord s (k :: w) v

@[simp]
theorem isMutationWord_nil_iff : s.IsMutationWord [] t ↔ t = s := by
  constructor
  · rintro ⟨⟩
    rfl
  · rintro rfl
    exact .nil _

theorem isMutationWord_cons_iff :
    s.IsMutationWord (k :: w) v ↔ ∃ t, s.IsMutation k t ∧ t.IsMutationWord w v := by
  constructor
  · rintro (_ | ⟨h, h'⟩)
    exact ⟨_, h, h'⟩
  · rintro ⟨t, h, h'⟩
    exact .cons h h'

@[simp]
theorem isMutationWord_singleton_iff : s.IsMutationWord [k] t ↔ s.IsMutation k t := by
  simp [isMutationWord_cons_iff]

theorem IsMutation.isMutationWord (h : s.IsMutation k t) : s.IsMutationWord [k] t :=
  isMutationWord_singleton_iff.mpr h

/-- Concatenating mutation paths gives a mutation path along the concatenated word. -/
theorem IsMutationWord.append (h : s.IsMutationWord w t) (h' : t.IsMutationWord w' v) :
    s.IsMutationWord (w ++ w') v := by
  induction h with
  | nil => exact h'
  | cons hk _ ih => exact .cons hk (ih h')

theorem isMutationWord_append_iff :
    s.IsMutationWord (w ++ w') v ↔ ∃ t, s.IsMutationWord w t ∧ t.IsMutationWord w' v := by
  refine ⟨fun h ↦ ?_, fun ⟨t, h, h'⟩ ↦ h.append h'⟩
  induction w generalizing s with
  | nil => exact ⟨s, .nil s, h⟩
  | cons k w ih =>
    obtain ⟨t, hk, h⟩ := isMutationWord_cons_iff.mp h
    obtain ⟨t', h, h'⟩ := ih h
    exact ⟨t', .cons hk h, h'⟩

/-- A mutation path determines its endpoint. -/
theorem IsMutationWord.eq (h : s.IsMutationWord w t) (h' : s.IsMutationWord w t') : t = t' := by
  induction h generalizing t' with
  | nil => exact (isMutationWord_nil_iff.mp h').symm
  | cons hk _ ih =>
    obtain ⟨_, hk', h'⟩ := isMutationWord_cons_iff.mp h'
    exact ih (hk'.eq hk ▸ h')

/-- Reversing the word of a mutation path gives a mutation path back to the initial seed. -/
theorem IsMutationWord.reverse (h : s.IsMutationWord w t) : t.IsMutationWord w.reverse s := by
  induction h with
  | nil => exact .nil _
  | cons hk _ ih =>
    rw [List.reverse_cons]
    exact ih.append hk.symm.isMutationWord

@[simp]
theorem isMutationWord_reverse_iff : s.IsMutationWord w.reverse t ↔ t.IsMutationWord w s :=
  ⟨fun h ↦ by simpa using h.reverse, IsMutationWord.reverse⟩

/-- Mutating twice in the same direction cancels, provided the first mutation is defined. -/
theorem isMutationWord_cons_cons_self_iff :
    s.IsMutationWord (k :: k :: w) v ↔ IsUnit (s.exchangeElement k) ∧ s.IsMutationWord w v := by
  constructor
  · intro h
    obtain ⟨t, hk, h⟩ := isMutationWord_cons_iff.mp h
    obtain ⟨t', hk', h⟩ := isMutationWord_cons_iff.mp h
    exact ⟨hk.isUnit_exchangeElement, hk.symm.eq hk' ▸ h⟩
  · rintro ⟨hE, h⟩
    exact .cons (s.isMutation_mutation k hE) (.cons (s.isMutation_mutation k hE).symm h)

/-- Adjacent equal directions inside a word cancel, provided the first of them is defined. -/
theorem isMutationWord_append_cons_cons_self_iff :
    s.IsMutationWord (w ++ k :: k :: w') v ↔
      ∃ t, s.IsMutationWord w t ∧ IsUnit (t.exchangeElement k) ∧ t.IsMutationWord w' v := by
  simp only [isMutationWord_append_iff, isMutationWord_cons_cons_self_iff]

/-- The state at the end of a mutation path is the iterated mutation of the initial state. -/
theorem IsMutationWord.state_eq (h : s.IsMutationWord w t) :
    t.state = s.state.mutationWord c w := by
  induction h with
  | nil => exact (ExchangeData.mutationWord_nil c _).symm
  | cons hk _ ih => rw [ih, hk.state_eq, ExchangeData.mutationWord_cons]

theorem IsMutationWord.weights_eq (h : s.IsMutationWord w t) : t.weights = s.weights := by
  induction h with
  | nil => rfl
  | cons hk _ ih => rw [ih, hk.weights_eq]

/-- Mutation paths do not change the frozen coordinates. -/
theorem IsMutationWord.monomial_single_eq_of_notMem_range (h : s.IsMutationWord w t) {i : I}
    (hi : i ∉ Set.range row) :
    t.chart.monomial (Finsupp.single i 1) = s.chart.monomial (Finsupp.single i 1) := by
  induction h with
  | nil => rfl
  | cons hk _ ih =>
    rw [ih, hk.coordinate_eq_of_ne i fun hik ↦ hi ⟨_, hik.symm⟩]

theorem IsMutationWord.admissible_iff (h : s.IsMutationWord w t) :
    t.Admissible ↔ s.Admissible := by
  induction h with
  | nil => rfl
  | cons hk _ ih => exact ih.trans hk.admissible_iff

/-! ### One-step and reachable seeds -/

/-- Two seeds are related by one step when one is a mutation of the other in some direction. -/
def Step (s t : Seed c row u B) : Prop := ∃ k, s.IsMutation k t

theorem step_iff : s.Step t ↔ ∃ k, s.IsMutation k t := Iff.rfl

theorem IsMutation.step (h : s.IsMutation k t) : s.Step t := ⟨k, h⟩

@[symm]
theorem Step.symm (h : s.Step t) : t.Step s :=
  let ⟨k, hk⟩ := h
  ⟨k, hk.symm⟩

theorem step_comm : s.Step t ↔ t.Step s := ⟨Step.symm, Step.symm⟩

/-- A seed is reachable from another by finitely many defined mutations. -/
def Reachable : Seed c row u B → Seed c row u B → Prop := Relation.ReflTransGen Step

theorem reachable_iff_reflTransGen : s.Reachable t ↔ Relation.ReflTransGen Step s t := Iff.rfl

@[refl, simp]
theorem Reachable.refl (s : Seed c row u B) : s.Reachable s := Relation.ReflTransGen.refl

theorem Reachable.rfl : s.Reachable s := Reachable.refl s

theorem Step.reachable (h : s.Step t) : s.Reachable t := Relation.ReflTransGen.single h

theorem IsMutation.reachable (h : s.IsMutation k t) : s.Reachable t := h.step.reachable

@[trans]
theorem Reachable.trans (h : s.Reachable t) (h' : t.Reachable v) : s.Reachable v :=
  Relation.ReflTransGen.trans h h'

theorem IsMutationWord.reachable (h : s.IsMutationWord w t) : s.Reachable t := by
  induction h with
  | nil => exact .refl _
  | cons hk _ ih => exact hk.reachable.trans ih

/-- A seed is reachable exactly when it is the endpoint of a mutation path. -/
theorem reachable_iff_exists_isMutationWord : s.Reachable t ↔ ∃ w, s.IsMutationWord w t := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.reachable⟩
  induction h with
  | refl => exact ⟨[], .nil s⟩
  | tail _ hstep ih =>
    obtain ⟨w, h⟩ := ih
    obtain ⟨k, hk⟩ := hstep
    exact ⟨w ++ [k], h.append hk.isMutationWord⟩

@[symm]
theorem Reachable.symm (h : s.Reachable t) : t.Reachable s := by
  obtain ⟨w, h⟩ := reachable_iff_exists_isMutationWord.mp h
  exact h.reverse.reachable

theorem reachable_comm : s.Reachable t ↔ t.Reachable s := ⟨Reachable.symm, Reachable.symm⟩

theorem reachable_equivalence : Equivalence (Reachable (c := c) (row := row) (u := u) (B := B)) :=
  ⟨Reachable.refl, Reachable.symm, Reachable.trans⟩

/-- Reachability from a reachable seed is reachability from the initial seed. -/
theorem Reachable.reachable_iff (h : s.Reachable t) : t.Reachable v ↔ s.Reachable v :=
  ⟨h.trans, h.symm.trans⟩

/-- Reachability of a reachable seed is reachability of the initial seed. -/
theorem Reachable.reachable_right_iff (h : s.Reachable t) : v.Reachable t ↔ v.Reachable s :=
  ⟨fun h' ↦ h'.trans h.symm, fun h' ↦ h'.trans h⟩

theorem Reachable.exists_state_eq (h : s.Reachable t) :
    ∃ w, t.state = s.state.mutationWord c w :=
  let ⟨w, h⟩ := reachable_iff_exists_isMutationWord.mp h
  ⟨w, h.state_eq⟩

theorem Reachable.weights_eq (h : s.Reachable t) : t.weights = s.weights :=
  let ⟨_, h⟩ := reachable_iff_exists_isMutationWord.mp h
  h.weights_eq

/-- The frozen coordinates are the same in every reachable seed. -/
theorem Reachable.monomial_single_eq_of_notMem_range (h : s.Reachable t) {i : I}
    (hi : i ∉ Set.range row) :
    t.chart.monomial (Finsupp.single i 1) = s.chart.monomial (Finsupp.single i 1) :=
  let ⟨_, h⟩ := reachable_iff_exists_isMutationWord.mp h
  h.monomial_single_eq_of_notMem_range hi

theorem Reachable.admissible_iff (h : s.Reachable t) : t.Admissible ↔ s.Admissible :=
  let ⟨_, h⟩ := reachable_iff_exists_isMutationWord.mp h
  h.admissible_iff

/-! ### Transport of mutation paths -/

section Lift

variable {𝕂' R' B' : Type*} [CommMonoidWithZero 𝕂'] [CommSemiring R'] [Semiring B']
  [Algebra R' B'] {c' : CoefficientSystem 𝕂' R'} {u' : R'ˣ}
  (F : Seed c row u B → Seed c' row u' B')

/-- A map of seeds intertwining one-step mutations transports mutation paths. -/
theorem IsMutationWord.lift (hF : ∀ s k t, s.IsMutation k t → (F s).IsMutation k (F t))
    (h : s.IsMutationWord w t) : (F s).IsMutationWord w (F t) := by
  induction h with
  | nil => exact .nil _
  | cons hk _ ih => exact .cons (hF _ _ _ hk) ih

/-- If a map of seeds intertwines one-step mutations and reflects invertibility of the exchange
element of `s` in direction `k`, then every mutation of the image of `s` in direction `k` is the
image of a mutation of `s`. -/
theorem exists_isMutation_of_lift
    (hF : ∀ s k t, s.IsMutation k t → (F s).IsMutation k (F t))
    (hunit : IsUnit ((F s).exchangeElement k) → IsUnit (s.exchangeElement k))
    {t' : Seed c' row u' B'} (h : (F s).IsMutation k t') :
    ∃ t, s.IsMutation k t ∧ F t = t' :=
  have hE := hunit h.isUnit_exchangeElement
  ⟨_, s.isMutation_mutation k hE, (hF _ _ _ (s.isMutation_mutation k hE)).eq h⟩

/-- If a map of seeds intertwines one-step mutations and reflects invertibility of the exchange
elements of the seeds reachable from `s`, then every mutation path from the image of `s` is the
image of a mutation path. -/
theorem exists_isMutationWord_of_lift
    (hF : ∀ s k t, s.IsMutation k t → (F s).IsMutation k (F t))
    (hunit : ∀ t, s.Reachable t → ∀ k, IsUnit ((F t).exchangeElement k) →
      IsUnit (t.exchangeElement k))
    {t' : Seed c' row u' B'} (h : (F s).IsMutationWord w t') :
    ∃ t, s.IsMutationWord w t ∧ F t = t' := by
  induction w generalizing s with
  | nil => exact ⟨s, .nil s, (isMutationWord_nil_iff.mp h).symm⟩
  | cons k w ih =>
    obtain ⟨t₁', hk', h⟩ := isMutationWord_cons_iff.mp h
    obtain ⟨t₁, hk, rfl⟩ := exists_isMutation_of_lift F hF (hunit s .rfl k) hk'
    obtain ⟨t, ht, rfl⟩ := ih (fun t ht ↦ hunit t (hk.reachable.trans ht)) h
    exact ⟨t, .cons hk ht, rfl⟩

end Lift

section Map

variable {C : Type*} [Semiring C] [Algebra R C]

theorem IsMutationWord.map (h : s.IsMutationWord w t) (f : B →ₐ[R] C)
    (hf : Function.Injective f) :
    (s.map f hf).IsMutationWord w (t.map f hf) :=
  h.lift (fun s ↦ s.map f hf) fun _ _ _ hk ↦ hk.map f hf

/-- Along an injective ambient map reflecting invertibility of the exchange elements of the seeds
reachable from `s`, the mutation paths from the transported seed are exactly the transports of
mutation paths. -/
theorem isMutationWord_map_iff (f : B →ₐ[R] C) (hf : Function.Injective f)
    (hunit : ∀ t, s.Reachable t → ∀ k, IsUnit (f (t.exchangeElement k)) →
      IsUnit (t.exchangeElement k))
    {t' : Seed c row u C} :
    (s.map f hf).IsMutationWord w t' ↔ ∃ t, s.IsMutationWord w t ∧ t.map f hf = t' := by
  refine ⟨exists_isMutationWord_of_lift (fun s ↦ s.map f hf) (fun _ _ _ hk ↦ hk.map f hf)
    (fun t ht k hE ↦ ?_), fun ⟨t, h, ht⟩ ↦ ht ▸ h.map f hf⟩
  rw [exchangeElement_map] at hE
  exact hunit t ht k hE

theorem Step.map (h : s.Step t) (f : B →ₐ[R] C) (hf : Function.Injective f) :
    (s.map f hf).Step (t.map f hf) :=
  let ⟨_, hk⟩ := h
  (hk.map f hf).step

/-- Along an injective ambient map reflecting invertibility of the exchange elements of `s`, the
one-step neighbours of the transported seed are exactly the transports of one-step
neighbours. -/
theorem step_map_iff (f : B →ₐ[R] C) (hf : Function.Injective f)
    (hunit : ∀ k, IsUnit (f (s.exchangeElement k)) → IsUnit (s.exchangeElement k))
    {t' : Seed c row u C} :
    (s.map f hf).Step t' ↔ ∃ t, s.Step t ∧ t.map f hf = t' := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨t, h, ht⟩ ↦ ht ▸ h.map f hf⟩
  obtain ⟨t, h, ht⟩ := exists_isMutation_of_lift (fun s ↦ s.map f hf)
    (fun _ _ _ hk ↦ hk.map f hf) (fun hE ↦ hunit k (by rwa [exchangeElement_map] at hE)) hk
  exact ⟨t, h.step, ht⟩

theorem Reachable.map (h : s.Reachable t) (f : B →ₐ[R] C) (hf : Function.Injective f) :
    (s.map f hf).Reachable (t.map f hf) :=
  let ⟨_, h⟩ := reachable_iff_exists_isMutationWord.mp h
  (h.map f hf).reachable

/-- Along an injective ambient map reflecting invertibility of the exchange elements of the seeds
reachable from `s`, the seeds reachable from the transported seed are exactly the transports of
reachable seeds. -/
theorem reachable_map_iff (f : B →ₐ[R] C) (hf : Function.Injective f)
    (hunit : ∀ t, s.Reachable t → ∀ k, IsUnit (f (t.exchangeElement k)) →
      IsUnit (t.exchangeElement k))
    {t' : Seed c row u C} :
    (s.map f hf).Reachable t' ↔ ∃ t, s.Reachable t ∧ t.map f hf = t' := by
  simp only [reachable_iff_exists_isMutationWord, isMutationWord_map_iff f hf hunit]
  exact ⟨fun ⟨w, t, h, ht⟩ ↦ ⟨t, ⟨w, h⟩, ht⟩, fun ⟨t, ⟨w, h⟩, ht⟩ ↦ ⟨w, t, h, ht⟩⟩

end Map

section Coefficients

variable {𝕂' : Type*} [CommMonoidWithZero 𝕂'] {c' : CoefficientSystem 𝕂' R}

theorem IsMutationWord.mapCoefficients (h : s.IsMutationWord w t) (f : c.Hom c') :
    (s.mapCoefficients f).IsMutationWord w (t.mapCoefficients f) :=
  h.lift (fun s ↦ s.mapCoefficients f) fun _ _ _ hk ↦ hk.mapCoefficients f

/-- A morphism of coefficient systems identifies the mutation paths of a seed with those of its
coefficient transport. -/
theorem isMutationWord_mapCoefficients_iff (f : c.Hom c') {t' : Seed c' row u B} :
    (s.mapCoefficients f).IsMutationWord w t' ↔
      ∃ t, s.IsMutationWord w t ∧ t.mapCoefficients f = t' :=
  ⟨exists_isMutationWord_of_lift (fun s ↦ s.mapCoefficients f)
    (fun _ _ _ hk ↦ hk.mapCoefficients f)
    (fun t _ k hE ↦ by rwa [exchangeElement_mapCoefficients] at hE),
    fun ⟨t, h, ht⟩ ↦ ht ▸ h.mapCoefficients f⟩

theorem Step.mapCoefficients (h : s.Step t) (f : c.Hom c') :
    (s.mapCoefficients f).Step (t.mapCoefficients f) :=
  let ⟨_, hk⟩ := h
  (hk.mapCoefficients f).step

/-- A morphism of coefficient systems identifies the one-step neighbours of a seed with those
of its coefficient transport. -/
theorem step_mapCoefficients_iff (f : c.Hom c') {t' : Seed c' row u B} :
    (s.mapCoefficients f).Step t' ↔ ∃ t, s.Step t ∧ t.mapCoefficients f = t' := by
  simp only [step_iff, ← isMutationWord_singleton_iff, isMutationWord_mapCoefficients_iff]
  exact ⟨fun ⟨k, t, h, ht⟩ ↦ ⟨t, ⟨k, h⟩, ht⟩, fun ⟨t, ⟨k, h⟩, ht⟩ ↦ ⟨k, t, h, ht⟩⟩

theorem Reachable.mapCoefficients (h : s.Reachable t) (f : c.Hom c') :
    (s.mapCoefficients f).Reachable (t.mapCoefficients f) :=
  let ⟨_, h⟩ := reachable_iff_exists_isMutationWord.mp h
  (h.mapCoefficients f).reachable

/-- A morphism of coefficient systems identifies the seeds reachable from a seed with those
reachable from its coefficient transport. -/
theorem reachable_mapCoefficients_iff (f : c.Hom c') {t' : Seed c' row u B} :
    (s.mapCoefficients f).Reachable t' ↔ ∃ t, s.Reachable t ∧ t.mapCoefficients f = t' := by
  simp only [reachable_iff_exists_isMutationWord, isMutationWord_mapCoefficients_iff]
  exact ⟨fun ⟨w, t, h, ht⟩ ↦ ⟨t, ⟨w, h⟩, ht⟩, fun ⟨t, ⟨w, h⟩, ht⟩ ↦ ⟨w, t, h, ht⟩⟩

end Coefficients

end TauCeti.Seed
