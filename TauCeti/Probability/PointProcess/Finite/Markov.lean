/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Papangelou
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Markov functions and the Hammersley–Clifford–Ripley–Kelly theorem

Let `r` be a relation on a type `α`. A finite set is a *clique* of `r` if its points are pairwise
related. A function `h` on the finite subsets of `α` is a *Markov function* for `r` if it is
hereditary and, at `h x ≠ 0` and `ξ ∉ x`, the ratio `h (x ∪ {ξ}) / h x` depends on `x` only
through the points of `x` related to `ξ` (Møller and Waagepetersen, Definition 6.3). The values
lie in any commutative group with zero, such as `ℝ≥0` or `ℝ`.

## Main results

* `TauCeti.Probability.IsClique`, `TauCeti.Probability.IsMarkovFunction`: cliques and Markov
  functions.
* `TauCeti.Probability.isMarkovFunction_iff`, the Hammersley–Clifford–Ripley–Kelly theorem: for
  a reflexive relation, `h` is a Markov function iff `h x = ∏_{y ⊆ x} φ y` for an interaction
  function `φ` equal to `1` off the cliques (Møller and Waagepetersen, Theorem 6.1; van Lieshout
  (2000), Theorem 2.2; Ripley and Kelly (1977)).
* `TauCeti.Probability.isMarkovFunction_of_prod_powerset`: the converse direction holds for
  every relation.
* `TauCeti.Probability.papangelou_eq_prod`: the Papangelou intensity of such a product is
  `∏_{y ⊆ x} φ (y ∪ {ξ})`.
* `TauCeti.Probability.eq_of_prod_powerset_eq`: the interaction function is unique where `h` is
  nonzero.
* `TauCeti.Probability.IsMarkovFunction.union_mul_eq_mul_union`: points of `a` unrelated to the
  points of a disjoint `b` can be added independently: `h (a ∪ b ∪ c) h c = h (a ∪ c) h (b ∪ c)`.
* `TauCeti.Probability.markov_density_factorization`: a Markov function factorises across two
  disjoint sets with no point of the first related to a point of the second.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 6.3.
* M. N. M. van Lieshout, *Markov Point Processes and Their Applications*, Imperial College
  Press, 2000, Section 2.2.
* B. D. Ripley and F. P. Kelly, Markov point processes, *J. London Math. Soc.* (2) 15 (1977),
  188–192.

The definitions and the proofs are adapted from `MSSS/GibbsPointProcesses/Finite.lean` of
https://github.com/bjbraams/lean-MSSS (`IsConfigClique`, `IsMarkovFunction`,
`isMarkovFunction_iff`, `papangelou_markov`, `markov_density_factorization`).
-/

public section

namespace TauCeti.Probability

variable {α M : Type*}

section Clique

variable {r : α → α → Prop} {y z : Finset α} {a : α}

/-- A finite set is a *clique* of the relation `r` if any two of its points, equal or not, are
related. -/
def IsClique (r : α → α → Prop) (y : Finset α) : Prop :=
  ∀ ξ ∈ y, ∀ η ∈ y, r ξ η

theorem isClique_def : IsClique r y ↔ ∀ ξ ∈ y, ∀ η ∈ y, r ξ η :=
  Iff.rfl

@[simp]
theorem isClique_empty : IsClique r ∅ := by
  simp [isClique_def]

@[simp]
theorem isClique_singleton : IsClique r {a} ↔ r a a := by
  simp [isClique_def]

/-- Adding a point `a` to a finite set gives a clique exactly when `a` is related to itself, `a`
and every point of the set are related both ways, and the set is a clique. -/
@[simp]
theorem isClique_insert [DecidableEq α] :
    IsClique r (insert a y) ↔ r a a ∧ (∀ b ∈ y, r a b ∧ r b a) ∧ IsClique r y := by
  simp only [isClique_def, Finset.mem_insert, forall_eq_or_imp]
  exact ⟨fun h ↦ ⟨h.1.1, fun b hb ↦ ⟨h.1.2 b hb, (h.2 b hb).1⟩, fun ξ hξ ↦ (h.2 ξ hξ).2⟩,
    fun h ↦ ⟨⟨h.1, fun b hb ↦ (h.2.1 b hb).1⟩, fun ξ hξ ↦ ⟨(h.2.1 ξ hξ).2, h.2.2 ξ hξ⟩⟩⟩

/-- A subset of a clique is a clique. -/
theorem IsClique.subset (hy : IsClique r y) (hzy : z ⊆ y) : IsClique r z :=
  fun ξ hξ η hη ↦ hy ξ (hzy hξ) η (hzy hη)

/-- For a reflexive relation, a clique is a set whose distinct points are pairwise related. -/
theorem isClique_iff_pairwise (hrefl : ∀ ξ, r ξ ξ) :
    IsClique r y ↔ (y : Set α).Pairwise r := by
  have : Std.Refl r := ⟨hrefl⟩
  rw [Set.pairwise_iff_of_refl, isClique_def]
  simp only [Finset.mem_coe]

end Clique

variable [DecidableEq α]

section MarkovFunction

variable [GroupWithZero M] {r : α → α → Prop} [DecidableRel r] {h : Finset α → M}

/-- A function `h` on finite sets is a *Markov function* for the relation `r` if it is
hereditary and, at `h x ≠ 0` and `ξ ∉ x`, the ratio `h (x ∪ {ξ}) / h x` depends on `x` only
through the points of `x` related to `ξ`. -/
def IsMarkovFunction (r : α → α → Prop) [DecidableRel r] (h : Finset α → M) : Prop :=
  IsHereditary h ∧ ∀ x ξ, h x ≠ 0 → ξ ∉ x →
    h (insert ξ x) / h x = h (insert ξ (x.filter (r ξ))) / h (x.filter (r ξ))

theorem isMarkovFunction_def :
    IsMarkovFunction r h ↔ IsHereditary h ∧ ∀ x ξ, h x ≠ 0 → ξ ∉ x →
      h (insert ξ x) / h x = h (insert ξ (x.filter (r ξ))) / h (x.filter (r ξ)) :=
  Iff.rfl

/-- A Markov function is hereditary. -/
theorem IsMarkovFunction.isHereditary (hM : IsMarkovFunction r h) : IsHereditary h :=
  hM.1

/-- The Papangelou intensity of a Markov function at `h x ≠ 0` and `ξ ∉ x` depends only on the
points of `x` related to `ξ`. -/
theorem IsMarkovFunction.papangelou_eq (hM : IsMarkovFunction r h) {x : Finset α} {ξ : α}
    (hx : h x ≠ 0) (hξ : ξ ∉ x) : papangelou h x ξ = papangelou h (x.filter (r ξ)) ξ := by
  rw [papangelou_def, papangelou_def, hM.2 x ξ hx hξ]

end MarkovFunction

section ProductOfInteractions

omit [DecidableEq α] in
/-- A product of interactions over the subsets is hereditary. -/
theorem isHereditary_of_prod_powerset [CommMonoidWithZero M] {h φ : Finset α → M}
    (hφ : ∀ x, h x = ∏ y ∈ x.powerset, φ y) : IsHereditary h := by
  classical
  refine isHereditary_def.2 fun x y hyx hx hy ↦ hx ?_
  rw [hφ x, ← Finset.prod_sdiff (Finset.powerset_mono.mpr hyx), ← hφ y, hy, mul_zero]

omit [DecidableEq α] in
/-- The interaction function of a product over the subsets is unique where the product is
nonzero: two factorisations of `h` agree on every `y` with `h y ≠ 0`. -/
theorem eq_of_prod_powerset_eq [CommMonoidWithZero M] [IsLeftCancelMulZero M] {h φ ψ : Finset α → M}
    (hφ : ∀ x, h x = ∏ y ∈ x.powerset, φ y) (hψ : ∀ x, h x = ∏ y ∈ x.powerset, ψ y)
    {y : Finset α} (hy : h y ≠ 0) : φ y = ψ y := by
  classical
  induction y using Finset.strongInduction with
  | H y ih =>
    have hmem : y ∈ y.powerset := Finset.mem_powerset.mpr subset_rfl
    have heq : ∏ z ∈ y.powerset.erase y, φ z = ∏ z ∈ y.powerset.erase y, ψ z := by
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
      have hzy := Finset.mem_powerset.mp hz
      exact ih z (Finset.ssubset_iff_subset_ne.mpr ⟨hzy, hne⟩)
        ((isHereditary_of_prod_powerset hφ).ne_zero hzy hy)
    have hne : ∏ z ∈ y.powerset.erase y, φ z ≠ 0 := by
      refine left_ne_zero_of_mul (a := _) (b := φ y) ?_
      rwa [Finset.prod_erase_mul _ _ hmem, ← hφ]
    have h' := (hφ y).symm.trans (hψ y)
    rw [← Finset.prod_erase_mul _ _ hmem, ← Finset.prod_erase_mul _ _ hmem, heq] at h'
    exact mul_left_cancel₀ (heq ▸ hne) h'

end ProductOfInteractions

variable [CommGroupWithZero M]

/-- The Papangelou intensity of a product of interactions: if `h x = ∏_{y ⊆ x} φ y` for every
`x`, `h x ≠ 0` and `ξ ∉ x`, then `papangelou h x ξ = ∏_{y ⊆ x} φ (y ∪ {ξ})`. -/
theorem papangelou_eq_prod {h φ : Finset α → M} (hφ : ∀ x, h x = ∏ y ∈ x.powerset, φ y)
    {x : Finset α} {ξ : α} (hx : h x ≠ 0) (hξ : ξ ∉ x) :
    papangelou h x ξ = ∏ y ∈ x.powerset, φ (insert ξ y) := by
  rw [papangelou_def, hφ (insert ξ x), Finset.prod_powerset_insert hξ, ← hφ x,
    mul_div_cancel_left₀ _ hx]

section Construction

variable {r : α → α → Prop}

/-- Adding a point `ξ` to the subsets of `x` leaves only the factors supported by the points
related to `ξ`, when the interaction is `1` off the cliques. -/
private lemma prod_powerset_insert_filter [DecidableRel r] {φ : Finset α → M}
    (hφ : ∀ y, ¬ IsClique r y → φ y = 1) (x : Finset α) (ξ : α) :
    ∏ y ∈ x.powerset, φ (insert ξ y) = ∏ y ∈ (x.filter (r ξ)).powerset, φ (insert ξ y) := by
  refine (Finset.prod_subset (Finset.powerset_mono.mpr (Finset.filter_subset _ _))
    fun y hy hnf ↦ hφ _ fun hc ↦ hnf ?_).symm
  refine Finset.mem_powerset.2 fun z hz ↦ Finset.mem_filter.2 ⟨Finset.mem_powerset.mp hy hz, ?_⟩
  exact ((isClique_insert.1 hc).2.1 z hz).1

open Classical in
/-- The interaction function of the Hammersley–Clifford–Ripley–Kelly theorem: on a clique, the
value of `f` divided by the product of the interactions of the proper subsets; `1` elsewhere. -/
private noncomputable def markovPotential (r : α → α → Prop) (f : Finset α → M)
    (s : Finset α) : M :=
  if IsClique r s then
    f s / ∏ y ∈ (s.powerset.erase s).attach, markovPotential r f y.val
  else 1
termination_by s.card
decreasing_by
  obtain ⟨hne, hy⟩ := Finset.mem_erase.mp y.property
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hy, hne⟩)

private lemma markovPotential_of_isClique (f : Finset α → M) {s : Finset α}
    (hs : IsClique r s) :
    markovPotential r f s = f s / ∏ y ∈ s.powerset.erase s, markovPotential r f y := by
  rw [markovPotential]
  simp only [hs, ↓reduceIte, Finset.prod_attach]

private lemma markovPotential_of_not_isClique (f : Finset α → M) {s : Finset α}
    (hs : ¬ IsClique r s) : markovPotential r f s = 1 := by
  rw [markovPotential]
  simp only [hs, ↓reduceIte]

/-- A Markov function for a reflexive relation is the product of the interactions
`markovPotential` over the subsets. On a non-clique `x`, with `ξ` and `η` in `x` unrelated, the
Markov property at `a = x \ {ξ}` recovers `f x` from the values on proper subsets. -/
private lemma eq_prod_markovPotential [DecidableRel r] (hrefl : ∀ ξ, r ξ ξ)
    {f : Finset α → M} (hf : IsMarkovFunction r f) (x : Finset α) :
    f x = ∏ z ∈ x.powerset, markovPotential r f z := by
  induction x using Finset.strongInduction with
  | H x ih =>
    have hprod := Finset.prod_erase_mul x.powerset (markovPotential r f)
      (Finset.mem_powerset.mpr subset_rfl)
    by_cases hq : ∏ y ∈ x.powerset.erase x, markovPotential r f y = 0
    · obtain ⟨y, hy, hy0⟩ := Finset.prod_eq_zero_iff.mp hq
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hy
      have hyx := Finset.mem_powerset.mp hsub
      have hfy : f y = 0 := by
        rw [ih y (Finset.ssubset_iff_subset_ne.mpr ⟨hyx, hne⟩)]
        exact Finset.prod_eq_zero (Finset.mem_powerset.mpr subset_rfl) hy0
      rw [← hprod, hq, zero_mul, hf.isHereditary.eq_zero_of_subset hyx hfy]
    by_cases hc : IsClique r x
    · rw [← hprod, markovPotential_of_isClique f hc, mul_div_cancel₀ _ hq]
    have hpos : ∀ y ⊂ x, f y ≠ 0 := fun y hy ↦ by
      rw [ih y hy]
      refine Finset.prod_ne_zero_iff.mpr fun z hz hz0 ↦ hq (Finset.prod_eq_zero ?_ hz0)
      have hzx := lt_of_le_of_lt (Finset.mem_powerset.mp hz) hy
      exact Finset.mem_erase.mpr ⟨hzx.ne, Finset.mem_powerset.mpr hzx.le⟩
    simp only [isClique_def, not_forall] at hc
    obtain ⟨ξ, hξ, η, hη, hrel⟩ := hc
    set a := x.erase ξ
    set b := a.filter (r ξ)
    have hξa : ξ ∉ a := Finset.notMem_erase _ _
    have hξb : ξ ∉ b := fun h ↦ hξa (Finset.filter_subset _ _ h)
    have hxa : insert ξ a = x := Finset.insert_erase hξ
    have ha : a ⊂ x := Finset.erase_ssubset hξ
    have hb : b ⊂ x := lt_of_le_of_lt (Finset.filter_subset _ _) ha
    have hxb : insert ξ b ⊂ x := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨hxa ▸ Finset.insert_subset_insert ξ (Finset.filter_subset _ _), fun h ↦ hrel ?_⟩
      have hηb : η ∈ insert ξ b := h.symm ▸ hη
      have hne : η ≠ ξ := fun h ↦ hrel (h ▸ hrefl ξ)
      exact (Finset.mem_filter.mp ((Finset.mem_insert.mp hηb).resolve_left hne)).2
    have hx : ∏ z ∈ x.powerset, markovPotential r f z = f a * (f (insert ξ b) / f b) := by
      rw [← hxa, Finset.prod_powerset_insert hξa, ← ih a ha,
        prod_powerset_insert_filter (fun _ ↦ markovPotential_of_not_isClique f) a ξ,
        ih (insert ξ b) hxb, Finset.prod_powerset_insert hξb, ← ih b hb,
        mul_div_cancel_left₀ _ (hpos b hb)]
    rw [hx, ← hf.2 a ξ (hpos a ha) hξa, hxa, mul_div_cancel₀ _ (hpos a ha)]

/-- A product of interactions over the subsets, with interaction `1` on every set that is not
a clique of `r`, is a Markov function for `r`. -/
theorem isMarkovFunction_of_prod_powerset [DecidableRel r] {h φ : Finset α → M}
    (hcl : ∀ y, ¬ IsClique r y → φ y = 1) (hφ : ∀ x, h x = ∏ y ∈ x.powerset, φ y) :
    IsMarkovFunction r h := by
  refine ⟨isHereditary_of_prod_powerset hφ, fun x ξ hx hξ ↦ ?_⟩
  have hξf : ξ ∉ x.filter (r ξ) := fun h ↦ hξ (Finset.filter_subset _ _ h)
  have hxf := (isHereditary_of_prod_powerset hφ).ne_zero (Finset.filter_subset (r ξ) x) hx
  rw [← papangelou_def, ← papangelou_def, papangelou_eq_prod hφ hx hξ,
    papangelou_eq_prod hφ hxf hξf, prod_powerset_insert_filter hcl]

/-- **Hammersley–Clifford–Ripley–Kelly theorem.** For a reflexive relation `r`, a function `h`
on finite sets is a Markov function iff `h x = ∏_{y ⊆ x} φ y` for some interaction function `φ`
equal to `1` on every set that is not a clique. Each side makes `h` hereditary. -/
theorem isMarkovFunction_iff (r : α → α → Prop) [DecidableRel r] (hrefl : ∀ ξ, r ξ ξ)
    {h : Finset α → M} :
    IsMarkovFunction r h ↔
      ∃ φ : Finset α → M, (∀ y, ¬ IsClique r y → φ y = 1) ∧
        ∀ x, h x = ∏ y ∈ x.powerset, φ y :=
  ⟨fun hM ↦ ⟨markovPotential r h, fun _ ↦ markovPotential_of_not_isClique h,
    eq_prod_markovPotential hrefl hM⟩,
    fun ⟨_, hcl, hφ⟩ ↦ isMarkovFunction_of_prod_powerset hcl hφ⟩

end Construction

section Factorization

variable {r : α → α → Prop} [DecidableRel r] {h : Finset α → M}

/-- Points of `a` that are related to no point of a disjoint set `b` can be added to a
configuration independently of `b`: `h (a ∪ b ∪ c) * h c = h (a ∪ c) * h (b ∪ c)`. -/
theorem IsMarkovFunction.union_mul_eq_mul_union (hM : IsMarkovFunction r h) {a b : Finset α}
    (hab : Disjoint a b) (hrel : ∀ ξ ∈ a, ∀ η ∈ b, ¬ r ξ η) (c : Finset α) :
    h (a ∪ b ∪ c) * h c = h (a ∪ c) * h (b ∪ c) := by
  induction a using Finset.induction_on with
  | empty => simp [mul_comm]
  | @insert ξ a hξa ih =>
    have hab' : Disjoint a b := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hab
    have ih := ih hab' fun z hz ↦ hrel z (Finset.mem_insert_of_mem hz)
    simp only [Finset.insert_union]
    by_cases hξc : ξ ∈ a ∪ c
    · have hξbc : ξ ∈ a ∪ b ∪ c := by
        simp only [Finset.mem_union] at hξc ⊢
        tauto
      rwa [Finset.insert_eq_of_mem hξc, Finset.insert_eq_of_mem hξbc]
    have hξb : ξ ∉ b := Finset.disjoint_left.mp hab (Finset.mem_insert_self _ _)
    have hξbc : ξ ∉ a ∪ b ∪ c := by
      simp only [Finset.mem_union, not_or] at hξc ⊢
      exact ⟨⟨hξc.1, hξb⟩, hξc.2⟩
    have hfilter : (a ∪ b ∪ c).filter (r ξ) = (a ∪ c).filter (r ξ) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨(ha | hb) | hc, hr⟩
        · exact ⟨Or.inl ha, hr⟩
        · exact (hrel ξ (Finset.mem_insert_self _ _) z hb hr).elim
        · exact ⟨Or.inr hc, hr⟩
      · rintro ⟨ha | hc, hr⟩
        · exact ⟨Or.inl (Or.inl ha), hr⟩
        · exact ⟨Or.inr hc, hr⟩
    have hsub : a ∪ c ⊆ a ∪ b ∪ c := Finset.union_subset_union_left Finset.subset_union_left
    by_cases hz : h (a ∪ b ∪ c) = 0
    · rw [hz, zero_mul, eq_comm, mul_eq_zero] at ih
      rw [hM.isHereditary.eq_zero_of_subset (Finset.subset_insert _ _) hz, zero_mul, eq_comm,
        mul_eq_zero]
      exact ih.imp_left (hM.isHereditary.eq_zero_of_subset (Finset.subset_insert _ _))
    have hz' := hM.isHereditary.ne_zero hsub hz
    have hr : papangelou h (a ∪ b ∪ c) ξ = papangelou h (a ∪ c) ξ := by
      rw [hM.papangelou_eq hz hξbc, hfilter, ← hM.papangelou_eq hz' hξc]
    rw [← hM.isHereditary.papangelou_mul, ← hM.isHereditary.papangelou_mul, hr, mul_assoc, ih,
      mul_assoc]

/-- A Markov function factorises across two disjoint sets `A` and `B` with no point of `A`
related to a point of `B`: `h x = g (x \ B) * k (x \ A)` for some functions `g` and `k`. -/
theorem markov_density_factorization (hM : IsMarkovFunction r h) {A B : Set α}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (hAB : Disjoint A B)
    (hrel : ∀ a ∈ A, ∀ b ∈ B, ¬ r a b) :
    ∃ g k : Finset α → M, ∀ x, h x = g (x.filter (· ∉ B)) * k (x.filter (· ∉ A)) := by
  refine ⟨h, fun y ↦ h y / h (y.filter (· ∉ B)), fun x ↦ ?_⟩
  set a := x.filter (· ∈ A)
  set b := x.filter (· ∈ B)
  set c := (x.filter (· ∉ A)).filter (· ∉ B)
  have hac : a ∪ c = x.filter (· ∉ B) := by
    ext z
    simp only [a, c, Finset.mem_union, Finset.mem_filter]
    by_cases hz : z ∈ A
    · simp [hz, Set.disjoint_left.mp hAB hz]
    · simp [hz]
  have hbc : b ∪ c = x.filter (· ∉ A) := by
    ext z
    simp only [b, c, Finset.mem_union, Finset.mem_filter]
    by_cases hz : z ∈ B
    · simp [hz, Set.disjoint_right.mp hAB hz]
    · simp [hz]
  have hx : a ∪ b ∪ c = x := by
    rw [Finset.union_assoc, hbc, Finset.filter_union_filter_not_eq]
  have hab : Disjoint a b := Finset.disjoint_left.mpr fun z hza hzb ↦
    Set.disjoint_left.mp hAB (Finset.mem_filter.mp hza).2 (Finset.mem_filter.mp hzb).2
  have hp := hM.union_mul_eq_mul_union hab (fun ξ hξ η hη ↦
    hrel ξ (Finset.mem_filter.mp hξ).2 η (Finset.mem_filter.mp hη).2) c
  rw [hx, hac, hbc] at hp
  have hcx : c ⊆ x := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  dsimp only
  by_cases hc : h c = 0
  · rw [hM.isHereditary.eq_zero_of_subset hcx hc, hc, div_zero, mul_zero]
  · rw [← mul_div_assoc, ← hp, mul_div_cancel_right₀ _ hc]

end Factorization

end TauCeti.Probability
