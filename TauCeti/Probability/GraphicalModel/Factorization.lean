/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.GraphicalModel.UndirectedMarkov
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Factorization of a law according to an undirected graph

Let `p` be a law on finitely many variables with finite state spaces, indexed by the vertices of
a simple graph `G`. The law *factorizes* according to `G` (`SimpleGraph.Factorizes`) when it is a
product, over the complete sets `C` of `G`, of nonnegative functions `ψ C` that depend only on the
variables in `C`. This is the form in which graphical models are usually specified, and the
Hammersley–Clifford theorem shows that for positive laws it is equivalent to the Markov
properties of `SimpleGraph.IsGlobalMarkov` and its relatives.

This file proves the direction that holds for every law: a law that factorizes according to `G`
is globally Markov for `G`. The input from probability is the factorization criterion of
conditional independence, `TauCeti.GraphicalModel.condIndep_of_eq_mul`: if `p = f * g` with `f` a
function of the variables in `A ∪ S` and `g` a function of those in `B ∪ S`, and `A ∩ B ⊆ S`,
then `A ⊥ B | S`. The input from graph theory is that, if `S` separates `A` from `B`,
every complete set lies either in `A' ∪ S`, where `A'` is the set of vertices reached from `A` by
walks avoiding `S`, or outside `A'`.

## Main definitions

* `SimpleGraph.Factorizes G p`: `p` is a product of functions of the complete sets of `G`.

## Main statements

* `SimpleGraph.Factorizes.isGlobalMarkov`: a law that factorizes according to `G` is globally
  Markov for `G`.
* `SimpleGraph.factorizes_iff_exists_maximal`: the products over the complete sets and over the
  maximal complete sets give the same laws.
* `SimpleGraph.factorizes_of_isClique`, `SimpleGraph.Factorizes.mul`,
  `SimpleGraph.factorizes_prod`: introduction and product-closure rules for factorization.

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019: Definitions 4.8 and 4.9 and Theorem 4.10.
* S. L. Lauritzen, *Graphical Models*, Oxford University Press, 1996, §3.2.1, Proposition 3.8.
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace SimpleGraph

open TauCeti.GraphicalModel

variable {V : Type*} [Fintype V] {X : V → Type*}

open Classical in
/-- The law `p` *factorizes* according to `G` when it is a product, over the complete sets `C` of
`G`, of nonnegative functions `ψ C` that depend only on the variables in `C`. -/
def Factorizes (G : SimpleGraph V) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∃ ψ : Finset V → (∀ v, X v) → ℝ≥0, (∀ C, DependsOn (ψ C) (C : Set V)) ∧
    ∀ x, p x = ∏ C ∈ univ.filter (fun C : Finset V => G.IsClique (C : Set V)), ψ C x

variable {G H : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}

open Classical in
theorem factorizes_def : G.Factorizes p ↔
    ∃ ψ : Finset V → (∀ v, X v) → ℝ≥0, (∀ C, DependsOn (ψ C) (C : Set V)) ∧
      ∀ x, p x = ∏ C ∈ univ.filter (fun C : Finset V => G.IsClique (C : Set V)), ψ C x :=
  Iff.rfl

/-- A product over the sets satisfying a predicate `P` that only complete sets satisfy is a
product over all sets, with factor `1` off `P`, in particular on every set that is not
complete. -/
private theorem exists_prod_univ_of_prod_filter {P : Finset V → Prop} [DecidablePred P]
    (hP : ∀ C, P C → G.IsClique (C : Set V)) {ψ : Finset V → (∀ v, X v) → ℝ≥0}
    (hψ : ∀ C, DependsOn (ψ C) (C : Set V)) (hp : ∀ x, p x = ∏ C ∈ univ.filter P, ψ C x) :
    ∃ ψ : Finset V → (∀ v, X v) → ℝ≥0, (∀ C, DependsOn (ψ C) (C : Set V)) ∧
      (∀ C : Finset V, ¬G.IsClique (C : Set V) → ψ C = 1) ∧ ∀ x, p x = ∏ C, ψ C x := by
  refine ⟨fun C => if P C then ψ C else 1, fun C => ?_,
    fun C hC => by simp [mt (hP C) hC], fun x => ?_⟩
  · dsimp only
    split_ifs
    exacts [hψ C, (dependsOn_const 1).mono (Set.empty_subset _)]
  · rw [hp, prod_filter]
    refine prod_congr rfl fun C _ => ?_
    by_cases hC : P C <;> simp [hC]

/-- `p` factorizes according to `G` exactly when it is a product over all sets `C` of functions
`ψ C` of the variables in `C`, with `ψ C = 1` when `C` is not complete. -/
theorem factorizes_iff_exists_prod_univ : G.Factorizes p ↔
    ∃ ψ : Finset V → (∀ v, X v) → ℝ≥0, (∀ C, DependsOn (ψ C) (C : Set V)) ∧
      (∀ C : Finset V, ¬G.IsClique (C : Set V) → ψ C = 1) ∧ ∀ x, p x = ∏ C, ψ C x := by
  classical
  rw [factorizes_def]
  constructor
  · rintro ⟨ψ, hψ, hp⟩
    exact exists_prod_univ_of_prod_filter (fun _ h => h) hψ hp
  · rintro ⟨ψ, hψ, h1, hp⟩
    refine ⟨ψ, hψ, fun x => ?_⟩
    rw [hp]
    refine (prod_filter_of_ne fun C _ hC => ?_).symm
    by_contra hn
    exact hC (by rw [h1 C hn, Pi.one_apply])

open Classical in
/-- The products over the complete sets and over the maximal complete sets of `G` give the same
laws: `p` factorizes according to `G` exactly when it is a product, over the maximal complete
sets `C` of `G`, of functions `ψ C` of the variables in `C`. -/
theorem factorizes_iff_exists_maximal : G.Factorizes p ↔
    ∃ ψ : Finset V → (∀ v, X v) → ℝ≥0, (∀ C, DependsOn (ψ C) (C : Set V)) ∧
      ∀ x, p x = ∏ C ∈ univ.filter (fun C : Finset V => Maximal G.IsClique (C : Set V)),
        ψ C x := by
  rw [factorizes_iff_exists_prod_univ]
  constructor
  · rintro ⟨ψ, hψ, h1, hp⟩
    -- Send each complete set to a maximal complete set containing it, and multiply the factors
    -- of the complete sets sent to the same maximal one.
    have hmax : ∀ C : Finset V, G.IsClique (C : Set V) →
        ∃ M : Finset V, C ⊆ M ∧ Maximal G.IsClique (M : Set V) := fun C hC => by
      obtain ⟨M, hCM, hM⟩ := Finite.exists_le_maximal hC
      exact ⟨M.toFinite.toFinset, fun v hv => (Set.Finite.mem_toFinset _).2 (hCM hv),
        by rwa [Set.Finite.coe_toFinset]⟩
    let m : Finset V → Finset V := fun C =>
      if hC : G.IsClique (C : Set V) then (hmax C hC).choose else C
    have hm : ∀ C : Finset V, G.IsClique (C : Set V) →
        C ⊆ m C ∧ Maximal G.IsClique (m C : Set V) :=
      fun C hC => by simpa only [m, hC, ↓reduceDIte] using (hmax C hC).choose_spec
    refine ⟨fun M x => ∏ C with m C = M, ψ C x, fun M x y hxy => prod_congr rfl fun C hC => ?_,
      fun x => ?_⟩
    · rw [(mem_filter.1 hC).2.symm] at hxy
      by_cases hC : G.IsClique (C : Set V)
      · exact hψ C fun v hv => hxy v (mem_coe.2 ((hm C hC).1 (mem_coe.1 hv)))
      · rw [h1 C hC, Pi.one_apply, Pi.one_apply]
    · rw [hp, ← prod_fiberwise_of_maps_to (t := univ) (g := m) fun _ _ => mem_univ _]
      refine (prod_filter_of_ne fun M _ hM => ?_).symm
      by_contra hn
      refine hM (prod_eq_one fun C hC => ?_)
      have hCM := (mem_filter.1 hC).2
      by_cases hC : G.IsClique (C : Set V)
      · exact absurd (hCM ▸ (hm C hC).2) hn
      · rw [h1 C hC, Pi.one_apply]
  · rintro ⟨ψ, hψ, hp⟩
    exact exists_prod_univ_of_prod_filter (fun _ h => h.prop) hψ hp

/-- A law that factorizes according to `G` factorizes according to every graph with more
edges, which has more complete sets. -/
theorem Factorizes.mono (h : G.Factorizes p) (hGH : G ≤ H) : H.Factorizes p := by
  obtain ⟨ψ, hψ, h1, hp⟩ := factorizes_iff_exists_prod_univ.1 h
  exact factorizes_iff_exists_prod_univ.2
    ⟨ψ, hψ, fun C hC => h1 C fun hG => hC (hG.mono hGH), hp⟩

/-- Every law factorizes according to the complete graph, through the factor of the set of all
vertices. -/
@[simp]
theorem factorizes_top : (⊤ : SimpleGraph V).Factorizes p := by
  classical
  refine factorizes_iff_exists_prod_univ.2 ⟨fun C => if C = univ then p else 1, fun C => ?_,
    fun _ hC => absurd (IsClique.top _) hC, fun x => ?_⟩
  · dsimp only
    split_ifs with h
    · rw [h, coe_univ]
      exact dependsOn_univ p
    · exact (dependsOn_const 1).mono (Set.empty_subset _)
  · simp [apply_ite (fun f : (∀ v, X v) → ℝ≥0 => f x)]

/-- A multiple of a law that factorizes according to `G` factorizes according to `G`: the
constant is absorbed into the factor of the empty set, which is complete. -/
theorem Factorizes.smul (h : G.Factorizes p) (c : ℝ≥0) : G.Factorizes (c • p) := by
  classical
  obtain ⟨ψ, hψ, h1, hp⟩ := factorizes_iff_exists_prod_univ.1 h
  refine factorizes_iff_exists_prod_univ.2 ⟨Function.update ψ ∅ (ψ ∅ * fun _ => c),
    fun C => ?_, fun C hC => ?_, fun x => ?_⟩
  · rcases eq_or_ne C ∅ with rfl | hC
    · rw [Function.update_self]
      exact fun x y hxy => by simp only [Pi.mul_apply, hψ ∅ hxy]
    · rw [Function.update_of_ne hC]
      exact hψ C
  · rw [Function.update_of_ne (by rintro rfl; simp at hC)]
    exact h1 C hC
  · rw [← Finset.prod_apply x, prod_update_mul_of_mem (mem_univ ∅), Pi.mul_apply,
      Finset.prod_apply, ← hp, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A function that depends only on the variables of a complete set of `G` factorizes according
to `G`. -/
theorem factorizes_of_isClique {C : Set V} (hC : G.IsClique C) (hp : DependsOn p C) :
    G.Factorizes p := by
  classical
  let C₀ : Finset V := C.toFinite.toFinset
  have hC₀ : (C₀ : Set V) = C := Set.Finite.coe_toFinset _
  refine factorizes_iff_exists_prod_univ.2 ⟨fun D => if D = C₀ then p else 1, fun D => ?_,
    fun D hD => by simp [show D ≠ C₀ from fun h => hD (h ▸ hC₀ ▸ hC)],
    fun x => by simp [apply_ite (fun f : (∀ v, X v) → ℝ≥0 => f x)]⟩
  dsimp only
  split_ifs with h
  · exact h ▸ hC₀ ▸ hp
  · exact (dependsOn_const 1).mono (Set.empty_subset _)

/-- The product of two laws that factorize according to `G` factorizes according to `G`. -/
theorem Factorizes.mul {q : (∀ v, X v) → ℝ≥0} (hp : G.Factorizes p) (hq : G.Factorizes q) :
    G.Factorizes (p * q) := by
  classical
  obtain ⟨f, hf, hf1, hp⟩ := factorizes_iff_exists_prod_univ.1 hp
  obtain ⟨g, hg, hg1, hq⟩ := factorizes_iff_exists_prod_univ.1 hq
  exact factorizes_iff_exists_prod_univ.2 ⟨fun C x => f C x * g C x,
    fun C _ _ h => by dsimp only; rw [hf C h, hg C h],
    fun C hC => funext fun x => by simp [hf1 C hC, hg1 C hC],
    fun x => by rw [Pi.mul_apply, hp, hq, prod_mul_distrib]⟩

/-- A finite product of laws that each factorize according to `G` factorizes according to `G`. -/
theorem factorizes_prod {ι : Type*} (s : Finset ι) {f : ι → (∀ v, X v) → ℝ≥0}
    (hf : ∀ i ∈ s, G.Factorizes (f i)) : G.Factorizes (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using factorizes_of_isClique (G := G) (C := ∅) (by simp)
      (by simpa using dependsOn_const (1 : ℝ≥0))
  | insert i t hit ih =>
    simp_rw [prod_insert hit]
    exact (hf i (mem_insert_self i t)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

/-! ### Factorization implies the global Markov property -/

variable [DecidableEq V]

/-- A law that factorizes according to `G` is globally Markov for `G`. This direction needs no
positivity; for positive laws the converse is the Hammersley–Clifford theorem. -/
theorem Factorizes.isGlobalMarkov [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (h : G.Factorizes p) : G.IsGlobalMarkov p := by
  classical
  refine isGlobalMarkov_iff_forall_disjoint.2 fun A B S _ hAS _ hsep => ?_
  obtain ⟨ψ, hψ, h1, hp⟩ := factorizes_iff_exists_prod_univ.1 h
  -- The vertices reached from `A` by walks avoiding `S`.
  set R := univ.filter fun v => ∃ a ∈ A, ∃ w : G.Walk a v, ∀ u ∈ w.support, u ∉ S
  have hR : ∀ v, v ∈ R ↔ ∃ a ∈ A, ∃ w : G.Walk a v, ∀ u ∈ w.support, u ∉ S := by simp [R]
  have hAR : A ⊆ R := fun a ha =>
    (hR a).2 ⟨a, ha, .nil, by simpa using Finset.disjoint_left.1 hAS ha⟩
  have hBR : B ⊆ Rᶜ := fun b hb => by
    rw [mem_compl, hR]
    rintro ⟨a, ha, w, hw⟩
    obtain ⟨v, hv, hvS⟩ := hsep.exists_mem_support (mem_coe.2 ha) (mem_coe.2 hb) w
    exact hw v hv hvS
  -- A neighbour outside `S` of a vertex of `R` lies in `R`, so a complete set that is not inside
  -- `R ∪ S` avoids `R`.
  have hclosed : ∀ u ∈ R, ∀ w, G.Adj u w → w ∉ S → w ∈ R := fun u hu w huw hw => by
    obtain ⟨a, ha, q, hq⟩ := (hR u).1 hu
    refine (hR w).2 ⟨a, ha, q.concat huw, fun t ht => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    exacts [hq t ht, hw]
  have hclique : ∀ C : Finset V, G.IsClique (C : Set V) → ¬C ⊆ R ∪ S → C ⊆ Rᶜ := by
    intro C hC hCR u huC
    obtain ⟨w, hwC, hw⟩ := not_subset.1 hCR
    simp only [mem_union, not_or] at hw
    rw [mem_compl]
    exact fun hu => hw.1 (hclosed u hu w (hC huC hwC fun h' => hw.1 (h' ▸ hu)) hw.2)
  -- Split the product into the sets inside `R ∪ S` and the others. The factor of a set of the
  -- second kind is a function of the variables outside `R`: either the set is complete, and
  -- then avoids `R`, or its factor is `1`.
  have hK : ∀ C : Finset V, ¬C ⊆ R ∪ S → DependsOn (ψ C) (↑Rᶜ ∪ S : Set V) := fun C hCR => by
    by_cases hC : G.IsClique (C : Set V)
    · refine (hψ C).mono fun v hv => Set.mem_union_left _ ?_
      exact mem_coe.2 (hclique C hC hCR hv)
    · rw [h1 C hC]
      exact (dependsOn_const 1).mono (Set.empty_subset _)
  have key := condIndep_of_eq_mul (A := R) (B := Rᶜ) (S := S) (p := p)
    (f := fun x => ∏ C with C ⊆ R ∪ S, ψ C x)
    (g := fun x => ∏ C with ¬C ⊆ R ∪ S, ψ C x) (by simp)
    (fun x y hxy => prod_congr rfl fun C hC => hψ C fun v hv =>
      hxy v (by simpa using (mem_filter.1 hC).2 (mem_coe.1 hv)))
    (fun x y hxy => prod_congr rfl fun C hC => hK C (mem_filter.1 hC).2 hxy)
    (fun x => by rw [hp, prod_filter_mul_prod_filter_not])
  exact (key.mono_left hAR).mono_right hBR

end SimpleGraph
