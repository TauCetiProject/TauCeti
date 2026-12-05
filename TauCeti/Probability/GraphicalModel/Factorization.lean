/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.GraphicalModel.UndirectedMarkov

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
conditional independence: if `p = f * g` with `f` a function of the variables in `A ∪ S` and `g`
a function of those in `B ∪ S`, then `A ⊥ B | S`; when the three sets cover all the variables,
this is a characterization. The input from graph theory is that, if `S` separates `A` from `B`,
every complete set lies either in `A' ∪ S`, where `A'` is the set of vertices reached from `A` by
walks avoiding `S`, or outside `A'`.

## Main definitions

* `SimpleGraph.Factorizes G p`: `p` is a product of functions of the complete sets of `G`.

## Main statements

* `TauCeti.GraphicalModel.condIndep_of_eq_mul`: if `p = f * g` with `f` a function of the
  variables in `A ∪ S` and `g` one of those in `B ∪ S`, and `A ∩ B ⊆ S`, then `A ⊥ B | S`.
* `TauCeti.GraphicalModel.condIndep_iff_exists_eq_mul`: when `A ∪ B ∪ S` contains every variable,
  `A ⊥ B | S` holds exactly when `p` is such a product.
* `SimpleGraph.Factorizes.isGlobalMarkov`: a law that factorizes according to `G` is globally
  Markov for `G`.
* `SimpleGraph.factorizes_iff_exists_maximal`: the products over the complete sets and over the
  maximal complete sets give the same laws.

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019: Theorem 2.4, Definitions 4.8 and 4.9 and Theorem 4.10.
* S. L. Lauritzen, *Graphical Models*, Oxford University Press, 1996, §3.2.1, Proposition 3.8.
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace TauCeti.GraphicalModel

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {p f g : (∀ v, X v) → ℝ≥0} {A B S : Finset V}

/-! ### The factorization criterion of conditional independence -/

/-- When every variable outside `A` lies in `B ∪ S`, a configuration `y` agreeing with `x` on
`A ∪ S` and a configuration `z` agreeing with `x` on `B ∪ S` combine into the configuration equal
to `z` on `A` and to `y` off `A`. So, for `f` a function of the variables in `A ∪ S` and `g` one of
those in `B ∪ S`, the sum of `f * g` over the configurations agreeing with `x` on `S` is the
product of the sum of `g` over the first kind and the sum of `f` over the second. -/
private theorem sum_mul_sum_eq_sum_mul (hAB : Disjoint A B) (hAS : Disjoint A S)
    (hoff : ∀ v, v ∉ A → v ∈ B ∪ S) (hf : DependsOn f (A ∪ S : Set V))
    (hg : DependsOn g (B ∪ S : Set V)) (x : ∀ v, X v) :
    (∑ y ∈ univ.filter fun y : ∀ v, X v => ∀ v ∈ A ∪ S, y v = x v, g y) *
      ∑ z ∈ univ.filter fun z : ∀ v, X v => ∀ v ∈ B ∪ S, z v = x v, f z =
      ∑ w ∈ univ.filter fun w : ∀ v, X v => ∀ v ∈ S, w v = x v, f w * g w := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun yz => A.piecewise yz.2 yz.1)
    (fun w => (A.piecewise x w, A.piecewise w x)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, z⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    intro v hv
    rw [piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hAS hv)]
    exact h.1 v (mem_union_right A hv)
  · intro w hw
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_union] at hw ⊢
    constructor
    · rintro v (hv | hv)
      · rw [piecewise_eq_of_mem _ _ _ hv]
      · rw [piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hAS hv), hw v hv]
    · rintro v hv
      have hvA : v ∉ A := fun h' => hv.elim (disjoint_left.1 hAB h') (disjoint_left.1 hAS h')
      rw [piecewise_eq_of_notMem _ _ _ hvA]
  · rintro ⟨y, z⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;> by_cases hv : v ∈ A
    · simp only [piecewise_eq_of_mem _ _ _ hv]
      exact (h.1 v (mem_union_left S hv)).symm
    · simp only [piecewise_eq_of_notMem _ _ _ hv]
    · simp only [piecewise_eq_of_mem _ _ _ hv]
    · simp only [piecewise_eq_of_notMem _ _ _ hv]
      exact (h.2 v (hoff v hv)).symm
  · intro w _
    ext v
    by_cases hv : v ∈ A <;> simp [piecewise_eq_of_mem, piecewise_eq_of_notMem, hv]
  · rintro ⟨y, z⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h
    dsimp only
    rw [mul_comm]
    congr 1
    · refine hf fun v hv => ?_
      by_cases hvA : v ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hvA]
      · have hvS : v ∈ S := by simpa [hvA] using hv
        rw [piecewise_eq_of_notMem _ _ _ hvA, h.1 v (mem_union_right A hvS),
          h.2 v (mem_union_right B hvS)]
    · refine hg fun v hv => ?_
      have hvA : v ∉ A := fun h' => by
        rcases hv with hv | hv
        exacts [disjoint_left.1 hAB h' hv, disjoint_left.1 hAS h' hv]
      rw [piecewise_eq_of_notMem _ _ _ hvA]

/-- The factorization criterion when `A`, `B`, `S` cover all the variables and `A` is disjoint
from `B` and from `S`. -/
private theorem condIndep_of_eq_mul_of_partition (hAB : Disjoint A B) (hAS : Disjoint A S)
    (hcover : A ∪ B ∪ S = univ) (hf : DependsOn f (A ∪ S : Set V))
    (hg : DependsOn g (B ∪ S : Set V)) (hp : ∀ x, p x = f x * g x) : CondIndep p A B S :=
  condIndep_iff.2 fun x => by
    have hoff : ∀ v, v ∉ A → v ∈ B ∪ S := fun v hv => by
      have := mem_univ v
      rw [← hcover, union_assoc, mem_union] at this
      exact this.resolve_left hv
    -- The margins on `A ∪ S` and on `B ∪ S` pull out the factor that is constant there.
    have hmA : margin p (A ∪ S) x =
        f x * ∑ y ∈ univ.filter fun y : ∀ v, X v => ∀ v ∈ A ∪ S, y v = x v, g y := by
      rw [margin_def, mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [hp, hf fun v hv => (mem_filter.1 hy).2 v (by simpa using hv)]
    have hmB : margin p (B ∪ S) x =
        g x * ∑ z ∈ univ.filter fun z : ∀ v, X v => ∀ v ∈ B ∪ S, z v = x v, f z := by
      rw [margin_def, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [hp, hg fun v hv => (mem_filter.1 hz).2 v (by simpa using hv), mul_comm]
    have hmS : margin p S x = _ := (margin_def.trans (sum_congr rfl fun w _ => hp w)).trans
      (sum_mul_sum_eq_sum_mul hAB hAS hoff hf hg x).symm
    rw [hcover, margin_univ, hp, hmA, hmB, hmS]
    ring

/-- The factorization criterion of conditional independence: if `p = f * g`, where `f` depends
only on the variables in `A ∪ S` and `g` only on those in `B ∪ S`, and `A ∩ B ⊆ S`, then
`A ⊥ B | S`. -/
theorem condIndep_of_eq_mul (hAB : A ∩ B ⊆ S) (hf : DependsOn f (A ∪ S : Set V))
    (hg : DependsOn g (B ∪ S : Set V)) (hp : ∀ x, p x = f x * g x) : CondIndep p A B S := by
  -- Enlarge `A` to all the variables outside `B ∪ S`, which `f` may also depend on.
  set A' := (B ∪ S)ᶜ
  have hA : A \ S ⊆ A' := fun v hv => by
    simp only [A', mem_compl, mem_union, not_or, mem_sdiff] at hv ⊢
    exact ⟨fun hB => hv.2 (hAB (mem_inter.2 ⟨hv.1, hB⟩)), hv.2⟩
  have hcover : A' ∪ (B \ S) ∪ S = univ := by
    ext v
    simp only [A', mem_union, mem_compl, mem_sdiff, mem_univ, iff_true]
    tauto
  have h := condIndep_of_eq_mul_of_partition (A := A') (B := B \ S) (S := S)
    (disjoint_left.2 fun v hv hv' => by simp_all [A']) (disjoint_left.2 fun v hv hv' => by
      simp_all [A'])
    hcover (hf.mono fun v hv => by
      simp only [A', Set.mem_union, mem_coe, mem_compl, mem_union, not_or] at hv ⊢
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · exact Or.inl ⟨fun hB => hvS (hAB (mem_inter.2 ⟨hv.resolve_right hvS, hB⟩)), hvS⟩)
    (by simpa only [coe_sdiff, Set.sdiff_union_self] using hg) hp
  exact condIndep_sdiff_iff.1 (h.mono_left hA)

/-- When `A ∪ B ∪ S` contains every variable and `A ∩ B ⊆ S`, the factorization criterion is a
characterization: `A ⊥ B | S` holds exactly when `p = f * g` with `f` a function of the variables
in `A ∪ S` and `g` one of those in `B ∪ S`. -/
theorem condIndep_iff_exists_eq_mul (hAB : A ∩ B ⊆ S) (hcover : A ∪ B ∪ S = univ) :
    CondIndep p A B S ↔ ∃ f g : (∀ v, X v) → ℝ≥0, DependsOn f (A ∪ S : Set V) ∧
      DependsOn g (B ∪ S : Set V) ∧ ∀ x, p x = f x * g x := by
  refine ⟨fun h => ?_, fun ⟨f, g, hf, hg, hp⟩ => condIndep_of_eq_mul (p := p) hAB hf hg hp⟩
  -- The factors `p(x_{A ∪ S}) / p(x_S)` and `p(x_{B ∪ S})`.
  refine ⟨fun x => margin p (A ∪ S) x / margin p S x, margin p (B ∪ S),
    fun x y hxy => ?_, by simpa only [coe_union] using dependsOn_margin (p := p) (A := B ∪ S),
    fun x => ?_⟩
  · dsimp only
    rw [dependsOn_margin (by simpa only [coe_union] using hxy),
      dependsOn_margin fun v hv => hxy v (Set.mem_union_right _ hv)]
  · have hx := condIndep_iff.1 h x
    rw [hcover, margin_univ] at hx
    dsimp only
    rcases eq_or_ne (margin p S x) 0 with h0 | h0
    · rw [h0, div_zero, zero_mul]
      exact nonpos_iff_eq_zero.1 (le_margin.trans_eq h0)
    · rw [div_mul_eq_mul_div, ← hx, mul_div_cancel_left₀ _ h0]

end TauCeti.GraphicalModel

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

/-- `p` factorizes according to `G` exactly when it is a product over all sets `C` of functions
`ψ C` of the variables in `C`, with `ψ C = 1` when `C` is not complete. -/
theorem factorizes_iff_exists_prod_univ : G.Factorizes p ↔
    ∃ ψ : Finset V → (∀ v, X v) → ℝ≥0, (∀ C, DependsOn (ψ C) (C : Set V)) ∧
      (∀ C : Finset V, ¬G.IsClique (C : Set V) → ψ C = 1) ∧ ∀ x, p x = ∏ C, ψ C x := by
  classical
  rw [factorizes_def]
  constructor
  · rintro ⟨ψ, hψ, hp⟩
    refine ⟨fun C => if G.IsClique (C : Set V) then ψ C else 1, fun C => ?_,
      fun C hC => by simp [hC], fun x => ?_⟩
    · dsimp only
      split_ifs
      exacts [hψ C, fun _ _ _ => rfl]
    · rw [hp, prod_filter]
      refine prod_congr rfl fun C _ => ?_
      by_cases hC : G.IsClique (C : Set V) <;> simp [hC]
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
    refine ⟨fun C => if Maximal G.IsClique (C : Set V) then ψ C else 1, fun C => ?_,
      fun C hC => by
        simp only [ite_eq_right_iff]
        exact fun hM => absurd hM.prop hC, fun x => ?_⟩
    · dsimp only
      split_ifs
      exacts [hψ C, fun _ _ _ => rfl]
    · rw [hp, prod_filter]
      refine prod_congr rfl fun C _ => ?_
      by_cases hC : Maximal G.IsClique (C : Set V) <;> simp [hC]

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
  have htop : ∀ C : Finset V, (⊤ : SimpleGraph V).IsClique (C : Set V) :=
    fun _ _ _ _ _ h => (top_adj _ _).2 h
  refine factorizes_iff_exists_prod_univ.2 ⟨fun C => if C = univ then p else 1, fun C => ?_,
    fun C hC => absurd (htop C) hC, fun x => ?_⟩
  · dsimp only
    split_ifs with h
    · rw [h, coe_univ]
      exact dependsOn_univ p
    · exact fun _ _ _ => rfl
  · simp [apply_ite (fun f : (∀ v, X v) → ℝ≥0 => f x)]

/-- A multiple of a law that factorizes according to `G` factorizes according to `G`: the
constant is absorbed into the factor of the empty set, which is complete. -/
theorem Factorizes.smul (h : G.Factorizes p) (c : ℝ≥0) : G.Factorizes (c • p) := by
  classical
  obtain ⟨ψ, hψ, h1, hp⟩ := factorizes_iff_exists_prod_univ.1 h
  refine factorizes_iff_exists_prod_univ.2 ⟨Function.update ψ ∅ (c • ψ ∅), fun C => ?_,
    fun C hC => ?_, fun x => ?_⟩
  · rcases eq_or_ne C ∅ with rfl | hC
    · rw [Function.update_self]
      exact fun x y hxy => by simp only [Pi.smul_apply, hψ ∅ hxy]
    · rw [Function.update_of_ne hC]
      exact hψ C
  · rw [Function.update_of_ne (by rintro rfl; simp at hC)]
    exact h1 C hC
  · rw [Pi.smul_apply, hp, ← mul_prod_erase _ _ (mem_univ ∅),
      ← mul_prod_erase _ _ (mem_univ ∅), Function.update_self, smul_eq_mul, Pi.smul_apply,
      smul_eq_mul, mul_assoc]
    congr 2
    exact prod_congr rfl fun C hC => by rw [Function.update_of_ne (ne_of_mem_erase hC)]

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
      exact fun _ _ _ => rfl
  have key := condIndep_of_eq_mul (A := R) (B := Rᶜ) (S := S) (p := p)
    (f := fun x => ∏ C with C ⊆ R ∪ S, ψ C x)
    (g := fun x => ∏ C with ¬C ⊆ R ∪ S, ψ C x) (by simp)
    (fun x y hxy => prod_congr rfl fun C hC => hψ C fun v hv =>
      hxy v (by simpa using (mem_filter.1 hC).2 (mem_coe.1 hv)))
    (fun x y hxy => prod_congr rfl fun C hC => hK C (mem_filter.1 hC).2 hxy)
    (fun x => by rw [hp, prod_filter_mul_prod_filter_not])
  exact (key.mono_left hAR).mono_right hBR

end SimpleGraph
