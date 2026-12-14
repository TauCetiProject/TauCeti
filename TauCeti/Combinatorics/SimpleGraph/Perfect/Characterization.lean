/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Coloring.IndepNum
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Lovász's characterization of perfect graphs

A graph `G` is perfect if and only if every finite set `s` of vertices satisfies
`#s ≤ α(G[s]) · ω(G[s])`, where `α` is the independence number and `ω` is the clique number
(`SimpleGraph.isPerfect_iff_card_le_indepNum_mul_cliqueNum`). Equivalently,
`Nat.card s ≤ α(G[s]) · ω(G[s])` for every subset `s` of vertices
(`SimpleGraph.isPerfect_iff_forall_natCard_le_indepNum_mul_cliqueNum`).

Necessity is immediate from `SimpleGraph.Colorable.card_le_mul_indepNum`: a colouring of a finite
perfect graph with `ω(G)` colours partitions its vertices into `ω(G)` independent sets, each of
size at most `α(G)`. Sufficiency reduces by induction on the number of vertices to Gasparian's
linear-algebraic bound on minimal imperfect graphs
(`SimpleGraph.indepNum_mul_cliqueNum_lt_natCard_of_not_isPerfect`): in a non-perfect graph whose
proper induced subgraphs `G.induce {v}ᶜ` are all perfect, a maximum independent set `A₀` together
with the `ω`-colourings of `G - v` for `v ∈ A₀` produces `α ω + 1` nonempty independent sets `Aᵢ`
and `α ω + 1` maximum cliques `Kⱼ` such that `#(Aᵢ ∩ Kⱼ) = 0` for `i = j` and `1` for `i ≠ j`.
Over `ℚ`, the product of their incidence matrices is `J - I`, whose determinant is nonzero for
`α ω + 1 ≥ 2` by `Matrix.det_smul_one_add_vecMulVec`, giving `α ω + 1 ≤ Nat.card V` by
`Matrix.rank_mul_le_left` and `Matrix.rank_le_card_width`.

## Main statements

* `SimpleGraph.IsPerfect.natCard_le_indepNum_mul_cliqueNum`: every perfect graph satisfies
  `Nat.card V ≤ G.indepNum * G.cliqueNum`.
* `SimpleGraph.indepNum_mul_cliqueNum_lt_natCard_of_not_isPerfect`: every non-perfect graph whose
  proper induced subgraphs `G.induce {v}ᶜ` are all perfect satisfies
  `G.indepNum * G.cliqueNum < Nat.card V`.
* `SimpleGraph.isPerfect_iff_card_le_indepNum_mul_cliqueNum`: Lovász's characterization on finite
  vertex sets `s : Finset V`.
* `SimpleGraph.isPerfect_iff_forall_natCard_le_indepNum_mul_cliqueNum`: Lovász's characterization
  on arbitrary vertex sets `s : Set V`.

## References

* L. Lovász, *A characterization of perfect graphs*, J. Combin. Theory Ser. B **13** (1972),
  95–98.
* G. S. Gasparian, *Minimal imperfect graphs: a simple approach*, Combinatorica **16** (1996),
  209–212.
* R. Diestel, *Graph Theory*, sixth edition, Graduate Texts in Mathematics 173, Springer, 2025,
  Section 5.5, Theorem 5.5.6, pp. 144–145.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every perfect graph satisfies `Nat.card V ≤ G.indepNum * G.cliqueNum` (trivially so when `V`
is infinite, where `Nat.card V = 0`). -/
theorem IsPerfect.natCard_le_indepNum_mul_cliqueNum (hG : G.IsPerfect) :
    Nat.card V ≤ G.indepNum * G.cliqueNum := by
  cases finite_or_infinite V
  · have := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, mul_comm]
    exact hG.colorable_cliqueNum.card_le_mul_indepNum
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

/-! ### Minimal imperfect graphs -/

/-- Perfection of `G.induce t` passes to `G.induce s` for any subset `s ⊆ t`. -/
private theorem IsPerfect.induce_of_subset {s t : Set V} (ht : (G.induce t).IsPerfect)
    (hsub : s ⊆ t) : (G.induce s).IsPerfect :=
  ht.of_isIndContained ⟨⟨⟨Set.inclusion hsub, Set.inclusion_injective hsub⟩, Iff.rfl⟩⟩

/-- A non-perfect graph whose proper induced subgraphs `G.induce {v}ᶜ` are all perfect has a
finite vertex type. -/
private theorem finite_of_not_isPerfect_of_forall_induce_compl (hG : ¬G.IsPerfect)
    (hproper : ∀ v : V, (G.induce ({v}ᶜ : Set V)).IsPerfect) : Finite V := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  apply hG
  refine isPerfect_def.2 fun s ↦ ?_
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset s
  have hp := (hproper v).induce_of_subset (Set.subset_compl_singleton_iff.2 hv)
  exact hp.chromaticNumber_eq_cliqueNum

/-- A finite non-perfect graph whose proper induced subgraphs `G.induce {v}ᶜ` are all perfect is
not colourable with `G.cliqueNum` colours. -/
private theorem not_colorable_cliqueNum_of_not_isPerfect_of_forall_induce_compl [Finite V]
    (hG : ¬G.IsPerfect) (hproper : ∀ v : V, (G.induce ({v}ᶜ : Set V)).IsPerfect) :
    ¬G.Colorable G.cliqueNum := by
  intro hcol
  apply hG
  refine isPerfect_iff_forall_colorable.2 fun s ↦ ?_
  by_cases hfull : (s : Set V) = Set.univ
  · let e : G.induce (s : Set V) ≃g G :=
      { toFun := Subtype.val
        invFun x := ⟨x, hfull ▸ Set.mem_univ x⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_rel_iff' := Iff.rfl }
    rw [cliqueNum_congr e]
    exact hcol.of_hom e.toHom
  · obtain ⟨v, hv⟩ : ∃ v : V, v ∉ s := by
      by_contra hall
      push Not at hall
      exact hfull (Set.eq_univ_iff_forall.2 hall)
    exact ((hproper v).induce_of_subset (Set.subset_compl_singleton_iff.2 hv)).colorable_cliqueNum

/-- In a minimal imperfect graph, every nonempty independent set is disjoint from some maximum
clique. -/
private theorem exists_isNClique_disjoint_of_not_colorable [Finite V]
    (hproper : ∀ v : V, (G.induce ({v}ᶜ : Set V)).IsPerfect) (hcol : ¬G.Colorable G.cliqueNum)
    {A : Finset V} (hA : G.IsIndepSet (A : Set V)) (hne : A.Nonempty) :
    ∃ K : Finset V, G.IsNClique G.cliqueNum K ∧ Disjoint A K := by
  have := Fintype.ofFinite V
  obtain ⟨a, ha⟩ := hne
  have : Nonempty V := ⟨a⟩
  have hperf : (G.induce (A : Set V)ᶜ).IsPerfect :=
    (hproper a).induce_of_subset (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 ha))
  have hω_le : (G.induce (A : Set V)ᶜ).cliqueNum ≤ G.cliqueNum :=
    Hom.cliqueNum_le (Embedding.induce _).toHom
      ⟨Fintype.card V + 1, cliqueFree_of_card_lt (Nat.lt_succ_self _)⟩
  have hω_ge : G.cliqueNum ≤ (G.induce (A : Set V)ᶜ).cliqueNum := by
    by_contra hlt
    have hlt' : (G.induce (A : Set V)ᶜ).cliqueNum ≤ G.cliqueNum - 1 :=
      Nat.le_sub_one_of_lt (not_le.1 hlt)
    have hω_pos : 1 ≤ G.cliqueNum := Nat.one_le_iff_ne_zero.2 G.cliqueNum_ne_zero_of_finite
    have hc := hA.colorable_succ (hperf.colorable_cliqueNum.mono hlt')
    rw [Nat.sub_add_cancel hω_pos] at hc
    exact hcol hc
  obtain ⟨K', hK'⟩ := (G.induce (A : Set V)ᶜ).exists_isNClique_cliqueNum
  rw [le_antisymm hω_le hω_ge] at hK'
  refine ⟨K'.map (Embedding.induce (G := G) (A : Set V)ᶜ).toCopy.toEmbedding,
    hK'.map_copy (Embedding.induce _).toCopy, Finset.disjoint_left.2 fun x hxA hxK ↦ ?_⟩
  obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hxK
  have hyx : y.val = x := by
    simpa only [Copy.toEmbedding, Function.Embedding.coeFn_mk, Copy.coe_mk, Embedding.coe_toHom,
      Embedding.comap_apply, Function.Embedding.subtype_apply] using hy
  exact y.property (hyx ▸ hxA)

/-- In a minimal imperfect graph, every vertex-deleted subgraph `G - v` admits a surjective
`ω(G)`-colouring. -/
private theorem exists_surjective_coloring_induce_compl [Finite V]
    (hproper : ∀ v : V, (G.induce ({v}ᶜ : Set V)).IsPerfect) (hcol : ¬G.Colorable G.cliqueNum)
    (v : V) :
    ∃ c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin G.cliqueNum), Function.Surjective c := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨c⟩ := (hproper v).colorable_cliqueNum.mono <| Hom.cliqueNum_le (Embedding.induce _).toHom
    ⟨Fintype.card V + 1, cliqueFree_of_card_lt (Nat.lt_succ_self _)⟩
  refine ⟨c, fun k ↦ by_contra fun hnot ↦ ?_⟩
  have hne : ∀ u : ({v}ᶜ : Set V), c u ≠ k := fun u hu ↦ hnot ⟨u, hu⟩
  let f : V → Fin G.cliqueNum := fun x ↦ if hx : x = v then k else c ⟨x, hx⟩
  refine hcol ⟨Coloring.mk f fun {x y} hxy ↦ ?_⟩
  simp only [f]
  split_ifs with hx hy hy
  · exact (hxy.ne (hx.trans hy.symm)).elim
  · exact (hne ⟨y, hy⟩).symm
  · exact hne ⟨x, hx⟩
  · exact c.valid (induce_adj.2 hxy)

/-- The `α ω + 1` independent sets built from a maximum independent set `A₀` and the colour
classes of `ω`-colourings `c v` of `G - v` for `v ∈ A₀`. -/
private noncomputable def gasparianIndep [Fintype V] [DecidableEq V] {A₀ : Finset V}
    (c : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Coloring (Fin G.cliqueNum)) :
    Option (A₀ × Fin G.cliqueNum) → Finset V
  | none => A₀
  | some (v, k) =>
    (univ.filter fun u : ({v.val}ᶜ : Set V) ↦ c v.val u = k).map
      ⟨Subtype.val, Subtype.val_injective⟩

/-- Every member of `gasparianIndep c` is an independent set of `G`. -/
private theorem isIndepSet_gasparianIndep [Fintype V] [DecidableEq V] {A₀ : Finset V}
    (hA₀ : G.IsNIndepSet G.indepNum A₀)
    (c : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Coloring (Fin G.cliqueNum))
    (i : Option (A₀ × Fin G.cliqueNum)) : G.IsIndepSet (gasparianIndep c i : Set V) := by
  rcases i with _ | ⟨v, k⟩
  · exact hA₀.isIndepSet
  · intro x hx y hy _ hadj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    exact (c v.val).valid (induce_adj.2 hadj) ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)

/-- An `ω(G)`-clique containing `w` and disjoint from `gasparianIndep c (some (w, k))` meets
`gasparianIndep c (some (w, k'))` for every `k' ≠ k`. -/
private theorem gasparianIndep_inter_nonempty_of_ne_color [Fintype V] [DecidableEq V]
    {A₀ : Finset V} (c : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Coloring (Fin G.cliqueNum))
    {w : A₀} {k k' : Fin G.cliqueNum} {S : Finset V} (hS : G.IsNClique G.cliqueNum S)
    (hw : w.val ∈ S) (hdisj : Disjoint (gasparianIndep c (some (w, k))) S) (hkk' : k' ≠ k) :
    (gasparianIndep c (some (w, k')) ∩ S).Nonempty := by
  let S' : Finset ({w.val}ᶜ : Set V) := S.subtype fun x ↦ x ∈ ({w.val}ᶜ : Set V)
  have hcard : #S' = G.cliqueNum - 1 := by
    rw [Finset.card_subtype]
    have hflt : {x ∈ S | x ∈ ({w.val}ᶜ : Set V)} = S.erase w.val := by
      ext x; simp [Finset.mem_erase, and_comm]
    rw [hflt, Finset.card_erase_of_mem hw, hS.card_eq]
  have hinj : Set.InjOn (c w.val) (S' : Set ({w.val}ᶜ : Set V)) := fun a ha b hb hab ↦
    by_contra fun hne ↦ (c w.val).valid (hS.isClique
      (Finset.mem_subtype.1 ha) (Finset.mem_subtype.1 hb) (Subtype.coe_ne_coe.2 hne)) hab
  have hsub : S'.image (c w.val) ⊆ univ.erase k := fun c₀ hc₀ ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc₀
    exact Finset.mem_erase.2 ⟨fun hcu ↦ Finset.disjoint_left.1 hdisj
      (Finset.mem_map.2 ⟨u, mem_filter.2 ⟨mem_univ _, hcu⟩, rfl⟩) (Finset.mem_subtype.1 hu),
      mem_univ _⟩
  have heq : S'.image (c w.val) = univ.erase k := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_erase_of_mem (mem_univ k),
      Finset.card_univ, Fintype.card_fin])
  obtain ⟨u, hu, hcu⟩ := Finset.mem_image.1 (heq ▸ Finset.mem_erase.2 ⟨hkk', mem_univ _⟩)
  exact ⟨u.val, mem_inter.2 ⟨Finset.mem_map.2 ⟨u, mem_filter.2 ⟨mem_univ _, hcu⟩, rfl⟩,
    Finset.mem_subtype.1 hu⟩⟩

/-- Given `ω(G)`-colourings `c v` of `G - v` and maximum cliques `K i` disjoint from
`gasparianIndep c i`, every off-diagonal pair `(i, j)` intersects in exactly one vertex. -/
private theorem card_inter_gasparianIndep_eq_one [Fintype V] [DecidableEq V] {A₀ : Finset V}
    (hA₀ : G.IsNIndepSet G.indepNum A₀)
    (c : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Coloring (Fin G.cliqueNum))
    (K : Option (A₀ × Fin G.cliqueNum) → Finset V)
    (hK : ∀ i, G.IsNClique G.cliqueNum (K i))
    (hdisj : ∀ i, Disjoint (gasparianIndep c i) (K i)) {i j : Option (A₀ × Fin G.cliqueNum)}
    (hij : i ≠ j) : #(gasparianIndep c i ∩ K j) = 1 := by
  have hhit {v : A₀} {S : Finset V} (hS : G.IsNClique G.cliqueNum S) (hv : v.val ∉ S)
      (k : Fin G.cliqueNum) : (gasparianIndep c (some (v, k)) ∩ S).Nonempty := by
    let S' : Finset ({v.val}ᶜ : Set V) := S.subtype fun x ↦ x ∈ ({v.val}ᶜ : Set V)
    have hcard : #S' = G.cliqueNum := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem (p := fun x ↦ x ∈ ({v.val}ᶜ : Set V))
        fun x hx hxv ↦ hv (Set.mem_singleton_iff.1 hxv ▸ hx), hS.card_eq]
    have hcl : (G.induce ({v.val}ᶜ : Set V)).IsClique (S' : Set ({v.val}ᶜ : Set V)) :=
      fun a ha b hb hab ↦
        hS.isClique (Finset.mem_subtype.1 ha) (Finset.mem_subtype.1 hb) (Subtype.coe_ne_coe.2 hab)
    obtain ⟨u, hu, hcu⟩ := (c v.val).surjOn_of_card_le_isClique hcl
      (by rw [hcard, Fintype.card_fin]) (Set.mem_univ k)
    exact ⟨u.val, mem_inter.2 ⟨Finset.mem_map.2 ⟨u, mem_filter.2 ⟨mem_univ _, hcu⟩, rfl⟩,
      Finset.mem_subtype.1 (Finset.mem_coe.1 hu)⟩⟩
  have hmem (v : A₀) (k : Fin G.cliqueNum) : v.val ∈ K (some (v, k)) := by_contra fun hv ↦
    let ⟨_, hx⟩ := hhit (hK (some (v, k))) hv k
    Finset.disjoint_left.1 (hdisj (some (v, k))) (mem_inter.1 hx).1 (mem_inter.1 hx).2
  refine le_antisymm (Finset.card_le_one.2 fun x hx y hy ↦ by_contra fun hxy ↦
    isIndepSet_gasparianIndep hA₀ c i (mem_inter.1 hx).1 (mem_inter.1 hy).1 hxy
      ((hK j).isClique (mem_inter.1 hx).2 (mem_inter.1 hy).2 hxy)) (Finset.card_pos.2 ?_)
  rcases i with _ | ⟨w, k'⟩ <;> rcases j with _ | ⟨v, k⟩
  · exact (hij rfl).elim
  · exact ⟨v.val, mem_inter.2 ⟨v.property, hmem v k⟩⟩
  · exact hhit (hK none) (fun h ↦ Finset.disjoint_left.1 (hdisj none) w.property h) k'
  · by_cases hwv : w = v
    · subst hwv
      exact gasparianIndep_inter_nonempty_of_ne_color c (hK (some (w, k))) (hmem w k)
        (hdisj (some (w, k))) fun h ↦ hij (by rw [h])
    · refine hhit (hK (some (v, k))) (fun h ↦ hA₀.isIndepSet w.property v.property
        (Subtype.coe_ne_coe.2 hwv) ((hK _).isClique h (hmem v k) (Subtype.coe_ne_coe.2 hwv))) k'

/-- In a minimal imperfect graph with maximum independent set `A₀`, there are families `A` and `K`
indexed by `Option (A₀ × Fin G.cliqueNum)` whose members satisfy `Disjoint (A i) (K i)` and
`#(A i ∩ K j) = 1` for all `i ≠ j`. -/
private theorem exists_family_disjoint_and_card_inter_eq_one [Finite V] [DecidableEq V]
    (hproper : ∀ v : V, (G.induce ({v}ᶜ : Set V)).IsPerfect) (hcol : ¬G.Colorable G.cliqueNum)
    {A₀ : Finset V} (hA₀ : G.IsNIndepSet G.indepNum A₀) [Nonempty V] :
    ∃ A K : Option (A₀ × Fin G.cliqueNum) → Finset V,
      (∀ i, Disjoint (A i) (K i)) ∧ (∀ i j, i ≠ j → #(A i ∩ K j) = 1) := by
  have := Fintype.ofFinite V
  choose c hcsurj using exists_surjective_coloring_induce_compl hproper hcol
  have hA_ne : ∀ i, (gasparianIndep (A₀ := A₀) c i).Nonempty := by
    rintro (_ | ⟨v, k⟩)
    · exact Finset.card_pos.1 (hA₀.card_eq.symm ▸ G.indepNum_pos)
    · obtain ⟨u, hu⟩ := hcsurj v.val k
      exact ⟨u.val, Finset.mem_map.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩, rfl⟩⟩
  choose K hK hdisj using fun i ↦ exists_isNClique_disjoint_of_not_colorable hproper hcol
    (isIndepSet_gasparianIndep hA₀ c i) (hA_ne i)
  exact ⟨gasparianIndep c, K, hdisj,
    fun _ _ hij ↦ card_inter_gasparianIndep_eq_one hA₀ c K hK hdisj hij⟩

/-- Every minimal imperfect graph — a non-perfect graph whose proper induced subgraphs
`G.induce {v}ᶜ` are all perfect — satisfies `G.indepNum * G.cliqueNum < Nat.card V` (in
particular, its vertex type is finite). -/
theorem indepNum_mul_cliqueNum_lt_natCard_of_not_isPerfect (hG : ¬G.IsPerfect)
    (hproper : ∀ v : V, (G.induce ({v}ᶜ : Set V)).IsPerfect) :
    G.indepNum * G.cliqueNum < Nat.card V := by
  classical
  have := @Fintype.ofFinite V (finite_of_not_isPerfect_of_forall_induce_compl hG hproper)
  have hcol := not_colorable_cliqueNum_of_not_isPerfect_of_forall_induce_compl hG hproper
  have : Nonempty V := by_contra fun hemp ↦
    have := not_nonempty_iff.1 hemp; hcol (.of_isEmpty _)
  obtain ⟨A₀, hA₀⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨A, K, hdisj, hinter⟩ := exists_family_disjoint_and_card_inter_eq_one hproper hcol hA₀
  let I := Option (A₀ × Fin G.cliqueNum)
  let M : Matrix I V ℚ := Matrix.of fun i x ↦ if x ∈ A i then 1 else 0
  let N : Matrix V I ℚ := Matrix.of fun x j ↦ if x ∈ K j then 1 else 0
  have hMN : M * N = (-1 : ℚ) • (1 : Matrix I I ℚ) + Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
    ext i j
    have hsum : (M * N) i j = ((#(A i ∩ K j) : ℕ) : ℚ) := by
      rw [Matrix.mul_apply, ← Finset.univ_inter (A i ∩ K j), ← Finset.filter_mem_eq_inter,
        ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxA : x ∈ A i <;> by_cases hxK : x ∈ K j <;> simp [M, N, hxA, hxK]
    rw [hsum, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij; simp [Finset.disjoint_iff_inter_eq_empty.1 (hdisj i)]
    · simp [hinter i j hij, Matrix.one_apply_ne hij]
  have hcardI : Fintype.card I = G.indepNum * G.cliqueNum + 1 := by
    simp [I, Fintype.card_option, Fintype.card_prod, Fintype.card_coe, hA₀.card_eq]
  have hdet : (M * N).det ≠ 0 := by
    have hI2 : 2 ≤ Fintype.card I := by
      have := G.indepNum_pos; have := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
      rw [hcardI]; nlinarith
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hI2
    rw [hMN, Matrix.det_smul_one_add_vecMulVec]
    simp only [dotProduct, mul_one, sum_const, card_univ, nsmul_eq_mul, hn, Nat.add_succ_sub_one,
      pow_succ (-1 : ℚ) (n + 1)]
    have hfactor : (-1 : ℚ) ^ (n + 1) * -1 + (↑(n + 2) : ℚ) * (-1 : ℚ) ^ (n + 1) =
        (-1 : ℚ) ^ (n + 1) * ((n : ℚ) + 1) := by push_cast; ring
    rw [hfactor]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have hle : Fintype.card I ≤ Fintype.card V :=
    (Matrix.rank_of_det_ne_zero hdet).symm.trans_le <|
      (Matrix.rank_mul_le_left M N).trans (Matrix.rank_le_card_width M)
  rw [hcardI, ← Nat.card_eq_fintype_card] at hle
  omega

/-! ### Lovász's characterization -/

/-- *Lovász's characterization of perfect graphs*: a graph is perfect if and only if every finite
set `s` of vertices satisfies `#s ≤ α(G[s]) · ω(G[s])`. -/
theorem isPerfect_iff_card_le_indepNum_mul_cliqueNum :
    G.IsPerfect ↔ ∀ s : Finset V,
      #s ≤ (G.induce (s : Set V)).indepNum * (G.induce (s : Set V)).cliqueNum := by
  refine ⟨fun hG s ↦ ?_, fun h ↦ ?_⟩
  · simpa [Nat.card_coe_set_eq] using
      (hG.induce (s : Set V)).natCard_le_indepNum_mul_cliqueNum
  · have hind : ∀ n (s : Finset V), #s = n → (G.induce (s : Set V)).IsPerfect := by
      classical
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro s hs
        by_contra hnp
        have hproper : ∀ v : (s : Set V),
            ((G.induce (s : Set V)).induce ({v}ᶜ : Set _)).IsPerfect := fun v ↦ by
          let t : Finset V := s.erase v.val
          let e : (G.induce (s : Set V)).induce ({v}ᶜ : Set _) ≃g G.induce (t : Set V) :=
            { toFun x := ⟨x.val.val, Finset.mem_erase.2
                ⟨fun hxv ↦ x.property (Subtype.ext hxv), x.val.property⟩⟩
              invFun y := ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩,
                fun h ↦ (Finset.ne_of_mem_erase y.property) (congrArg Subtype.val h)⟩
              left_inv _ := rfl
              right_inv _ := rfl
              map_rel_iff' := Iff.rfl }
          exact e.isPerfect_iff.2 (ih #t (hs ▸ Finset.card_erase_lt_of_mem v.property) t rfl)
        have hlt := indepNum_mul_cliqueNum_lt_natCard_of_not_isPerfect hnp hproper
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hlt
        exact not_lt.2 (h s) hlt
    exact isPerfect_def.2 fun s ↦ (hind #s s rfl).chromaticNumber_eq_cliqueNum

/-- A graph is perfect if and only if every subset `s` of vertices satisfies
`Nat.card s ≤ α(G[s]) · ω(G[s])` (infinite subsets satisfy the inequality trivially since
`Nat.card s = 0`). -/
theorem isPerfect_iff_forall_natCard_le_indepNum_mul_cliqueNum :
    G.IsPerfect ↔ ∀ s : Set V,
      Nat.card s ≤ (G.induce s).indepNum * (G.induce s).cliqueNum :=
  ⟨fun hG s ↦ (hG.induce s).natCard_le_indepNum_mul_cliqueNum,
    fun h ↦ isPerfect_iff_card_le_indepNum_mul_cliqueNum.2 fun s ↦ by
      simpa [Nat.card_coe_set_eq] using h (s : Set V)⟩

end SimpleGraph
