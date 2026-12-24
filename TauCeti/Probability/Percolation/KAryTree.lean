/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import TauCeti.Combinatorics.SimpleGraph.KAryTree
public import TauCeti.Probability.Distributions.SetBernoulli
public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.GaltonWatson.Thinning

/-!
# Bernoulli bond percolation on the `b`-ary tree

In Bernoulli bond percolation with parameter `p ∈ [0, 1]` on the rooted `b`-ary tree
`TauCeti.kAryTree b`, each edge is open with probability `p`, independently of the others. As for
bond percolation on `ℤ^d` (`TauCeti.bondPercolation`), a configuration is the graph of its open
edges, and the model is the probability measure `TauCeti.treePercolation b p` on
`SimpleGraph (List (Fin b))`, the image of Mathlib's Bernoulli random set
`setBer((kAryTree b).edgeSet, p)` under `SimpleGraph.fromEdgeSet`. The open cluster of the root is
the support of the connected component of `[]`, and `TauCeti.treeGeneration b n G` counts its
words of length `n`.

The generation sizes of the open cluster form a Galton–Watson process with offspring law
`Bin(b, p)`. A word is in the open cluster exactly when the edges of its path to the root are open
(`TauCeti.reachable_nil_iff_of_le_kAryTree`), so the open words of length `n + 1` are the open
children of the open words of length `n`. Given the edges above depth `n`, which decide the open
words of length `n`, the `b Z_n` edges from these `Z_n` words to their children are independent
and open with probability `p`, so the next generation has law `Bin(b Z_n, p)`, the `Z_n`-fold
convolution power of `Bin(b, p)`. Each generation is finite and the cluster is closed under taking
prefixes, so the cluster is infinite exactly when the process survives. The extinction criterion
for Galton–Watson processes then gives the critical value: the cluster of the root is infinite
with positive probability exactly when `b p > 1`, or `b = 1` and `p = 1`; so the critical
probability of the `b`-ary tree is `1 / b` for `b ≥ 2`.

## Main definitions

* `TauCeti.treePercolation b p`: the law of the open edges of Bernoulli(`p`) bond percolation on
  the `b`-ary tree.
* `TauCeti.treeGeneration b n G`: the number of words of length `n` in the open cluster of the
  root.

## Main results

* `TauCeti.isGaltonWatson_treeGeneration`: under `treePercolation b p`, the generation sizes of
  the open cluster of the root form a Galton–Watson process with offspring law `Bin(b, p)`.
* `TauCeti.treePercolation_real_supp_infinite`: the open cluster of the root is infinite with
  probability `1 - q`, where `q` is the extinction probability of offspring law `Bin(b, p)`.
* `TauCeti.treePercolation_real_supp_infinite_pos_iff`: this probability is positive exactly when
  `b p > 1`, or `b = 1` and `p = 1`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Chapter 5: §5.2, the paragraph before Proposition 5.9, and Proposition 5.4.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval SimpleGraph TauCeti.Probability
open scoped Finset

namespace TauCeti

variable {b : ℕ}

/-- Bernoulli bond percolation on the `b`-ary tree with parameter `p`: the law of the graph of open
edges when each edge of `kAryTree b` is open with probability `p`, independently of the others. -/
noncomputable def treePercolation (b : ℕ) (p : I) : Measure (SimpleGraph (List (Fin b))) :=
  setBer((kAryTree b).edgeSet, p).map fromEdgeSet

theorem treePercolation_def (b : ℕ) (p : I) :
    treePercolation b p = setBer((kAryTree b).edgeSet, p).map fromEdgeSet :=
  (rfl)

instance (b : ℕ) (p : I) : IsProbabilityMeasure (treePercolation b p) :=
  inferInstanceAs (IsProbabilityMeasure (setBer((kAryTree b).edgeSet, p).map fromEdgeSet))

/-- Almost every configuration of percolation on the `b`-ary tree is a subgraph of the tree. -/
theorem treePercolation_ae_le (b : ℕ) (p : I) : ∀ᵐ G ∂treePercolation b p, G ≤ kAryTree b := by
  rw [treePercolation, ae_map_iff measurable_fromEdgeSet.aemeasurable (measurableSet_Iic _)]
  filter_upwards [setBernoulli_ae_subset] with s hs
  exact (fromEdgeSet_mono hs).trans_eq (fromEdgeSet_edgeSet _)

/-- The number of words of length `n` joined to the root `[]` by a walk of open edges, the size of
generation `n` of the open cluster of the root. -/
noncomputable def treeGeneration (b n : ℕ) (G : SimpleGraph (List (Fin b))) : ℕ :=
  Set.ncard {w : List (Fin b) | w.length = n ∧ G.Reachable [] w}

/-- The words of length `n`. -/
private noncomputable def level (b n : ℕ) : Finset (List (Fin b)) :=
  (List.finite_length_eq (Fin b) n).toFinset

private theorem mem_level {n : ℕ} {w : List (Fin b)} : w ∈ level b n ↔ w.length = n :=
  Set.Finite.mem_toFinset _

open scoped Classical in
private theorem treeGeneration_eq_card_filter (n : ℕ) (G : SimpleGraph (List (Fin b))) :
    treeGeneration b n G = #{w ∈ level b n | G.Reachable [] w} := by
  rw [treeGeneration, ← Set.ncard_coe_finset, Finset.coe_filter]
  simp [mem_level]

/-- Generation `0` of the open cluster is the root alone. -/
@[simp]
theorem treeGeneration_zero (G : SimpleGraph (List (Fin b))) : treeGeneration b 0 G = 1 := by
  have : {w : List (Fin b) | w.length = 0 ∧ G.Reachable [] w} = {[]} := by
    ext w
    simp only [List.length_eq_zero_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    rintro rfl
    exact Reachable.refl _
  rw [treeGeneration, this, Set.ncard_singleton]

/-- Generation `n` of the open cluster is nonempty exactly when some word of length `n` is joined
to the root. -/
theorem treeGeneration_ne_zero_iff {n : ℕ} {G : SimpleGraph (List (Fin b))} :
    treeGeneration b n G ≠ 0 ↔ ∃ w : List (Fin b), w.length = n ∧ G.Reachable [] w := by
  rw [treeGeneration, ← Nat.pos_iff_ne_zero,
    Set.ncard_pos ((List.finite_length_eq (Fin b) n).subset
      (t := {w | w.length = n ∧ G.Reachable [] w}) fun _ hw ↦ hw.1)]
  simp only [Set.Nonempty, Set.mem_ofPred_eq]

/-- The size of each generation of the open cluster is a measurable function of the
configuration. -/
@[fun_prop]
theorem measurable_treeGeneration (b n : ℕ) : Measurable (treeGeneration b n) := by
  classical
  simp_rw [funext (treeGeneration_eq_card_filter n), Finset.card_filter]
  exact Finset.measurable_sum _ fun w _ ↦
    Measurable.ite (measurableSet_setOf_reachable [] w) measurable_const measurable_const

/-! ### The open cluster, read off the open edges -/

section Exploration

variable {S : Set (Sym2 (List (Fin b)))} {n : ℕ}

/-- The word `w` is joined to the root by edges of `S`: `S` contains the edge between any two
consecutive prefixes of `w`. -/
private def JoinedToRoot (S : Set (Sym2 (List (Fin b)))) (w : List (Fin b)) : Prop :=
  ∀ j < w.length, s(w.take j, w.take (j + 1)) ∈ S

private theorem joinedToRoot_append_singleton {u : List (Fin b)} {i : Fin b} :
    JoinedToRoot S (u ++ [i]) ↔ JoinedToRoot S u ∧ s(u, u ++ [i]) ∈ S := by
  simp only [JoinedToRoot, List.length_append, List.length_singleton]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have := h j (by omega)
      rwa [List.take_append_of_le_length hj.le, List.take_append_of_le_length hj] at this
    · have := h u.length (by omega)
      rwa [List.take_append_of_le_length le_rfl, List.take_length,
        List.take_of_length_le (by simp)] at this
  · rintro ⟨h, hu⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.take_append_of_le_length hj.le, List.take_append_of_le_length hj]
      exact h j hj
    · rwa [List.take_append_of_le_length le_rfl, List.take_length,
        List.take_of_length_le (by simp)]

/-- For a set of tree edges, the graph they span reaches `w` from the root exactly when `w` is
joined to the root by edges of the set. -/
private theorem reachable_fromEdgeSet_iff (hS : S ⊆ (kAryTree b).edgeSet) {w : List (Fin b)} :
    (fromEdgeSet S).Reachable [] w ↔ JoinedToRoot S w := by
  rw [reachable_nil_iff_of_le_kAryTree ((fromEdgeSet_mono hS).trans_eq (fromEdgeSet_edgeSet _))]
  refine forall₂_congr fun j hj ↦ ?_
  rw [fromEdgeSet_adj, and_iff_left_iff_imp]
  intro _ h
  simpa [Nat.min_eq_left hj.le, Nat.min_eq_left (Nat.succ_le_of_lt hj)] using
    congrArg List.length h

/-- The edges from the words of length less than `n` to their children. -/
private def depthEdges (b n : ℕ) : Set (Sym2 (List (Fin b))) :=
  (fun x : List (Fin b) × Fin b ↦ s(x.1, x.1 ++ [x.2])) '' ({u | u.length < n} ×ˢ Set.univ)

private theorem finite_depthEdges (b n : ℕ) : (depthEdges b n).Finite :=
  ((List.finite_length_lt (Fin b) n).prod Set.finite_univ).image _

/-- Whether a word of length at most `n` is joined to the root depends only on the edges from the
words of length less than `n`. -/
private theorem joinedToRoot_inter_depthEdges {w : List (Fin b)} (hw : w.length ≤ n) :
    JoinedToRoot (S ∩ depthEdges b n) w ↔ JoinedToRoot S w := by
  refine ⟨fun h j hj ↦ (h j hj).1, fun h j hj ↦ ⟨h j hj, ⟨(w.take j, w[j]), ?_, ?_⟩⟩⟩
  · simp only [Set.mem_prod, Set.mem_ofPred_eq, List.length_take, Set.mem_univ, and_true]
    omega
  · dsimp only
    rw [List.take_succ_eq_append_getElem hj]

open scoped Classical in
/-- The words of length `n` joined to the root by edges of `S`. -/
private noncomputable def openLevel (S : Set (Sym2 (List (Fin b)))) (n : ℕ) :
    Finset (List (Fin b)) :=
  {w ∈ level b n | JoinedToRoot S w}

private theorem mem_openLevel {w : List (Fin b)} :
    w ∈ openLevel S n ↔ w.length = n ∧ JoinedToRoot S w := by
  classical
  simp [openLevel, mem_level]

private theorem openLevel_inter_depthEdges {k : ℕ} (hk : k ≤ n) :
    openLevel (S ∩ depthEdges b n) k = openLevel S k := by
  ext w
  simp only [mem_openLevel]
  exact and_congr_right fun hw ↦ joinedToRoot_inter_depthEdges (hw ▸ hk)

private theorem openLevel_zero : openLevel S 0 = {[]} := by
  ext w
  simp only [mem_openLevel, List.length_eq_zero_iff, Finset.mem_singleton, and_iff_left_iff_imp]
  rintro rfl j hj
  simp at hj

/-- The edges from the words of `A` to their children. -/
private def childEdges (A : Finset (List (Fin b))) : Set (Sym2 (List (Fin b))) :=
  (fun x : List (Fin b) × Fin b ↦ s(x.1, x.1 ++ [x.2])) '' ((A : Set (List (Fin b))) ×ˢ Set.univ)

private theorem finite_childEdges (A : Finset (List (Fin b))) : (childEdges A).Finite :=
  (A.finite_toSet.prod Set.finite_univ).image _

private theorem ncard_childEdges (A : Finset (List (Fin b))) : (childEdges A).ncard = b * #A := by
  rw [childEdges, Set.ncard_image_of_injective _ injective_sym2Mk_append_singleton,
    Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin, mul_comm]

private theorem childEdges_subset_edgeSet (A : Finset (List (Fin b))) :
    childEdges A ⊆ (kAryTree b).edgeSet := by
  rintro _ ⟨x, -, rfl⟩
  exact mem_edgeSet_kAryTree.2 ⟨x.1, x.2, rfl⟩

/-- The edges from the words of length `n` to their children are not among the edges from the
words of length less than `n`. -/
private theorem disjoint_depthEdges_childEdges {A : Finset (List (Fin b))}
    (hA : A ⊆ level b n) : Disjoint (depthEdges b n) (childEdges A) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have := injective_sym2Mk_append_singleton hxy
  subst this
  have h₁ := hx.1
  have h₂ := mem_level.1 (hA hy.1)
  simp only [Set.mem_ofPred_eq] at h₁
  omega

/-- The open words of length `n + 1` are the open children of the open words of length `n`, so
there are as many of them as there are edges of `S` from the open words of length `n` to their
children. -/
private theorem card_openLevel_succ :
    #(openLevel S (n + 1)) = (S ∩ childEdges (openLevel S n)).ncard := by
  classical
  set T := {x ∈ openLevel S n ×ˢ (Finset.univ : Finset (Fin b)) | s(x.1, x.1 ++ [x.2]) ∈ S}
  have happ : openLevel S (n + 1) = T.image fun x ↦ x.1 ++ [x.2] := by
    ext w
    simp only [mem_openLevel, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, T, Prod.exists]
    constructor
    · rintro ⟨hw, hj⟩
      obtain ⟨u, i, rfl⟩ := (List.eq_nil_or_concat' w).resolve_left fun h ↦ by simp [h] at hw
      rw [joinedToRoot_append_singleton] at hj
      exact ⟨u, i, ⟨⟨by simpa using hw, hj.1⟩, hj.2⟩, rfl⟩
    · rintro ⟨u, i, ⟨⟨hu, hj⟩, hS⟩, rfl⟩
      exact ⟨by simp [hu], joinedToRoot_append_singleton.2 ⟨hj, hS⟩⟩
  have hedge : S ∩ childEdges (openLevel S n) =
      ↑(T.image fun x ↦ s(x.1, x.1 ++ [x.2])) := by
    ext e
    simp only [childEdges, Set.mem_inter_iff, Set.mem_image, Set.mem_prod, Finset.mem_coe,
      Set.mem_univ, and_true, Finset.coe_image, Finset.coe_filter, Finset.mem_product,
      Finset.mem_univ, Set.mem_ofPred_eq, T]
    constructor
    · rintro ⟨he, x, hx, rfl⟩
      exact ⟨x, ⟨hx, he⟩, rfl⟩
    · rintro ⟨x, ⟨hx, he⟩, rfl⟩
      exact ⟨he, x, hx, rfl⟩
  rw [happ, hedge, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ injective_sym2Mk_append_singleton,
    Finset.card_image_of_injective _ fun x y h ↦ Prod.ext (List.append_singleton_inj.1 h).1
      (List.append_singleton_inj.1 h).2]

/-- For a set of tree edges, generation `n` of the graph they span is the number of words of
length `n` joined to the root by edges of the set. -/
private theorem treeGeneration_fromEdgeSet (hS : S ⊆ (kAryTree b).edgeSet) (n : ℕ) :
    treeGeneration b n (fromEdgeSet S) = #(openLevel S n) := by
  rw [treeGeneration, ← Set.ncard_coe_finset]
  congr 1
  ext w
  rw [Finset.mem_coe, mem_openLevel, Set.mem_ofPred_eq, reachable_fromEdgeSet_iff hS]

end Exploration

/-! ### The generation sizes form a Galton–Watson process -/

section GaltonWatson

variable {S : Set (Sym2 (List (Fin b)))}

/-- The number of edges of the random set in a finite set `F` is a measurable function of the
random set. -/
private theorem measurable_ncard_inter {F : Set (Sym2 (List (Fin b)))} (hF : F.Finite) :
    Measurable fun S : Set (Sym2 (List (Fin b))) ↦ (S ∩ F).ncard :=
  measurable_to_countable' fun k ↦ hF.measurableSet_setOf_inter (P := fun S ↦ (S ∩ F).ncard = k)
    fun S ↦ by rw [Set.inter_assoc, Set.inter_self]

/-- **One step of the exploration.** Let `H` be an event depending only on the edges from the
words of length less than `n`, and let `A` be a set of words of length `n`. Then `H` together with
`m` open edges from the words of `A` to their children has the probability of `H` times
`Bin(b #A, p) {m}`: these `b #A` edges are not among the edges that decide `H`, and each of them is
open with probability `p`, independently. -/
private theorem setBernoulli_inter_setOf_ncard_inter_childEdges_eq (p : I) {n m : ℕ}
    {A : Finset (List (Fin b))} (hA : A ⊆ level b n) {H : Set (Set (Sym2 (List (Fin b))))}
    (hH : (· ∩ depthEdges b n) ⁻¹' H = H) (hHmeas : MeasurableSet H) :
    setBer((kAryTree b).edgeSet, p) (H ∩ {S | (S ∩ childEdges A).ncard = m}) =
      setBer((kAryTree b).edgeSet, p) H * binomial (b * #A) p {m} := by
  set N := {S : Set (Sym2 (List (Fin b))) | (S ∩ childEdges A).ncard = m}
  have hN : (· ∩ childEdges A) ⁻¹' N = N := by
    ext S
    simp [N]
  have hNmeas : MeasurableSet N :=
    measurable_ncard_inter (finite_childEdges A) (measurableSet_singleton m)
  have hlaw : setBer((kAryTree b).edgeSet, p) N = binomial (b * #A) p {m} := by
    have h := map_ncard_inter_setBernoulli (u := (kAryTree b).edgeSet) (finite_childEdges A) p
    rw [Set.inter_eq_right.2 (childEdges_subset_edgeSet A), ncard_childEdges] at h
    rw [← h, map_apply (measurable_ncard_inter (finite_childEdges A)) (measurableSet_singleton m)]
    rfl
  have hind := (indepFun_inter_setBernoulli (u := (kAryTree b).edgeSet) p
    (disjoint_depthEdges_childEdges hA)).measure_inter_preimage_eq_mul H N hHmeas hNmeas
  rw [hH, hN] at hind
  rw [hind, hlaw]

/-- **The transition of the generation sizes.** Let `P` be an event depending only on the edges
from the words of length less than `n`, on which generation `n` has `k` words. Then the event `P`
together with `m` words in generation `n + 1` has the probability of `P` times `Bin(b k, p) {m}`. -/
private theorem setBernoulli_setOf_and_card_openLevel_succ_eq (p : I) {n k m : ℕ}
    {P : Set (Sym2 (List (Fin b))) → Prop} (hP : ∀ S, P (S ∩ depthEdges b n) ↔ P S)
    (hk : ∀ S, P S → #(openLevel S n) = k) :
    setBer((kAryTree b).edgeSet, p) {S | P S ∧ #(openLevel S (n + 1)) = m} =
      setBer((kAryTree b).edgeSet, p) {S | P S} * binomial (b * k) p {m} := by
  classical
  -- Split `P` according to the set `A` of open words of length `n`. This set is read off the
  -- edges above depth `n`, and on `P` it has `k` words.
  set H : Finset (List (Fin b)) → Set (Set (Sym2 (List (Fin b)))) :=
    fun A ↦ {S | P S ∧ openLevel S n = A}
  have hH (A : Finset (List (Fin b))) : (· ∩ depthEdges b n) ⁻¹' H A = H A := by
    ext S
    simp [H, hP, openLevel_inter_depthEdges le_rfl]
  have hHmeas (A : Finset (List (Fin b))) : MeasurableSet (H A) :=
    (finite_depthEdges b n).measurableSet_setOf_inter fun S ↦ by
      rw [hP, openLevel_inter_depthEdges le_rfl]
  have hpiece (A : Finset (List (Fin b))) (hA : A ⊆ level b n) :
      setBer((kAryTree b).edgeSet, p) (H A ∩ {S | (S ∩ childEdges A).ncard = m}) =
        setBer((kAryTree b).edgeSet, p) (H A) * binomial (b * k) p {m} := by
    by_cases hAk : #A = k
    · rw [← hAk]
      exact setBernoulli_inter_setOf_ncard_inter_childEdges_eq p hA (hH A) (hHmeas A)
    · have hempty : H A = ∅ := Set.eq_empty_of_forall_notMem fun S hS ↦ hAk (hS.2 ▸ hk S hS.1)
      simp [hempty]
  have hdisj : ((level b n).powerset : Set (Finset (List (Fin b)))).PairwiseDisjoint H :=
    fun A _ B _ hAB ↦ Set.disjoint_left.2 fun S hA hB ↦ hAB (hA.2.symm.trans hB.2)
  have hsplit : {S | P S} = ⋃ A ∈ (level b n).powerset, H A := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powerset, exists_prop, H]
    exact ⟨fun h ↦ ⟨_, Finset.filter_subset _ _, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  -- By `card_openLevel_succ`, generation `n + 1` counts the open edges below `A`.
  have hsplit' : {S | P S ∧ #(openLevel S (n + 1)) = m} =
      ⋃ A ∈ (level b n).powerset, H A ∩ {S | (S ∩ childEdges A).ncard = m} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_powerset,
      exists_prop, H, card_openLevel_succ]
    constructor
    · rintro ⟨hPS, hm⟩
      exact ⟨_, Finset.filter_subset _ _, ⟨hPS, rfl⟩, hm⟩
    · rintro ⟨A, -, ⟨hPS, rfl⟩, hm⟩
      exact ⟨hPS, hm⟩
  rw [hsplit', hsplit,
    measure_biUnion_finset (f := fun A ↦ H A ∩ {S | (S ∩ childEdges A).ncard = m})
      (hdisj.mono fun _ ↦ Set.inter_subset_left) fun A _ ↦ (hHmeas A).inter
        (measurable_ncard_inter (finite_childEdges A) (measurableSet_singleton m)),
    measure_biUnion_finset hdisj fun A _ ↦ hHmeas A, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A hA ↦ hpiece A (Finset.mem_powerset.1 hA)

/-- **The cylinder formula.** Generations `0, …, n` have sizes `w 0, …, w n` with probability
`δ₁ {w 0} ∏ᵢ Bin(b w i, p) {w (i + 1)}`. -/
private theorem setBernoulli_setOf_forall_card_openLevel_eq (p : I) (n : ℕ)
    (w : Fin (n + 1) → ℕ) :
    setBer((kAryTree b).edgeSet, p) {S | ∀ i : Fin (n + 1), #(openLevel S i) = w i} =
      dirac 1 {w 0} * ∏ i : Fin n, binomial (b * w i.castSucc) p {w i.succ} := by
  induction n with
  | zero =>
    by_cases hw : w 0 = 1
    · simp [openLevel_zero, hw]
    · simp [openLevel_zero, Ne.symm hw]
  | succ n ih =>
    have hset : {S : Set (Sym2 (List (Fin b))) | ∀ i : Fin (n + 2), #(openLevel S i) = w i} =
        {S | (∀ i : Fin (n + 1), #(openLevel S i) = w i.castSucc) ∧
          #(openLevel S (n + 1)) = w (Fin.last (n + 1))} := by
      ext S
      simp [Fin.forall_fin_succ' (n := n + 1)]
    rw [hset, setBernoulli_setOf_and_card_openLevel_succ_eq p (k := w (Fin.last n).castSucc)
      (fun S ↦ forall_congr' fun i ↦ by
        rw [openLevel_inter_depthEdges (Nat.lt_succ_iff.1 i.isLt)])
      (fun S h ↦ by simpa using h (Fin.last n)), ih, Fin.prod_univ_castSucc (n := n), mul_assoc]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero]

/-- **Percolation on the `b`-ary tree is a branching process.** Under Bernoulli(`p`) bond
percolation on the `b`-ary tree, the generation sizes `n ↦ treeGeneration b n` of the open cluster
of the root form a Galton–Watson process with offspring law `Bin(b, p)`. -/
theorem isGaltonWatson_treeGeneration (b : ℕ) (p : I) :
    IsGaltonWatson (binomial b p) (fun n G ↦ treeGeneration b n G) (treePercolation b p) := by
  rw [isGaltonWatson_iff, hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _
    fun n ↦ (measurable_treeGeneration b n).aemeasurable]
  intro n w
  have hmeas : MeasurableSet
      {G : SimpleGraph (List (Fin b)) | ∀ i : Fin (n + 1), treeGeneration b i G = w i} :=
    Set.ofPred_forall _ ▸ MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun (measurable_treeGeneration b i) measurable_const
  rw [prefixLaw_singleton_eq_measure fun i ↦ (measurable_treeGeneration b i).aemeasurable,
    treePercolation, map_apply measurable_fromEdgeSet hmeas]
  simp only [gwKernel_apply, binomial_convolutionPower]
  rw [← setBernoulli_setOf_forall_card_openLevel_eq]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [setBernoulli_ae_subset] with S hS
  simp [treeGeneration_fromEdgeSet hS]

end GaltonWatson

/-! ### The infinite cluster -/

/-- The open cluster of the root is infinite with probability `1 - q`, where `q` is the extinction
probability of the Galton–Watson process with offspring law `Bin(b, p)`. -/
theorem treePercolation_real_supp_infinite (b : ℕ) (p : I) :
    (treePercolation b p).real {G | (G.connectedComponentMk []).supp.Infinite} =
      1 - (binomial b p).extinctionProb := by
  have hae : {G : SimpleGraph (List (Fin b)) | (G.connectedComponentMk []).supp.Infinite} =ᵐ[
      treePercolation b p] {G | ∃ n, treeGeneration b n G = 0}ᶜ := by
    refine Filter.Eventually.set_eq ?_
    filter_upwards [treePercolation_ae_le b p] with G hG
    simp [supp_infinite_iff_of_le_kAryTree hG, ← treeGeneration_ne_zero_iff]
  have hmeas : MeasurableSet {G : SimpleGraph (List (Fin b)) | ∃ n, treeGeneration b n G = 0} :=
    Set.ofPred_exists _ ▸ MeasurableSet.iUnion fun n ↦
      measurableSet_eq_fun (measurable_treeGeneration b n) measurable_const
  rw [measureReal_congr hae, probReal_compl_eq_one_sub hmeas,
    (isGaltonWatson_treeGeneration b p).measureReal_exists_eq_zero]

/-- `Bin(b, p)` is the point mass at `1` exactly when `b = 1` and `p = 1`. -/
private theorem binomial_singleton_one_eq_one_iff {p : I} :
    binomial b p {1} = 1 ↔ b = 1 ∧ p = 1 := by
  constructor
  · intro h
    -- No mass is left for `0`, so `(1 - p) ^ b = 0`, which forces `p = 1`.
    have h0 : binomial b p {0} = 0 := measure_mono_null (show ({0} : Set ℕ) ⊆ {1}ᶜ by simp)
      (by rw [prob_compl_eq_one_sub (measurableSet_singleton 1), h, tsub_self])
    rw [binomial_singleton, ENNReal.ofReal_eq_zero] at h0
    have hp : (1 - p : ℝ) ^ b = 0 :=
      le_antisymm (by simpa using h0) (pow_nonneg (unitInterval.one_sub_nonneg p) _)
    have hp : p = 1 := Subtype.ext (by
      rw [Set.Icc.coe_one]
      linarith [sub_eq_zero.1 (pow_eq_zero_iff'.1 hp).1])
    subst hp
    rw [binomial_one_right, dirac_apply' _ (measurableSet_singleton 1), Set.indicator_apply] at h
    split_ifs at h with hb
    · exact ⟨hb, rfl⟩
    · simp at h
  · rintro ⟨rfl, rfl⟩
    simp

/-- **The critical value of the `b`-ary tree.** The open cluster of the root is infinite with
positive probability exactly when `b p > 1`, or `b = 1` and `p = 1`. -/
theorem treePercolation_real_supp_infinite_pos_iff (b : ℕ) (p : I) :
    0 < (treePercolation b p).real {G | (G.connectedComponentMk []).supp.Infinite} ↔
      1 < (b : ℝ) * p ∨ (b = 1 ∧ p = 1) := by
  have hmean : (b : ENNReal) * ENNReal.ofReal p ≤ 1 ↔ (b : ℝ) * p ≤ 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_one]
  rw [treePercolation_real_supp_infinite, sub_pos, extinctionProb_le_one.lt_iff_ne, Ne,
    extinctionProb_eq_one_iff, offspringMean_binomial, hmean, not_and_or, not_le, not_not,
    binomial_singleton_one_eq_one_iff]

/-! ### Checks -/

section Checks

/-- The `0`-ary tree is the root alone, so its open cluster is finite: even at `p = 1` the
probability of an infinite cluster is `0`. -/
example (p : I) :
    (treePercolation 0 p).real {G | (G.connectedComponentMk []).supp.Infinite} = 0 :=
  le_antisymm (not_lt.1 ((treePercolation_real_supp_infinite_pos_iff 0 p).not.2 (by simp)))
    measureReal_nonneg

/-- With `b = 2` and `p = 2/3`, the generating function `(1/3 + 2s/3)²` of `Bin(2, 2/3)` has the
fixed points `1/4` and `1` in `[0, 1]`, so the open cluster of the root is infinite with
probability `3/4`. -/
example {p : I} (hp : (p : ℝ) = 2 / 3) :
    (treePercolation 2 p).real {G | (G.connectedComponentMk []).supp.Infinite} = 3 / 4 := by
  obtain ⟨⟨-, -, hfix⟩, hleast⟩ := isLeast_extinctionProb (ν := binomial 2 p)
  have hq : (binomial 2 p).extinctionProb ≤ 1 / 4 :=
    hleast ⟨by norm_num, by norm_num, by rw [pgf_binomial, hp]; norm_num⟩
  rw [pgf_binomial, hp] at hfix
  have : (binomial 2 p).extinctionProb = 1 / 4 := by nlinarith
  rw [treePercolation_real_supp_infinite, this]
  norm_num

end Checks

end TauCeti
