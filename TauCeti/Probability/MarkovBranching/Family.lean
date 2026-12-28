/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovBranching.Graft
public import TauCeti.MeasureTheory.MeasurableSpace.Multiset
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Markov branching families of random rooted trees

Fix a convention `b` for the size of a rooted tree, its number of vertices or of leaves, and a set
`A` of admissible sizes. A *splitting rule* gives for each `n ∈ A` a law `q n` of the root split,
the multiset of the sizes of the subtrees at the root. A *Markov branching family* with this rule is
a family of laws `T n` of random rooted trees of size `n`, `n ∈ A`, such that a tree with law `T n`
has root split with law `q n` and, given the root split `s`, independent subtrees with laws `T i`,
`i ∈ s`. In terms of the graft `TauCeti.ButcherTree.graftLaw`, this is the branching equation
`T n = ∑ₛ q n {s} • graftLaw T s`.

The rule is *valid* (`TauCeti.ButcherTree.Valid`) when each `q n` is a probability concentrated on
the allowed splits of `n` and, in the leaf convention, the split `(n)` has probability `p n < 1`:
such a split adds a unary root above a tree with the same number of leaves, so a tree with law `T n`
starts with a stem of unary vertices whose length is geometric with parameter `p n`.

Every valid rule has a unique Markov branching family. In the leaf convention the branching
equation at size `n` involves `T n` itself through the split `(n)`, so the family is not given by a
plain recursion on the size. Instead, write `Bₙ` for the mixture of the grafts `graftLaw T s` over
the splits `s ≠ (n)`, weighted by `q n`, which only involves smaller sizes. Then `T n` is obtained
by adding a geometric number of unary roots on top of a tree with law `Bₙ`:
`T n = ∑ₖ p n ^ k • (unary^[k])_* Bₙ`, where `Bₙ` has total mass `1 - p n`. Uniqueness follows by
induction on the tree: the mass of a tree under the branching equation only depends on the masses of
its children.

In the leaf convention, adding a unary root multiplies the mass by `p n`, so the restriction of
`T n` to the trees starting with at least `k` unary vertices is `p n ^ k` times the image of `T n`
under adding `k` unary roots. The condition `p n < 1` cannot be dropped: no nonzero measure is
unchanged by adding a unary root, so if the split is `(n)` almost surely, the branching equation at
`n` has no probability solution.

## Main definitions

* `TauCeti.ButcherTree.Valid b A q`: `q` is a valid splitting rule on the admissible sizes `A`.
* `TauCeti.ButcherTree.IsFamily b A q T`: `T` is a Markov branching family with splitting rule `q`.

## Main results

* `TauCeti.ButcherTree.Valid.exists_family`: every valid splitting rule has a Markov branching
  family.
* `TauCeti.ButcherTree.Valid.unique`, `TauCeti.ButcherTree.IsFamily.unique`: two solutions of the
  branching equations of a valid splitting rule, in particular two Markov branching families with
  the same splitting rule, agree at every admissible size.
* `TauCeti.ButcherTree.IsFamily.eq_sum_map_iterate_unary`: the decomposition of `T n` along the
  length of its initial stem of unary vertices.
* `TauCeti.ButcherTree.IsFamily.apply_one_tall`: a tree of size one is a path whose number of
  edges is geometric.
* `TauCeti.ButcherTree.IsFamily.apply_image_iterate_unary`,
  `TauCeti.ButcherTree.IsFamily.restrict_range_iterate_unary`: in the leaf convention, adding `k`
  unary roots multiplies the mass by `p n ^ k`.
* `TauCeti.ButcherTree.IsFamily.apply_range_iterate_unary`: in the leaf convention, a tree with law
  `T n` starts with at least `k` unary vertices with probability `p n ^ k`.
* `TauCeti.ButcherTree.map_unary_eq_self_iff`: the only measure on finite rooted trees unchanged by
  adding a unary root is zero.
* `TauCeti.ButcherTree.eq_zero_of_eq_bind_of_singleton_eq_one`: if the split is `(n)` almost surely,
  the branching equation at `n` only has the zero solution.

## References

* [HM] B. Haas and G. Miermont, [*Scaling limits of Markov branching trees with applications to
  Galton-Watson and random unordered trees*](https://arxiv.org/pdf/1003.3632v3),
  arXiv:1003.3632v3, §§1.2.1–1.2.2.
* [P] C. Pagnard, [*Local limits of Markov Branching trees and their volume
  growth*](https://arxiv.org/pdf/1608.06968v1), arXiv:1608.06968v1, §2.2.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.ButcherTree

variable {b : Size} {A : Set ℕ} {q : ℕ → Measure (Multiset ℕ)} {T U : ℕ → Measure ButcherTree}
  {n : ℕ}

/-- A valid splitting rule `q` on the admissible sizes `A` in the size convention `b`: `A` is an
infinite set of positive sizes containing `1`, and for `n ∈ A` the law `q n` of the root split is a
probability concentrated on the allowed splits of `n`. In the leaf convention the split `(n)`, a
unary root, must moreover have probability less than one. -/
structure Valid (b : Size) (A : Set ℕ) (q : ℕ → Measure (Multiset ℕ)) : Prop where
  /-- There are infinitely many admissible sizes. -/
  infinite : A.Infinite
  /-- The admissible sizes are positive. -/
  subset_Ioi : A ⊆ Ioi 0
  /-- The size one is admissible. -/
  one_mem : 1 ∈ A
  /-- At an admissible size, the root split has a probability law. -/
  isProbabilityMeasure_split : ∀ n ∈ A, IsProbabilityMeasure (q n)
  /-- At an admissible size, the root split is almost surely allowed. -/
  ae_allowed : ∀ n ∈ A, ∀ᵐ s ∂q n, Allowed b A n s
  /-- In the leaf convention, the unary split `(n)` has probability less than one. -/
  leaves_singleton_lt_one : b = .leaves → ∀ n ∈ A, q n {{n}} < 1

/-- A Markov branching family `T` with the valid splitting rule `q`: for `n ∈ A`, `T n` is the law
of a random rooted tree of size `n`, whose root split has law `q n` and whose subtrees are
independent with laws `T i` given the root split. -/
structure IsFamily (b : Size) (A : Set ℕ) (q : ℕ → Measure (Multiset ℕ))
    (T : ℕ → Measure ButcherTree) : Prop extends Valid b A q where
  /-- At an admissible size, `T n` is a probability law. -/
  isProbabilityMeasure : ∀ n ∈ A, IsProbabilityMeasure (T n)
  /-- At an admissible size `n`, `T n` is carried by trees of size `n`. -/
  ae_size : ∀ n ∈ A, ∀ᵐ t ∂T n, size b t = n
  /-- The branching equation: `T n` is the mixture over the root split `s`, with law `q n`, of the
  grafts of independent trees with laws `T i`, `i ∈ s`. -/
  branch : ∀ n ∈ A, T n = (q n).bind fun s ↦ graftLaw T s.toList

/-- In the vertex convention, the split `(n)` is never allowed at size `n`, so it has probability
zero. -/
theorem Valid.singleton_eq_zero_of_vertices (h : Valid .vertices A q) (hn : n ∈ A) :
    q n {{n}} = 0 :=
  measure_eq_zero_iff_ae_notMem.2 <| (h.ae_allowed n hn).mono fun s hs hsn ↦ by
    rw [mem_singleton_iff.1 hsn, allowed_vertices_iff, Multiset.sum_singleton] at hs
    omega

/-- In both conventions, the unary split `(n)` has probability less than one. -/
theorem Valid.singleton_lt_one (h : Valid b A q) (hn : n ∈ A) : q n {{n}} < 1 := by
  cases b
  · rw [h.singleton_eq_zero_of_vertices hn]
    exact zero_lt_one
  · exact h.leaves_singleton_lt_one rfl n hn

/-! ### The part of the branching equation without a unary root -/

/-- The mixture over the splits `s ≠ (n)`, weighted by `q n`, of the grafts of independent trees
with laws `T i`, `i ∈ s`. Its total mass is `1 - q n {(n)}`. -/
private def rest (q : ℕ → Measure (Multiset ℕ)) (T : ℕ → Measure ButcherTree) (n : ℕ) :
    Measure ButcherTree :=
  ((q n).restrict {{n}}ᶜ).bind fun s ↦ graftLaw T s.toList

private theorem rest_def (q : ℕ → Measure (Multiset ℕ)) (T : ℕ → Measure ButcherTree) (n : ℕ) :
    rest q T n = ((q n).restrict {{n}}ᶜ).bind fun s ↦ graftLaw T s.toList := (rfl)

private theorem rest_apply (q : ℕ → Measure (Multiset ℕ)) (T : ℕ → Measure ButcherTree) (n : ℕ)
    (E : Set ButcherTree) :
    rest q T n E = ∫⁻ s in {{n}}ᶜ, graftLaw T s.toList E ∂q n := by
  rw [rest_def, Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable]

/-- The branching equation at `n` splits into the unary split `(n)`, which adds a unary root above a
tree with law `T n`, and the other splits. -/
private theorem bind_graftLaw_apply (q : ℕ → Measure (Multiset ℕ)) (T : ℕ → Measure ButcherTree)
    (n : ℕ) (E : Set ButcherTree) :
    ((q n).bind fun s ↦ graftLaw T s.toList) E = T n (unary ⁻¹' E) * q n {{n}} + rest q T n E := by
  rw [Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable,
    ← lintegral_add_compl _ (measurableSet_singleton {n}), lintegral_singleton,
    Multiset.toList_singleton, graftLaw_singleton,
    Measure.map_apply (measurable_of_countable _) .of_discrete, rest_apply]

/-- The parts of an allowed split other than `(n)` are admissible sizes smaller than `n`. -/
private theorem Valid.mem_and_lt (h : Valid b A q) {s : Multiset ℕ} (hs : Allowed b A n s)
    (hsn : s ≠ {n}) {i : ℕ} (hi : i ∈ s.toList) : i ∈ A ∧ i < n := by
  rw [Multiset.mem_toList] at hi
  exact ⟨hs.mem hi, hs.lt_of_mem_of_ne_singleton h.subset_Ioi hi hsn⟩

/-- The part of the branching equation without a unary root only involves sizes smaller than `n`.
-/
private theorem rest_congr (h : Valid b A q) (hn : n ∈ A) (hTU : ∀ i ∈ A, i < n → T i = U i) :
    rest q T n = rest q U n := by
  rw [rest_def, rest_def]
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_restrict_mem (measurableSet_singleton _).compl,
    ae_restrict_of_ae (h.ae_allowed n hn)] with s hsn hs
  exact graftLaw_congr fun i hi ↦ hTU i (h.mem_and_lt hs hsn hi).1 (h.mem_and_lt hs hsn hi).2

/-- Adding a geometric number of unary roots: the mass of a set `E` under
`∑ₖ p ^ k • (unary^[k])_* μ`. -/
private theorem sum_map_iterate_unary_apply (p : ℝ≥0∞) (μ : Measure ButcherTree)
    (E : Set ButcherTree) :
    (Measure.sum fun k : ℕ ↦ p ^ k • μ.map (unary^[k])) E = ∑' k, p ^ k * μ (unary^[k] ⁻¹' E) := by
  simp [Measure.sum_apply _ (.of_discrete), Measure.map_apply (measurable_of_countable _)
    (.of_discrete)]

/-- A family which adds a geometric number of unary roots, with parameter `q n {(n)}`, on top of the
part of its branching equation without a unary root satisfies the branching equation at `n`. -/
private theorem eq_bind_of_eq_sum
    (h : T n = Measure.sum fun k : ℕ ↦ q n {{n}} ^ k • (rest q T n).map (unary^[k])) :
    T n = (q n).bind fun s ↦ graftLaw T s.toList := by
  refine Measure.ext fun E _ ↦ ?_
  -- The term `k = 0` of the geometric sum is the mass of `E` under the other splits, and the terms
  -- `k ≥ 1` add up to `q n {(n)}` times the mass of `unary ⁻¹' E`.
  have hpeel : T n E = rest q T n E + T n (unary ⁻¹' E) * q n {{n}} := by
    rw [h, sum_map_iterate_unary_apply, sum_map_iterate_unary_apply,
      tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_right]
    simp only [pow_zero, one_mul, Function.iterate_zero, preimage_id_eq, id_eq]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [Function.iterate_succ', preimage_comp, pow_succ, mul_right_comm]
  exact hpeel.trans <| (add_comm _ _).trans (bind_graftLaw_apply q T n E).symm

/-! ### Construction -/

/-- The law at size `n` of the Markov branching family with splitting rule `q`, constructed by
strong induction on the size: a geometric number of unary roots, with parameter `q n {(n)}`, on top
of the mixture of the grafts along the splits other than `(n)`. -/
private def law (q : ℕ → Measure (Multiset ℕ)) (n : ℕ) : Measure ButcherTree :=
  Measure.sum fun k : ℕ ↦ q n {{n}} ^ k •
    (rest q (fun i ↦ if i < n then law q i else 0) n).map (unary^[k])
termination_by n

/-- The constructed laws are probabilities carried by trees of the prescribed size. -/
private theorem isProbabilityMeasure_law_and_ae_size (h : Valid b A q) (hn : n ∈ A) :
    IsProbabilityMeasure (law q n) ∧ ∀ᵐ t ∂law q n, size b t = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have := h.isProbabilityMeasure_split n hn
  rw [law]
  set L : ℕ → Measure ButcherTree := fun i ↦ if i < n then law q i else 0
  -- Along a split other than `(n)`, the graft is a probability carried by trees of size `n`.
  have hae : ∀ᵐ s ∂(q n).restrict {{n}}ᶜ,
      IsProbabilityMeasure (graftLaw L s.toList) ∧ ∀ᵐ t ∂graftLaw L s.toList, size b t = n := by
    filter_upwards [ae_restrict_mem (measurableSet_singleton _).compl,
      ae_restrict_of_ae (h.ae_allowed n hn)] with s hsn hs
    have hL (i : ℕ) (hi : i ∈ s.toList) : L i = law q i := ite_eq_left (h.mem_and_lt hs hsn hi).2
    refine ⟨isProbabilityMeasure_graftLaw fun i hi ↦ ?_,
      ae_size_graftLaw (by rwa [Multiset.coe_toList]) (h.subset_Ioi hn) fun i hi ↦ ?_⟩
    · rw [hL i hi]
      exact (ih i (h.mem_and_lt hs hsn hi).2 (h.mem_and_lt hs hsn hi).1).1
    · rw [hL i hi]
      exact (ih i (h.mem_and_lt hs hsn hi).2 (h.mem_and_lt hs hsn hi).1).2
  have huniv : rest q L n univ = 1 - q n {{n}} := by
    rw [rest_apply, ← prob_compl_eq_one_sub (measurableSet_singleton _), ← setLIntegral_one]
    exact setLIntegral_congr_fun_ae (measurableSet_singleton _).compl <|
      (ae_restrict_iff' (measurableSet_singleton _).compl).1 <| hae.mono fun s hs ↦
        hs.1.measure_univ
  have hsize : rest q L n {t | ¬size b t = n} = 0 := by
    rw [rest_apply]
    exact (lintegral_congr_ae <| hae.mono fun s hs ↦ ae_iff.1 hs.2).trans (lintegral_zero)
  refine ⟨⟨?_⟩, ae_iff.2 ?_⟩
  · rw [sum_map_iterate_unary_apply]
    simp only [preimage_univ, huniv, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.inv_mul_cancel (tsub_pos_of_lt (h.singleton_lt_one hn)).ne' (by simp)
  · rw [sum_map_iterate_unary_apply, tsum_eq_zero_iff]
    rintro (_ | k)
    · simpa using hsize
    cases b
    · simp [h.singleton_eq_zero_of_vertices hn]
    · have : unary^[k + 1] ⁻¹' {t | ¬size .leaves t = n} = {t | ¬size .leaves t = n} := by
        ext t
        simp
      rw [this, hsize, mul_zero]

/-- The constructed laws satisfy the branching equation. -/
private theorem law_branch (h : Valid b A q) (hn : n ∈ A) :
    law q n = (q n).bind fun s ↦ graftLaw (law q) s.toList := by
  have hL : rest q (fun i ↦ if i < n then law q i else 0) n = rest q (law q) n :=
    rest_congr h hn fun i _ hi ↦ ite_eq_left hi
  exact eq_bind_of_eq_sum (by rw [law, hL])

/-- The constructed laws form a Markov branching family. -/
private theorem isFamily_law (h : Valid b A q) : IsFamily b A q (law q) where
  toValid := h
  isProbabilityMeasure _ hn := (isProbabilityMeasure_law_and_ae_size h hn).1
  ae_size _ hn := (isProbabilityMeasure_law_and_ae_size h hn).2
  branch _ hn := law_branch h hn

/-! ### Existence and uniqueness -/

/-- **Existence of Markov branching families.** Every valid splitting rule has a Markov branching
family, also in the leaf convention, where the split `(n)` makes the branching equation at size `n`
refer to `T n` itself, so the stem of unary vertices can be arbitrarily long. -/
theorem Valid.exists_family (h : Valid b A q) : ∃ T, IsFamily b A q T :=
  ⟨law q, isFamily_law h⟩

/-- **Uniqueness of solutions of the branching equations.** For a valid splitting rule, two
families of laws satisfying the branching equations agree at every admissible size, whether or not
they are probabilities carried by trees of the right size. -/
theorem Valid.unique (h : Valid b A q)
    (hT : ∀ n ∈ A, T n = (q n).bind fun s ↦ graftLaw T s.toList)
    (hU : ∀ n ∈ A, U n = (q n).bind fun s ↦ graftLaw U s.toList) : EqOn T U A := by
  suffices h : ∀ t, ∀ n ∈ A, T n {t} = U n {t} from
    fun n hn ↦ Measure.ext_of_singleton fun t ↦ h t n hn
  intro t
  induction t using induction_on with
  | h c ih =>
  intro n hn
  rw [hT n hn, hU n hn,
    Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable,
    Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable]
  exact lintegral_congr_ae <| (h.ae_allowed n hn).mono fun s hs ↦
    graftLaw_singleton_node_congr fun i hi u hu ↦ ih u hu i (hs.mem (Multiset.mem_toList.1 hi))

/-- **Uniqueness of Markov branching families.** Two Markov branching families with the same
splitting rule agree at every admissible size. -/
theorem IsFamily.unique (hT : IsFamily b A q T) (hU : IsFamily b A q U) : EqOn T U A :=
  hT.toValid.unique hT.branch hU.branch

/-- **The initial stem of a Markov branching tree.** At an admissible size `n`,
`T n = ∑ₖ p ^ k • (unary^[k])_* Bₙ`, where `p = q n {(n)}` and `Bₙ` is the mixture, weighted by
`q n`, of the grafts along the splits other than `(n)`, of total mass `1 - p`. Thus a tree with law
`T n` is obtained by adding `k` unary roots, with probability `p ^ k (1 - p)`, on top of an
independent tree with law `Bₙ / (1 - p)`. -/
theorem IsFamily.eq_sum_map_iterate_unary (h : IsFamily b A q T) (hn : n ∈ A) :
    T n = Measure.sum fun k : ℕ ↦ q n {{n}} ^ k •
      (((q n).restrict {{n}}ᶜ).bind fun s ↦ graftLaw T s.toList).map (unary^[k]) := by
  have hlaw : EqOn (law q) T A := h.toValid.unique (fun _ hn ↦ law_branch h.toValid hn) h.branch
  have hL : rest q (fun i ↦ if i < n then law q i else 0) n = rest q T n :=
    rest_congr h.toValid hn fun i hi hin ↦ (ite_eq_left hin).trans (hlaw hi)
  rw [← hlaw hn, law, hL, rest_def]

/-- **A tree of size one is a path of geometric length.** A tree with law `T 1` is the tall tree
`tall k`, the path with `k` edges, with probability `p ^ k (1 - p)`, where `p = q 1 {(1)}` is the
probability of continuing the path. In the vertex convention `p = 0`, and `T 1` is the point mass at
the single vertex. -/
theorem IsFamily.apply_one_tall (h : IsFamily b A q T) (k : ℕ) :
    T 1 {tall k} = q 1 {{1}} ^ k * (1 - q 1 {{1}}) := by
  have := h.isProbabilityMeasure_split 1 h.one_mem
  -- At size one, the only allowed split other than `(1)` is the empty split of a single vertex.
  have hrest : ((q 1).restrict {{1}}ᶜ).bind (fun s ↦ graftLaw T s.toList) =
      (1 - q 1 {{1}}) • Measure.dirac (node 0) := by
    rw [← prob_compl_eq_one_sub (measurableSet_singleton _),
      ← Measure.restrict_apply_univ, ← Measure.bind_const]
    refine Measure.bind_congr_right ?_
    filter_upwards [ae_restrict_mem (measurableSet_singleton _).compl,
      ae_restrict_of_ae (h.ae_allowed 1 h.one_mem)] with s hsn hs
    obtain rfl : s = 0 := by
      cases b
      · exact (allowed_vertices_one_iff h.subset_Ioi).1 hs
      · exact ((allowed_leaves_one_iff h.subset_Ioi h.one_mem).1 hs).resolve_right hsn
    rw [Multiset.toList_zero, graftLaw_nil]
  rw [h.eq_sum_map_iterate_unary h.one_mem, hrest, sum_map_iterate_unary_apply,
    tsum_eq_single k fun j hj ↦ by simp [hj]]
  simp

/-! ### The initial stem in the leaf convention -/

/-- In the leaf convention, the grafts along the allowed splits other than `(n)` have no unary
root. -/
private theorem rest_range_unary (h : Valid .leaves A q) (hn : n ∈ A)
    (T : ℕ → Measure ButcherTree) : rest q T n (range unary) = 0 := by
  rw [rest_apply]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem (measurableSet_singleton _).compl,
    ae_restrict_of_ae (h.ae_allowed n hn)] with s hsn hs
  refine graftLaw_range_unary fun h1 ↦ ?_
  -- A split with a single part `m` is only allowed in the leaf convention when `m = n`.
  obtain ⟨m, rfl⟩ := Multiset.card_eq_one.1 (by rwa [Multiset.length_toList] at h1)
  rcases (allowed_leaves_iff.1 hs).2 with hsum | ⟨-, h0⟩
  · rw [Multiset.sum_singleton] at hsum
    exact hsn (by rw [hsum]; rfl)
  · exact Multiset.singleton_ne_zero m h0

/-- **Adding a unary root.** In the leaf convention, a tree with law `T n` is the unary root over a
tree in `E` with probability `p * T n E`, where `p = q n {(n)}`. -/
theorem IsFamily.apply_image_unary (h : IsFamily .leaves A q T) (hn : n ∈ A)
    (E : Set ButcherTree) : T n (unary '' E) = q n {{n}} * T n E := by
  conv_lhs => rw [h.branch n hn]
  rw [bind_graftLaw_apply, unary_injective.preimage_image,
    measure_mono_null (image_subset_range _ _) (rest_range_unary h.toValid hn T), add_zero,
    mul_comm]

/-- **Adding `k` unary roots.** In the leaf convention, a tree with law `T n` is obtained by adding
`k` unary roots above a tree in `E` with probability `p ^ k * T n E`, where `p = q n {(n)}`. The
trees whose root is not unary have total probability `1 - p` (by `k = 1` in
`TauCeti.ButcherTree.IsFamily.apply_range_iterate_unary`), so taking for `E` a set of such trees
shows that the length of the initial stem of unary vertices is geometric with parameter `p`, and
independent of the tree left after removing it. -/
theorem IsFamily.apply_image_iterate_unary (h : IsFamily .leaves A q T) (hn : n ∈ A) (k : ℕ)
    (E : Set ButcherTree) : T n (unary^[k] '' E) = q n {{n}} ^ k * T n E := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', image_comp, h.apply_image_unary hn, ih, pow_succ', mul_assoc]

/-- **The initial stem of a Markov branching tree in the leaf convention.** The restriction of
`T n` to the trees that start with at least `k` unary vertices is `p ^ k` times the image of `T n`
under adding `k` unary roots, where `p = q n {(n)}`. -/
theorem IsFamily.restrict_range_iterate_unary (h : IsFamily .leaves A q T) (hn : n ∈ A) (k : ℕ) :
    (T n).restrict (range (unary^[k])) = q n {{n}} ^ k • (T n).map (unary^[k]) := by
  refine Measure.ext fun E _ ↦ ?_
  rw [Measure.restrict_apply .of_discrete, ← image_preimage_eq_inter_range,
    h.apply_image_iterate_unary hn, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) .of_discrete]

/-- In the leaf convention, a tree with law `T n` starts with at least `k` unary vertices with
probability `p ^ k`, where `p = q n {(n)}`. -/
theorem IsFamily.apply_range_iterate_unary (h : IsFamily .leaves A q T) (hn : n ∈ A) (k : ℕ) :
    T n (range (unary^[k])) = q n {{n}} ^ k := by
  have := h.isProbabilityMeasure n hn
  rw [← image_univ, h.apply_image_iterate_unary hn, measure_univ, mul_one]

/-! ### No law is invariant under adding a unary root -/

/-- **No law is invariant under adding a unary root.** The only measure on finite rooted trees that
is unchanged by adding a unary root is zero. -/
@[simp] theorem map_unary_eq_self_iff {μ : Measure ButcherTree} : μ.map unary = μ ↔ μ = 0 := by
  refine ⟨fun h ↦ Measure.ext_of_singleton fun t ↦ ?_, fun h ↦ by rw [h, Measure.map_zero]⟩
  have hk (k : ℕ) : μ.map (unary^[k]) = μ := by
    induction k with
    | zero => exact Measure.map_id
    | succ k ih =>
      rw [Function.iterate_succ', ← Measure.map_map (measurable_of_countable _)
        (measurable_of_countable _), ih, h]
  -- A tree of order `m` is not obtained by adding `m` unary roots.
  have hempty : unary^[t.order] ⁻¹' {t} = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu ↦ ?_
    have := congrArg order (mem_singleton_iff.1 (mem_preimage.1 hu))
    rw [order_iterate_unary] at this
    have := one_le_order u
    omega
  rw [← hk t.order, Measure.map_apply (measurable_of_countable _) .of_discrete, hempty,
    measure_empty, FunLike.coe_zero, Pi.zero_apply]

/-- **A sure unary split admits no law.** If the root split at the size `n` is `(n)` almost surely,
then the only solution of the branching equation at `n` is zero, whatever the laws at the other
sizes: this equation says that `T n` is unchanged by adding a unary root. In particular it has no
probability solution, which is why a valid splitting rule in the leaf convention gives the split
`(n)` probability less than one. -/
theorem eq_zero_of_eq_bind_of_singleton_eq_one [IsProbabilityMeasure (q n)] (hq : q n {{n}} = 1)
    (hT : T n = (q n).bind fun s ↦ graftLaw T s.toList) : T n = 0 := by
  have hc : q n {{n}}ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _), hq, tsub_self]
  refine map_unary_eq_self_iff.1 <| Measure.ext fun E _ ↦ ?_
  conv_rhs => rw [hT]
  rw [Measure.map_apply (measurable_of_countable _) .of_discrete, bind_graftLaw_apply, hq, mul_one,
    rest_apply, setLIntegral_measure_zero _ _ hc, add_zero]

end TauCeti.ButcherTree
