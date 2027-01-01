/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Space
public import TauCeti.Topology.Algebra.GroupAction.Geometric
public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Geometry.Group.WordMetric.Growth
import TauCeti.Geometry.Group.WordMetric.QuasiIsometry

/-!
# The Svarc–Milnor lemma

Let a group `G` act isometrically on a pseudometric space `X`, and fix `x₀ : X`. Suppose that
every point of `X` lies within distance `R` of the orbit of `x₀`, and that any two points `x, y`
are joined by a chain of at most `L * dist x y + C` steps of length at most `r`, a coarse form of
being a length space. Then the set `S` of elements moving `x₀` by at most `2 * R + r` generates
`G`, and, for any generating family in which the elements of `S` have word length at most `M`, the
word length of `g` is at most `M * (n + 1)` if a chain from `x₀` to `g • x₀` has `n` steps.
If the action is moreover metrically proper, `S` is finite, so `G` is finitely generated, and
every orbit map from `G` with the word metric of a finite generating family is a quasi-isometry.

The set `S`, defined by the displacement of `x₀`, is contained in the set of `g` for which `g • B`
meets `B` for the closed ball `B` of radius `2 * R + r` about `x₀`, the set used in the usual
statement; its finiteness follows from metric properness in the same way.

For example, `ℤ` acting on `ℝ` by translations is quasi-isometric to `ℝ`.

## Main results

* `Group.Generators.dist_smul_le_mul_wordLength`: under an isometric action, if each generator
  moves a point by at most `K`, the displacement of the point is at most `K` times the word length.
* `TauCeti.closure_setOf_dist_smul_le_eq_top`: the elements of small displacement generate `G`.
* `Group.Generators.wordLength_le_mul_add_one_of_chain`: for any generating family in which the
  elements of `S` have word length at most `M`, the word length of `g` is at most `M * (n + 1)` if
  a chain from `x₀` to `g • x₀` has `n` steps.
* `TauCeti.IsMetricallyProperAction.isMulFG`: a group acting geometrically on such a space is
  finitely generated.
* `TauCeti.IsMetricallyProperAction.exists_quasiIsometryWith_smul`: the Svarc–Milnor lemma, every
  orbit map is a quasi-isometry.
* `TauCeti.IsMetricallyProperAction.exists_quasiIsometryWith_smul_of_isGeodesicSpace`: the lemma
  for geodesic spaces, which satisfy the chain condition by
  `TauCeti.IsGeodesicSpace.exists_chain_dist_le_one`.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, AMS Colloquium Publications 63 (2018),
  Theorem 8.37.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer (1999),
  Proposition I.8.19.
-/

public section

namespace TauCeti

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [PseudoMetricSpace X]

/-- Under an isometric action, the displacement of a point is at most `K` times the word length,
if each generator moves it by at most `K`. -/
@[to_additive _root_.AddGroup.Generators.dist_vadd_le_mul_wordLength
/-- Under an isometric additive action, the displacement of a point is at most `K`
times the word length, if each generator moves it by at most `K`. -/]
theorem _root_.Group.Generators.dist_smul_le_mul_wordLength {ι : Type*}
    (P : Group.Generators G ι) [IsIsometricSMul G X] {x : X} {K : ℝ}
    (hP : ∀ i, dist (P.val i • x) x ≤ K) (g : G) : dist (g • x) x ≤ K * P.wordLength g := by
  rcases le_or_gt 0 K with hK | hK
  · -- `g` is a product of `P.wordLength g` elements moving `x` by at most `K`
    have hsub : insert 1 (Set.range P.val ∪ (Set.range P.val)⁻¹) ⊆
        {γ : G | dist (γ • x) x ≤ K} := by
      rintro γ (rfl | ⟨i, rfl⟩ | hγ)
      · simpa using hK
      · exact hP i
      · obtain ⟨i, hi⟩ := Set.mem_inv.mp hγ
        obtain rfl : γ = (P.val i)⁻¹ := by rw [hi, inv_inv]
        rw [Set.mem_ofPred_eq, ← dist_smul (P.val i), smul_inv_smul, dist_comm]
        exact hP i
    have hg := (P.setOf_wordLength_le_eq_pow (P.wordLength g)).subset (le_refl (P.wordLength g))
    exact (dist_smul_le_of_mem_pow (Set.pow_subset_pow_left hsub hg)).trans_eq (mul_comm _ _)
  · -- no generator moves `x` by a negative distance, so `P` has no generators and `g = 1`
    obtain ⟨l, -, rfl⟩ := P.exists_isGeodesic g
    cases l with
    | nil => simp
    | cons a _ =>
      have h1 := hP a.1
      have h2 := dist_nonneg (x := P.val a.1 • x) (y := x)
      linarith

/-- Following a chain from `x₀` to `g • x₀` with steps at most `r` by orbit points within `R`
writes `g` as a product of one more element than the chain has steps, each moving `x₀` by at most
`2 * R + r`. -/
@[to_additive exists_list_sum_of_chain /-- Following a chain from `x₀` to `g +ᵥ x₀` with steps at
most `r` by orbit points within `R` writes `g` as a sum of one more element than the chain has
steps, each moving `x₀` by at most `2 * R + r`. -/]
private theorem exists_list_of_chain [IsIsometricSMul G X] {x₀ : X} {R r : ℝ}
    (hR : ∀ x, ∃ g : G, dist (g • x₀) x ≤ R) (hr : 0 ≤ r) {n : ℕ} {c : ℕ → X}
    (hc0 : c 0 = x₀) (hc : ∀ i < n, dist (c i) (c (i + 1)) ≤ r) (g : G) (hcn : c n = g • x₀) :
    ∃ l : List G, (∀ s ∈ l, dist (s • x₀) x₀ ≤ 2 * R + r) ∧ l.length = n + 1 ∧ l.prod = g := by
  have hR0 : 0 ≤ R := dist_nonneg.trans (hR x₀).choose_spec
  have key : ∀ i ≤ n, ∃ l : List G, (∀ s ∈ l, dist (s • x₀) x₀ ≤ 2 * R + r) ∧
      l.length = i ∧ dist (l.prod • x₀) (c i) ≤ R := by
    intro i
    induction i with
    | zero => exact fun _ ↦ ⟨[], by simp, rfl, by simpa [hc0] using hR0⟩
    | succ i ih =>
      intro hi
      obtain ⟨l, hlS, hll, hld⟩ := ih (by omega)
      obtain ⟨h, hh⟩ := hR (c (i + 1))
      refine ⟨l ++ [l.prod⁻¹ * h], fun s hs ↦ ?_, by simp [hll], by simpa using hh⟩
      rcases List.mem_append.mp hs with hs | hs
      · exact hlS s hs
      · rw [List.mem_singleton.mp hs, ← dist_smul_smul_eq_dist_inv_mul_smul]
        linarith [dist_triangle4 (l.prod • x₀) (c i) (c (i + 1)) (h • x₀), hc i (by omega),
          dist_comm (c (i + 1)) (h • x₀)]
  obtain ⟨l, hlS, hll, hld⟩ := key n le_rfl
  refine ⟨l ++ [l.prod⁻¹ * g], fun s hs ↦ ?_, by simp [hll], by simp⟩
  rcases List.mem_append.mp hs with hs | hs
  · exact hlS s hs
  · rw [List.mem_singleton.mp hs, ← dist_smul_smul_eq_dist_inv_mul_smul]
    rw [hcn] at hld
    linarith

/-- If every point is within `R` of the orbit of `x₀` and every point is reached from `x₀` by a
chain with steps at most `r ≥ 0`, then the elements moving `x₀` by at most `2 * R + r` generate
the group. -/
@[to_additive /-- If every point is within `R` of the orbit of `x₀` and every point is reached from
`x₀` by a chain with steps at most `r ≥ 0`, then the elements moving `x₀` by at most `2 * R + r`
generate the additive group. -/]
theorem closure_setOf_dist_smul_le_eq_top [IsIsometricSMul G X] {x₀ : X} {R r : ℝ}
    (hR : ∀ x, ∃ g : G, dist (g • x₀) x ≤ R) (hr : 0 ≤ r)
    (hX : ∀ y : X, ∃ (n : ℕ) (c : ℕ → X), c 0 = x₀ ∧ c n = y ∧
      ∀ i < n, dist (c i) (c (i + 1)) ≤ r) :
    Subgroup.closure {g : G | dist (g • x₀) x₀ ≤ 2 * R + r} = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  obtain ⟨n, c, hc0, hcn, hc⟩ := hX (g • x₀)
  obtain ⟨l, hlS, -, rfl⟩ := exists_list_of_chain hR hr hc0 hc g hcn
  exact (Subgroup.closure _).list_prod_mem fun s hs ↦
    Subgroup.subset_closure (Set.mem_ofPred.mpr (hlS s hs))

/-- In the situation of `closure_setOf_dist_smul_le_eq_top`, if a chain from `x₀` to `g • x₀` has
`n` steps, then `g` has word length at most `M * (n + 1)` for any generating family in which the
elements moving `x₀` by at most `2 * R + r` have length at most `M`. -/
@[to_additive _root_.AddGroup.Generators.wordLength_le_mul_add_one_of_chain /-- In the situation of
`closure_setOf_dist_vadd_le_eq_top`, if a chain from `x₀` to `g +ᵥ x₀` has `n` steps, then `g` has
word length at most `M * (n + 1)` for any generating family in which the elements moving `x₀` by at
most `2 * R + r` have length at most `M`. -/]
theorem _root_.Group.Generators.wordLength_le_mul_add_one_of_chain {ι : Type*}
    (P : Group.Generators G ι) [IsIsometricSMul G X] {x₀ : X} {R r : ℝ} {M n : ℕ} {c : ℕ → X}
    {g : G} (hR : ∀ x, ∃ g : G, dist (g • x₀) x ≤ R) (hr : 0 ≤ r) (hc0 : c 0 = x₀)
    (hc : ∀ i < n, dist (c i) (c (i + 1)) ≤ r) (hcn : c n = g • x₀)
    (hP : ∀ s : G, dist (s • x₀) x₀ ≤ 2 * R + r → P.wordLength s ≤ M) :
    P.wordLength g ≤ M * (n + 1) := by
  obtain ⟨l, hlS, hll, rfl⟩ := exists_list_of_chain hR hr hc0 hc g hcn
  have h := P.wordLength_prod_le (l := l) (M := M) fun s hs ↦ hP s (hlS s hs)
  rwa [hll] at h

/-- For a cobounded, metrically proper isometric action with chains of steps at most `r` from
`x₀`, some `R` bounds the distance to the orbit of `x₀`, and the finitely many elements moving
`x₀` by at most `2 * R + max r 0` generate the group. -/
@[to_additive /-- For a cobounded, metrically proper isometric additive action with chains of steps
at most `r` from `x₀`, some `R` bounds the distance to the orbit of `x₀`, and the finitely many
elements moving `x₀` by at most `2 * R + max r 0` generate the additive group. -/]
private theorem exists_finite_closure_setOf_dist_smul_le_eq_top [IsIsometricSMul G X]
    (hp : IsMetricallyProperAction G X) (hc : IsCoboundedAction G X) {x₀ : X} {r : ℝ}
    (hX : ∀ y : X, ∃ (n : ℕ) (c : ℕ → X), c 0 = x₀ ∧ c n = y ∧
      ∀ i < n, dist (c i) (c (i + 1)) ≤ r) :
    ∃ R : ℝ, (∀ x, ∃ g : G, dist (g • x₀) x ≤ R) ∧
      Subgroup.closure {g : G | dist (g • x₀) x₀ ≤ 2 * R + max r 0} = ⊤ ∧
      {g : G | dist (g • x₀) x₀ ≤ 2 * R + max r 0}.Finite := by
  obtain ⟨R, hR⟩ := hc.exists_dist_smul_le x₀
  have hS := closure_setOf_dist_smul_le_eq_top hR (le_max_right r 0) fun y ↦
    (hX y).imp fun _ ⟨c, h0, hn, hc⟩ ↦ ⟨c, h0, hn, fun i hi ↦ (hc i hi).trans (le_max_left r 0)⟩
  exact ⟨R, hR, hS, hp.finite_setOf_dist_smul_le x₀ _⟩

/-- A group acting isometrically, metrically properly and coboundedly on a space in which every
point is reached from `x₀` by a chain of uniformly short steps is finitely generated. -/
@[to_additive /-- An additive group acting isometrically, metrically properly and coboundedly on a
space in which every point is reached from `x₀` by a chain of uniformly short steps is finitely
generated. -/]
theorem IsMetricallyProperAction.isMulFG [IsIsometricSMul G X] (hp : IsMetricallyProperAction G X)
    (hc : IsCoboundedAction G X) {x₀ : X} {r : ℝ}
    (hX : ∀ y : X, ∃ (n : ℕ) (c : ℕ → X), c 0 = x₀ ∧ c n = y ∧
      ∀ i < n, dist (c i) (c (i + 1)) ≤ r) :
    IsMulFG G := by
  obtain ⟨_, -, hS, hfin⟩ := exists_finite_closure_setOf_dist_smul_le_eq_top hp hc hX
  have := hfin.to_subtype
  exact (Group.Generators.ofSet hS).fg

/-- If every point is within `R` of the orbit of `x` and any `y` is reached from `x` by a chain of
at most `L * dist x y + C` steps of length at most `r`, then the orbit map of `x` is a
quasi-isometric embedding for the word metric of the elements moving `x` by at most
`2 * R + max r 0`. -/
@[to_additive /-- If every point is within `R` of the orbit of `x` and any `y` is reached from `x`
by a chain of at most `L * dist x y + C` steps of length at most `r`, then the orbit map of `x` is a
quasi-isometric embedding for the word metric of the elements moving `x` by at most
`2 * R + max r 0`. -/]
private theorem exists_quasiIsometricEmbeddingWith_smul_ofSet [IsIsometricSMul G X] {x : X}
    {R r L C : ℝ} (hR : ∀ y, ∃ g : G, dist (g • x) y ≤ R)
    (hX : ∀ y : X, ∃ (n : ℕ) (c : ℕ → X), (n : ℝ) ≤ L * dist x y + C ∧ c 0 = x ∧ c n = y ∧
      ∀ i < n, dist (c i) (c (i + 1)) ≤ r)
    (hS : Subgroup.closure {g : G | dist (g • x) x ≤ 2 * R + max r 0} = ⊤) :
    ∃ L₀ C₀ : ℝ, Metric.QuasiIsometricEmbeddingWith L₀ C₀
      (fun w : (Group.Generators.ofSet hS).WithWordMetric ↦
        (Group.Generators.ofSet hS).toWithWordMetric.symm w • x) := by
  set Q := Group.Generators.ofSet hS with hQ
  have hC : 0 ≤ C := by
    obtain ⟨n, c, hn, -⟩ := hX x
    rw [dist_self, mul_zero, zero_add] at hn
    exact (Nat.cast_nonneg n).trans hn
  have hr : 0 ≤ max r 0 := le_max_right r 0
  -- `L₀` dominates `L`, `1` and the displacement of the generators of `Q`
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = max (max L 1) (2 * R + max r 0) := ⟨_, rfl⟩
  have hL₀1 : 1 ≤ L₀ := hL₀ ▸ (le_max_right L 1).trans (le_max_left _ _)
  have hLL₀ : L ≤ L₀ := hL₀ ▸ (le_max_left L 1).trans (le_max_left _ _)
  have hKL₀ : 2 * R + max r 0 ≤ L₀ := hL₀ ▸ le_max_right _ _
  -- upper bound: the displacement is at most `2 * R + max r 0` times the word length
  have hup : ∀ k : G, dist (k • x) x ≤ L₀ * Q.wordLength k + (C + 1) := fun k ↦ by
    have h1 := Q.dist_smul_le_mul_wordLength
      (fun s ↦ by simpa only [hQ, Group.Generators.ofSet_val, Set.mem_ofPred_eq] using s.property) k
    have h2 := mul_le_mul_of_nonneg_right hKL₀ (Nat.cast_nonneg (α := ℝ) (Q.wordLength k))
    linarith
  -- lower bound: a chain from `x` to `k • x` bounds the word length of `k`
  have hlow : ∀ k : G, (Q.wordLength k : ℝ) ≤ L₀ * (dist (k • x) x + (C + 1)) := fun k ↦ by
    obtain ⟨n, c, hn, hc0, hcn, hc⟩ := hX (k • x)
    have h1 : (Q.wordLength k : ℝ) ≤ n + 1 := by
      exact_mod_cast (Q.wordLength_le_mul_add_one_of_chain (M := 1) hR hr hc0
        (fun i hi ↦ (hc i hi).trans (le_max_left r 0)) hcn
        fun s hs ↦ by
          simpa only [hQ, Group.Generators.ofSet_val] using
            Q.wordLength_val_le_one ⟨s, hs⟩).trans_eq (one_mul _)
    rw [dist_comm] at hn
    have h2 := mul_le_mul_of_nonneg_right hLL₀ (dist_nonneg (x := k • x) (y := x))
    have h3 : C + 1 ≤ L₀ * (C + 1) := le_mul_of_one_le_left (by linarith) hL₀1
    rw [mul_add]
    linarith
  refine ⟨L₀, C + 1, Metric.CoarseLipschitzWith.quasiIsometricEmbeddingWith
    ⟨hL₀1, by linarith, fun a b ↦ ?_⟩ fun a b ↦ ?_⟩
  · rw [dist_smul_smul_eq_dist_inv_mul_smul, Group.Generators.dist_eq_wordLength]
    exact hup _
  · rw [dist_smul_smul_eq_dist_inv_mul_smul, Group.Generators.dist_eq_wordLength]
    exact hlow _

/-- **Svarc–Milnor lemma.** Let `G` act isometrically, metrically properly and coboundedly on `X`,
and let any `y` be reached from `x` by a chain of at most `L * dist x y + C` steps of length at
most `r`. Then for every finite generating family `P` of `G`, the orbit map `g ↦ g • x` is a
quasi-isometry from `G` with the word metric of `P` to `X`. -/
@[to_additive /-- **Svarc–Milnor lemma.** Let the additive group `G` act isometrically, metrically
properly and coboundedly on `X`, and let any `y` be reached from `x` by a chain of at most
`L * dist x y + C` steps of length at most `r`. Then for every finite generating family `P` of `G`,
the orbit map `g ↦ g +ᵥ x` is a quasi-isometry from `G` with the word metric of `P` to `X`. -/]
theorem IsMetricallyProperAction.exists_quasiIsometryWith_smul [IsIsometricSMul G X]
    (hp : IsMetricallyProperAction G X) (hc : IsCoboundedAction G X) {x : X} {r L C : ℝ}
    (hX : ∀ y : X, ∃ (n : ℕ) (c : ℕ → X), (n : ℝ) ≤ L * dist x y + C ∧ c 0 = x ∧ c n = y ∧
      ∀ i < n, dist (c i) (c (i + 1)) ≤ r)
    {ι : Type*} [Finite ι] (P : Group.Generators G ι) :
    ∃ L' C' : ℝ, Metric.QuasiIsometryWith L' C'
      (fun g : P.WithWordMetric ↦ P.toWithWordMetric.symm g • x) := by
  -- a finite generating family `Q` for which the orbit map is a quasi-isometric embedding
  obtain ⟨R, hR, hS, hfin⟩ := exists_finite_closure_setOf_dist_smul_le_eq_top hp hc fun y ↦
    (hX y).imp fun _ ⟨c, _, h⟩ ↦ ⟨c, h⟩
  have := hfin.to_subtype
  obtain ⟨_, _, hf⟩ := exists_quasiIsometricEmbeddingWith_smul_ofSet hR hX hS
  set Q := Group.Generators.ofSet hS
  -- the orbit map is coarsely surjective, and the word metrics of `P` and `Q` are quasi-isometric
  have hfQ := hf.quasiIsometryWith (dist_nonneg.trans (hR x).choose_spec) fun y ↦
    let ⟨g, hg⟩ := hR y
    ⟨Q.toWithWordMetric g, by simpa using hg⟩
  have hE := P.quasiIsometryWith_toWithWordMetric_symm_trans_toWithWordMetric Q
  have heq : (fun g : P.WithWordMetric ↦ P.toWithWordMetric.symm g • x) =
      (fun w : Q.WithWordMetric ↦ Q.toWithWordMetric.symm w • x) ∘
        (P.toWithWordMetric.symm.trans Q.toWithWordMetric) := by
    funext w
    simp
  exact ⟨_, _, heq ▸ hfQ.comp hE⟩

/-- **Svarc–Milnor lemma** for geodesic spaces: for a group acting isometrically, metrically
properly and coboundedly on a geodesic space, every orbit map is a quasi-isometry from the group
with the word metric of any finite generating family. -/
@[to_additive /-- **Svarc–Milnor lemma** for geodesic spaces: for an additive group acting
isometrically, metrically properly and coboundedly on a geodesic space, every orbit map is a
quasi-isometry from the group with the word metric of any finite generating family. -/]
theorem IsMetricallyProperAction.exists_quasiIsometryWith_smul_of_isGeodesicSpace
    [IsIsometricSMul G X] [IsGeodesicSpace X] (hp : IsMetricallyProperAction G X)
    (hc : IsCoboundedAction G X) (x : X) {ι : Type*} [Finite ι] (P : Group.Generators G ι) :
    ∃ L' C' : ℝ, Metric.QuasiIsometryWith L' C'
      (fun g : P.WithWordMetric ↦ P.toWithWordMetric.symm g • x) :=
  hp.exists_quasiIsometryWith_smul hc (r := 1) (L := 1) (C := 1) (fun y ↦
    (IsGeodesicSpace.exists_chain_dist_le_one x y).imp fun _ ⟨c, hn, h⟩ ↦
      ⟨c, by rwa [one_mul], h⟩) P

end TauCeti
