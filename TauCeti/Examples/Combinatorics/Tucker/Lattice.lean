/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Combinatorics.Tucker.Flag
public import Mathlib.Data.Fin.VecNotation
import TauCeti.Combinatorics.Tucker.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-!
# Tucker's lemma on the lattice segment and on the lattice diamond

Small cases of Tucker's lemma on the lattice cross-polytope, `TauCeti.lattice_tucker`.

For `n = 1` it is the discrete intermediate value theorem. For `n = 2` and radius `2` this file
lists the sixteen triangles of the centrally symmetric triangulation of the diamond
`|x₀| + |x₁| ≤ 2`, and the flag of hemispheres on it: the vertex `(2, 0)`, and the upper half of the
boundary. The triangulation is the Freudenthal (Kuhn) triangulation copied into each closed
quadrant, as in the proof of `TauCeti.lattice_tucker`. The flag satisfies the hypotheses of
`TauCeti.flag_tucker`, so a labelling as in Tucker's lemma has opposite labels at two vertices of
one triangle.

## Main definitions

* `DiamondAdj x y`: for points of the diamond, `x` and `y` are equal or joined by an edge of the
  triangulation.
* `diamondTriangles`: the sixteen triangles.
* `diamondFlag`: the facets of the hemispheres of the flag.

## Main results

* `mem_faces_diamondTriangles_iff`: the faces of the sixteen triangles are the sets of pairwise
  adjacent points of the diamond.
* `mem_faces_diamondPath_iff`: those on the upper half of the boundary are the faces of a path of
  four edges from `(2, 0)` to `(-2, 0)`.
* `mem_faces_diamondFlag_zero_iff`: those in the smallest hemisphere are the faces of the vertex
  `(2, 0)`.
* `flagHypothesis_diamondFlag`: the flag satisfies the hypotheses of `TauCeti.flag_tucker` that do
  not concern the labelling.
* `exists_mem_diamondTriangles_opposite_labels`: Tucker's lemma on the diamond.

## References

* J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24 (2004),
  163–170: Lemma 2.1.
* T. Prescott and F. E. Su, *A constructive proof of Ky Fan's generalization of Tucker's lemma*,
  J. Combin. Theory Ser. A 111 (2005), 257–265, arXiv:math/0310444: the flag of hemispheres
  (p. 2) and Theorem 2 (p. 6).
* H. Freudenthal, *Simplizialzerlegungen von beschränkter Flachheit*, Ann. of Math. 43 (1942),
  580–582, and H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4
  (1960), 518–524: the triangulation used on each quadrant.
-/

public section

open Finset

namespace TauCeti.Examples.Tucker

/-! ### The segment -/

/-- **The discrete intermediate value theorem**, from Tucker's lemma for `n = 1`: if the integers in
`[-m, m]` are labelled by `±1`, with opposite labels at `-m` and `m`, then two consecutive ones have
opposite labels. -/
example (m : ℕ) (lab : ℤ → ℤ)
    (hlab : ∀ k : ℤ, |k| ≤ m → lab k = 1 ∨ lab k = -1) (hanti : lab (-m) = -lab m) :
    ∃ k, -(m : ℤ) ≤ k ∧ k < m ∧ lab (k + 1) = -lab k := by
  obtain ⟨x, y, hx, hy, hxy, h⟩ := lattice_tucker (n := 1) m (fun x => lab (x 0))
    (fun x hx => by
      rcases hlab (x 0) (by simpa using hx) with h | h <;> rw [h] <;> decide)
    (fun x hx => by
      have hx' : |x 0| = m := by simpa using hx
      rcases (abs_eq (Int.natCast_nonneg m)).1 hx' with h | h
      · simp [h, hanti]
      · simp [h, hanti])
  simp only [univ_unique, Fin.default_eq_zero, sum_singleton] at hx hy h
  have hxy0 := abs_le.1 (hxy 0)
  have hx0 := abs_le.1 hx
  have hy0 := abs_le.1 hy
  have hlx := hlab _ hx
  rcases lt_trichotomy (x 0) (y 0) with hlt | heq | hlt
  · exact ⟨x 0, by omega, by omega, by rw [show x 0 + 1 = y 0 by omega]; omega⟩
  · rw [← heq] at h
    omega
  · exact ⟨y 0, by omega, by omega, by rw [show y 0 + 1 = x 0 by omega, h]⟩

/-! ### The triangulation of the diamond -/

/-- The partial sums `|x₀|` and `|x₀| + |x₁|` of `y` are those of `x`, or larger by one. -/
def DiamondStep (x y : Fin 2 → ℤ) : Prop :=
  (|x 0| ≤ |y 0| ∧ |y 0| ≤ |x 0| + 1) ∧ |x 0| + |x 1| ≤ |y 0| + |y 1| ∧
    |y 0| + |y 1| ≤ |x 0| + |x 1| + 1

/-- The inequalities between partial sums defining `DiamondStep`. -/
theorem diamondStep_iff {x y : Fin 2 → ℤ} : DiamondStep x y ↔
    (|x 0| ≤ |y 0| ∧ |y 0| ≤ |x 0| + 1) ∧ |x 0| + |x 1| ≤ |y 0| + |y 1| ∧
      |y 0| + |y 1| ≤ |x 0| + |x 1| + 1 := (Iff.rfl)

instance : DecidableRel DiamondStep := fun _ _ => decidable_of_iff' _ diamondStep_iff

/-- Two points lie in a common closed quadrant, and the partial sums of one are those of the other
or larger by one. For points of the diamond `|x₀| + |x₁| ≤ 2` this says that they are equal or
joined by an edge of the triangulation. -/
def DiamondAdj (x y : Fin 2 → ℤ) : Prop :=
  (∀ i, 0 ≤ x i * y i) ∧ (DiamondStep x y ∨ DiamondStep y x)

/-- Adjacent points lie in a common closed quadrant, and one is a step from the other. -/
theorem diamondAdj_iff {x y : Fin 2 → ℤ} : DiamondAdj x y ↔
    (∀ i, 0 ≤ x i * y i) ∧ (DiamondStep x y ∨ DiamondStep y x) := (Iff.rfl)

instance : DecidableRel DiamondAdj := fun _ _ => decidable_of_iff' _ diamondAdj_iff

/-- Every point is adjacent to itself. -/
@[refl] theorem DiamondAdj.refl (x : Fin 2 → ℤ) : DiamondAdj x x :=
  diamondAdj_iff.2 ⟨fun i => mul_self_nonneg (x i), .inl (diamondStep_iff.2 (by omega))⟩

/-- Adjacency is symmetric. -/
@[symm] theorem DiamondAdj.symm {x y : Fin 2 → ℤ} (h : DiamondAdj x y) : DiamondAdj y x :=
  diamondAdj_iff.2 ⟨fun i => mul_comm (x i) (y i) ▸ (diamondAdj_iff.1 h).1 i,
    (diamondAdj_iff.1 h).2.symm⟩

/-- The sixteen triangles of the diamond `|x₀| + |x₁| ≤ 2`, four in each closed quadrant
`0 ≤ a * x₀`, `0 ≤ b * x₁` with `a, b = ±1`. -/
@[expose] def diamondTriangles : Finset (Finset (Fin 2 → ℤ)) :=
  (({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ)).biUnion fun (a, b) =>
    {{![0, 0], ![a, 0], ![0, b]}, {![a, 0], ![0, b], ![a, b]}, {![a, 0], ![a, b], ![2 * a, 0]},
      {![0, b], ![a, b], ![0, 2 * b]}}

/-- There are `2² · 2² = 16` triangles. -/
@[simp] theorem card_diamondTriangles : #diamondTriangles = 16 := by decide +kernel

/-- The sixteen triangles are the faces with three vertices. -/
theorem mem_diamondTriangles_iff {s : Finset (Fin 2 → ℤ)} :
    s ∈ diamondTriangles ↔ s ∈ faces diamondTriangles ∧ #s = 3 :=
  mem_iff_mem_faces_and_card_eq (by decide +kernel)

/-- The points of the diamond. -/
private def diamondPoints : Finset (Fin 2 → ℤ) := diamondTriangles.biUnion id

private lemma mem_diamondPoints {x : Fin 2 → ℤ} (hx : |x 0| + |x 1| ≤ 2) : x ∈ diamondPoints := by
  have h0 := abs_le.1 (show |x 0| ≤ 2 by have := abs_nonneg (x 1); omega)
  have h1 := abs_le.1 (show |x 1| ≤ 2 by have := abs_nonneg (x 0); omega)
  have key : ∀ a ∈ Icc (-2 : ℤ) 2, ∀ b ∈ Icc (-2 : ℤ) 2, |a| + |b| ≤ 2 →
      ![a, b] ∈ diamondPoints := by decide +kernel
  have := key (x 0) (mem_Icc.2 h0) (x 1) (mem_Icc.2 h1) hx
  rwa [show ![x 0, x 1] = x from funext fun i => by fin_cases i <;> rfl] at this

/-- Two adjacent points lie in a triangle, three different ones form a triangle, and a point
adjacent to all vertices of a triangle is one of them. -/
private lemma diamond_cliques :
    (∀ a ∈ diamondPoints, ∀ b ∈ diamondPoints, DiamondAdj a b →
      (∃ t ∈ diamondTriangles, a ∈ t ∧ b ∈ t) ∧ ∀ c ∈ diamondPoints, DiamondAdj a c →
        DiamondAdj b c → a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ diamondTriangles) ∧
      ∀ t ∈ diamondTriangles, ∀ d ∈ diamondPoints, (∀ x ∈ t, DiamondAdj x d) → d ∈ t := by
  decide +kernel

/-- The faces of the sixteen triangles are the sets of pairwise adjacent points of the diamond. -/
theorem mem_faces_diamondTriangles_iff {s : Finset (Fin 2 → ℤ)} :
    s ∈ faces diamondTriangles ↔
      (∀ x ∈ s, |x 0| + |x 1| ≤ 2) ∧ ∀ x ∈ s, ∀ y ∈ s, DiamondAdj x y := by
  constructor
  · rw [mem_faces]
    rintro ⟨t, ht, hst⟩
    have key : ∀ t ∈ diamondTriangles, (∀ x ∈ t, |x 0| + |x 1| ≤ 2) ∧
        ∀ x ∈ t, ∀ y ∈ t, DiamondAdj x y := by decide +kernel
    exact ⟨fun x hx => (key t ht).1 x (hst hx),
      fun x hx y hy => (key t ht).2 x (hst hx) y (hst hy)⟩
  · rintro ⟨hs, hadj⟩
    have hmem (x) (hx : x ∈ s) : x ∈ diamondPoints := mem_diamondPoints (hs x hx)
    obtain ⟨hpair, hmax⟩ := diamond_cliques
    rw [mem_faces]
    by_cases h3 : ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := h3
      have ht := (hpair a (hmem a ha) b (hmem b hb) (hadj a ha b hb)).2 c (hmem c hc)
        (hadj a ha c hc) (hadj b hb c hc) hab hac hbc
      refine ⟨_, ht, fun d hd => hmax _ ht d (hmem d hd) ?_⟩
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨hadj a ha d hd, hadj b hb d hd, hadj c hc d hd⟩
    · push Not at h3
      rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨{![0, 0], ![1, 0], ![0, 1]}, by decide +kernel, empty_subset _⟩
      · obtain ⟨b, hb, hsab⟩ : ∃ b ∈ s, ∀ c ∈ s, c = a ∨ c = b := by
          by_cases h2 : ∃ b ∈ s, a ≠ b
          · obtain ⟨b, hb, hab⟩ := h2
            exact ⟨b, hb, fun c hc => or_iff_not_imp_left.2 fun hca =>
              (h3 a ha b hb c hc hab (Ne.symm hca)).symm⟩
          · push Not at h2
            exact ⟨a, ha, fun c hc => .inl (h2 c hc).symm⟩
        obtain ⟨t, ht, hat, hbt⟩ := (hpair a (hmem a ha) b (hmem b hb) (hadj a ha b hb)).1
        exact ⟨t, ht, fun c hc => by rcases hsab c hc with rfl | rfl <;> assumption⟩

/-! ### The flag of hemispheres -/

/-- The path `(2, 0), (1, 1), (0, 2), (-1, 1), (-2, 0)`, as its set of edges. -/
@[expose] def diamondPath : Finset (Finset (Fin 2 → ℤ)) :=
  {{![2, 0], ![1, 1]}, {![1, 1], ![0, 2]}, {![0, 2], ![-1, 1]}, {![-1, 1], ![-2, 0]}}

/-- The four edges of the path are its faces with two vertices. -/
theorem mem_diamondPath_iff {s : Finset (Fin 2 → ℤ)} :
    s ∈ diamondPath ↔ s ∈ faces diamondPath ∧ #s = 2 :=
  mem_iff_mem_faces_and_card_eq (by decide +kernel)

/-- The simplices of the triangulation on the upper half `|x₀| + |x₁| = 2`, `0 ≤ x₁` of the boundary
are the faces of the path `(2, 0), (1, 1), (0, 2), (-1, 1), (-2, 0)`. -/
theorem mem_faces_diamondPath_iff {s : Finset (Fin 2 → ℤ)} :
    s ∈ faces diamondPath ↔
      s ∈ faces diamondTriangles ∧ ∀ x ∈ s, |x 0| + |x 1| = 2 ∧ 0 ≤ x 1 := by
  have h₁ : ∀ s ∈ faces diamondPath, s ∈ faces diamondTriangles ∧
      ∀ x ∈ s, |x 0| + |x 1| = 2 ∧ 0 ≤ x 1 := by decide +kernel
  have h₂ : ∀ s ∈ faces diamondTriangles, (∀ x ∈ s, |x 0| + |x 1| = 2 ∧ 0 ≤ x 1) →
      s ∈ faces diamondPath := by decide +kernel
  exact ⟨h₁ s, fun h => h₂ s h.1 h.2⟩

/-- The facets of the three hemispheres of the flag: the vertex `(2, 0)`, the edges of the path, and
the sixteen triangles. -/
@[expose] def diamondFlag : ℕ → Finset (Finset (Fin 2 → ℤ))
  | 0 => {{![2, 0]}}
  | 1 => diamondPath
  | _ => diamondTriangles

/-- The smallest hemisphere is the vertex `(2, 0)`. -/
@[simp] theorem diamondFlag_zero : diamondFlag 0 = {{![2, 0]}} := rfl

/-- The middle hemisphere is the path on the upper half of the boundary. -/
@[simp] theorem diamondFlag_one : diamondFlag 1 = diamondPath := rfl

/-- The largest hemisphere, the term of index two, is the whole diamond, and so are the later terms
of the sequence. -/
@[simp] theorem diamondFlag_add_two (d : ℕ) : diamondFlag (d + 2) = diamondTriangles := rfl

/-- The simplices of the triangulation with `|x₀| + |x₁| = 2`, `x₁ = 0` and `0 ≤ x₀` at all vertices
are the faces of the vertex `(2, 0)`, the smallest hemisphere of the flag. -/
theorem mem_faces_diamondFlag_zero_iff {s : Finset (Fin 2 → ℤ)} :
    s ∈ faces (diamondFlag 0) ↔
      s ∈ faces diamondTriangles ∧ ∀ x ∈ s, |x 0| + |x 1| = 2 ∧ x 1 = 0 ∧ 0 ≤ x 0 := by
  have h₁ : ∀ s ∈ faces (diamondFlag 0), s ∈ faces diamondTriangles ∧
      ∀ x ∈ s, |x 0| + |x 1| = 2 ∧ x 1 = 0 ∧ 0 ≤ x 0 := by decide +kernel
  have h₂ : ∀ s ∈ faces diamondTriangles, (∀ x ∈ s, |x 0| + |x 1| = 2 ∧ x 1 = 0 ∧ 0 ≤ x 0) →
      s ∈ faces (diamondFlag 0) := by decide +kernel
  exact ⟨h₁ s, fun h => h₂ s h.1 h.2⟩

/-- The flag of hemispheres of the diamond satisfies the seven hypotheses of Tucker's lemma for a
flag of hemispheres that do not concern the labelling. -/
theorem flagHypothesis_diamondFlag (lab : (Fin 2 → ℤ) → ℤ) {i : Fin 10} (hi : i < 7) :
    FlagHypothesis (-·) 2 (fun d => faces (diamondFlag d)) lab i :=
  match i with
  | 0 => neg_neg
  | 1 => fun _ _ s hs v _ => mem_faces_of_subset hs (erase_subset v s)
  | 2 | 3 | 4 | 5 | 6 => by
    dsimp only [FlagHypothesis]
    decide +kernel
  | 7 | 8 | 9 => absurd hi (by decide)

/-- **Tucker's lemma on the diamond.** If the integer points with `|x₀| + |x₁| ≤ 2` are labelled by
`±1, ±2`, antipodally where `|x₀| + |x₁| = 2`, then one of the sixteen triangles has two vertices
with opposite labels. -/
theorem exists_mem_diamondTriangles_opposite_labels (lab : (Fin 2 → ℤ) → ℤ)
    (hlab : ∀ x, |x 0| + |x 1| ≤ 2 → lab x ≠ 0 ∧ |lab x| ≤ 2)
    (hanti : ∀ x, |x 0| + |x 1| = 2 → lab (-x) = -lab x) :
    ∃ t ∈ diamondTriangles, ∃ u ∈ t, ∃ w ∈ t, u ≠ w ∧ lab u = -lab w := by
  have hH : ∀ d < 2, ∀ s ∈ faces (diamondFlag d), ∀ x ∈ s, |x 0| + |x 1| = 2 := by decide +kernel
  have hlab' : ∀ s ∈ faces diamondTriangles, ∀ x ∈ s, lab x ≠ 0 ∧ |lab x| ≤ 2 :=
    fun s hs x hx => hlab x ((mem_faces_diamondTriangles_iff.1 hs).1 x hx)
  have hflag : ∀ i, FlagHypothesis (-·) 2 (fun d => faces (diamondFlag d)) lab i
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => flagHypothesis_diamondFlag lab (by decide)
    | 7 => fun s hs x hx => (hlab' s hs x hx).1
    | 8 => fun s hs x hx => (hlab' s hs x hx).2
    | 9 => fun d hd s hs x hx => hanti x (hH d hd s hs x hx)
  obtain ⟨s, hs, u, hu, w, hw, h⟩ := exists_opposite_labels_of_forall_flagHypothesis hflag
  obtain ⟨t, ht, hst⟩ := mem_faces.1 hs
  exact ⟨t, ht, u, hst hu, w, hst hw, h⟩

end TauCeti.Examples.Tucker
