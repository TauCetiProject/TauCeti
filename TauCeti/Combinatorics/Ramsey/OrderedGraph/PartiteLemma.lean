/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.HalesJewett
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# The partite lemma

A *partite graph* is a graph `B` on a vertex set `W` together with a map `π : W → P` to a set of
levels. Edges inside a level are allowed. A graph `A` on the set `P` itself is *transversal*: it
has one vertex on each level. The copies of `A` in `B` are the induced embeddings `e : A ↪g B`
with `π (e p) = p` for every level `p`, and the copies of `B` in a second partite graph `C`, `ρ`
are the induced embeddings `f : B ↪g C` with `ρ (f w) = π w`.

The *partite lemma* of Nešetřil and Rödl (`SimpleGraph.exists_partite_forall_comp_eq`) says that
for finitely many colours there is a finite partite graph `C` such that every colouring of the
copies of `A` in `C` is constant on the copies of `A` inside some copy of `B`. It is the
amalgamation step of the partite construction, which proves that finite ordered graphs, and finite
ordered graphs without a clique of a given size, are Ramsey classes.

The graph `C` is a power of `B`: a vertex on level `p` is a tuple of vertices of `B` on level `p`.
Two tuples on levels `p`, `q` are adjacent when all their coordinates are adjacent, if `A` joins
`p` to `q`, and when some coordinates are adjacent, if it does not. Tuples of copies of `A` are
then copies of `A` in the power, combinatorial lines of such tuples are the copies of `A` inside a
copy of `B`, and the Hales–Jewett theorem gives the monochromatic line.

If `B` has edges only over edges of `A`, then so does `C`, and `C` has no larger cliques than `B`.
This is the form that the construction needs for graphs without large cliques.

Partite graphs are often described by a linear quasi-order, whose classes are the levels, and
copies by the condition that they preserve and reflect it. For a finite linearly ordered set of
levels, all of them occupied, `Function.Surjective.forall_le_iff_le_iff_forall_eq` shows that
these are the maps that preserve the level.

## References

* J. Nešetřil and V. Rödl, *Partitions of finite relational and set systems*, Journal of
  Combinatorial Theory, Series A 22 (1977), 289–312.
* M. Bodirsky, *Ramsey classes: examples and constructions*, Surveys in Combinatorics 2015, LMS
  Lecture Note Series 424, Definitions 4.2 and 4.6, Lemmas 4.3 and 4.9.
-/

public section

open Combinatorics

/-- Let `π` and `ρ` be level maps to the same finite linear order `P`, with `π` surjective. A map
`f` preserves and reflects the quasi-orders by level if and only if it preserves the level. -/
theorem Function.Surjective.forall_le_iff_le_iff_forall_eq {P W U : Type*} [LinearOrder P]
    [Finite P] {π : W → P} (hπ : Function.Surjective π) {ρ : U → P} {f : W → U} :
    (∀ v w, ρ (f v) ≤ ρ (f w) ↔ π v ≤ π w) ↔ ∀ w, ρ (f w) = π w := by
  refine ⟨fun h w ↦ ?_, fun h v w ↦ by rw [h, h]⟩
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  have hmono : StrictMono (ρ ∘ f ∘ s) :=
    strictMono_of_le_iff_le fun p q ↦ by simpa [hs p, hs q] using (h (s p) (s q)).symm
  have hw : ρ (f w) = ρ (f (s (π w))) :=
    le_antisymm ((h _ _).2 (hs _).ge) ((h _ _).2 (hs _).le)
  rw [hw]
  exact congrFun hmono.eq_id (π w)

namespace SimpleGraph

universe u v w

variable {P : Type u} {W : Type v} {A : SimpleGraph P} {B : SimpleGraph W} {π : W → P}

section Power

variable {ι : Type*}

variable (A B π ι) in
/-- The power of the partite graph `B` over the transversal graph `A`. The vertices on level `p`
are the tuples of vertices of `B` on level `p`; over an edge of `A` adjacency holds in every
coordinate, elsewhere in some coordinate. -/
private def partitePower : SimpleGraph {u : P × (ι → W) // ∀ i, π (u.2 i) = u.1} where
  Adj u v := (A.Adj u.val.1 v.val.1 → ∀ i, B.Adj (u.val.2 i) (v.val.2 i)) ∧
    (¬A.Adj u.val.1 v.val.1 → ∃ i, B.Adj (u.val.2 i) (v.val.2 i))
  symm := ⟨fun u v h ↦ by simpa only [A.adj_comm, B.adj_comm] using h⟩
  loopless := ⟨fun u h ↦ by simpa using h.2 A.irrefl⟩

/-- The vertex on level `p` of a tuple of transversal copies of `A` in `B`. -/
private def tuplePoint (x : ι → {e : A ↪g B // ∀ p, π (e p) = p}) (p : P) :
    {u : P × (ι → W) // ∀ i, π (u.2 i) = u.1} :=
  ⟨(p, fun i ↦ (x i).val p), fun i ↦ (x i).prop p⟩

private theorem partitePower_adj_tuplePoint [Nonempty ι]
    (x : ι → {e : A ↪g B // ∀ p, π (e p) = p}) (p q : P) :
    (partitePower A B π ι).Adj (tuplePoint x p) (tuplePoint x q) ↔ A.Adj p q := by
  by_cases h : A.Adj p q <;> simp [partitePower, tuplePoint, h]

/-- A tuple of transversal copies of `A` in `B`, as a copy of `A` in the power. -/
private def tupleEmbedding [Nonempty ι] (x : ι → {e : A ↪g B // ∀ p, π (e p) = p}) :
    A ↪g partitePower A B π ι :=
  ⟨⟨tuplePoint x, fun _ _ h ↦ congrArg (fun u ↦ u.val.1) h⟩, partitePower_adj_tuplePoint x _ _⟩

private theorem tupleEmbedding_apply [Nonempty ι] (x : ι → {e : A ↪g B // ∀ p, π (e p) = p})
    (p : P) : tupleEmbedding x p = tuplePoint x p := rfl

/-- The vertex of the power that a combinatorial line of tuples of copies of `A` assigns to a
vertex `w` of `B`. At a moving coordinate its entry is `w`, at a fixed coordinate it is the
vertex of the fixed copy on the level of `w`. -/
private def linePoint (l : Line {e : A ↪g B // ∀ p, π (e p) = p} ι) (w : W) :
    {u : P × (ι → W) // ∀ i, π (u.2 i) = u.1} :=
  ⟨(π w, fun i ↦ (l.idxFun i).elim w fun e ↦ e.val (π w)), fun i ↦ by
    cases h : l.idxFun i with
    | none => simp [h]
    | some e => simpa [h] using e.prop (π w)⟩

private theorem linePoint_injective (l : Line {e : A ↪g B // ∀ p, π (e p) = p} ι) :
    Function.Injective (linePoint l) := by
  intro v w h
  obtain ⟨i, hi⟩ := l.proper
  simpa [linePoint, hi] using congrArg (fun u ↦ u.val.2 i) h

/-- At a moving coordinate a line sees the adjacency of `B`, at a fixed one that of `A` on the
levels. The definition of the power picks out the former. -/
private theorem partitePower_adj_linePoint (l : Line {e : A ↪g B // ∀ p, π (e p) = p} ι)
    (v w : W) : (partitePower A B π ι).Adj (linePoint l v) (linePoint l w) ↔ B.Adj v w := by
  obtain ⟨i₀, hi₀⟩ := l.proper
  constructor
  · rintro ⟨hall, hex⟩
    by_cases h : A.Adj (π v) (π w)
    · simpa [linePoint, hi₀] using hall h i₀
    · obtain ⟨i, hi⟩ := hex h
      cases hl : l.idxFun i with
      | none => simpa [linePoint, hl] using hi
      | some e => exact absurd (by simpa [linePoint, hl] using hi) h
  · refine fun hvw ↦ ⟨fun h i ↦ ?_, fun _ ↦ ⟨i₀, by simpa [linePoint, hi₀] using hvw⟩⟩
    cases hl : l.idxFun i with
    | none => simpa [linePoint, hl] using hvw
    | some e => simpa [linePoint, hl] using h

/-- A combinatorial line of tuples of transversal copies of `A`, as a copy of `B` in the
power. -/
private def lineEmbedding (l : Line {e : A ↪g B // ∀ p, π (e p) = p} ι) :
    B ↪g partitePower A B π ι :=
  ⟨⟨linePoint l, linePoint_injective l⟩, partitePower_adj_linePoint l _ _⟩

private theorem lineEmbedding_apply (l : Line {e : A ↪g B // ∀ p, π (e p) = p} ι) (w : W) :
    lineEmbedding l w = linePoint l w := rfl

/-- A copy of `A` inside the copy of `B` given by a line is a point of the line. -/
private theorem lineEmbedding_comp [Nonempty ι]
    (l : Line {e : A ↪g B // ∀ p, π (e p) = p} ι) (e : {e : A ↪g B // ∀ p, π (e p) = p}) :
    (lineEmbedding l).comp e.val = tupleEmbedding (l e) := by
  ext p : 1
  rw [Embedding.coe_comp, Function.comp_apply, lineEmbedding_apply, tupleEmbedding_apply]
  refine Subtype.ext (Prod.ext (e.prop p) (funext fun i ↦ ?_))
  cases h : l.idxFun i <;> simp [linePoint, tuplePoint, h, e.prop p]

/-- If `B` has edges only over edges of `A`, then so does the power. -/
private theorem partitePower_le_comap (h : B ≤ A.comap π) :
    partitePower A B π ι ≤ A.comap fun u ↦ u.val.1 := by
  intro u v huv
  by_contra hA
  obtain ⟨i, hi⟩ := huv.2 hA
  exact hA (by simpa only [comap_adj, u.prop i, v.prop i] using h hi)

/-- If `B` has edges only over edges of `A`, then every coordinate is a homomorphism from the
power to `B`, so the power has no larger cliques than `B`. -/
private theorem cliqueFree_partitePower [Nonempty ι] (h : B ≤ A.comap π) {n : ℕ}
    (hB : B.CliqueFree n) : (partitePower A B π ι).CliqueFree n := by
  let i := Classical.arbitrary ι
  exact hB.of_hom (G := partitePower A B π ι)
    ⟨fun u ↦ u.val.2 i, fun {u v} huv ↦ huv.1 (partitePower_le_comap h huv) i⟩

end Power

/-- **The partite lemma** of Nešetřil and Rödl. Let `B` be a finite graph with a level map
`π : W → P`, let `A` be a graph with the levels as its vertices, and let `κ` be a finite set of
colours. There are a finite graph `C` and a level map `ρ` such that, for every colouring of the
copies of `A` in `C`, some copy of `B` in `C` which preserves levels has all the copies of `A`
inside it with one vertex on each level, the vertex `p` on level `p`, of the same colour. If there
is a colour and `B` meets every level, then so does `C`, because `ρ (f w) = π w`.

If moreover `B` has edges only over edges of `A`, then `C` can be chosen with the same property,
and without `n`-cliques for every `n` for which `B` has none. -/
theorem exists_partite_forall_comp_eq [Finite W] (A : SimpleGraph P) (B : SimpleGraph W)
    (π : W → P) (κ : Type w) [Finite κ] :
    ∃ (m : ℕ) (C : SimpleGraph (Fin m)) (ρ : Fin m → P),
      (B ≤ A.comap π → C ≤ A.comap ρ ∧ ∀ n, B.CliqueFree n → C.CliqueFree n) ∧
      ∀ χ : (A ↪g C) → κ, ∃ f : B ↪g C, (∀ w, ρ (f w) = π w) ∧
        ∀ e₁ e₂ : A ↪g B, (∀ p, π (e₁ p) = p) → (∀ p, π (e₂ p) = p) →
          χ (f.comp e₁) = χ (f.comp e₂) := by
  let α := {e : A ↪g B // ∀ p, π (e p) = p}
  by_cases h : Nonempty α ∧ Nonempty κ
  · obtain ⟨⟨e₀⟩, ⟨k₀⟩⟩ := h
    have : Finite P := .of_injective _ e₀.val.injective
    have : Finite (A ↪g B) := .of_injective _ DFunLike.coe_injective
    obtain ⟨ι, _, hι⟩ := Line.exists_mono_in_high_dimension α κ
    have : Nonempty ι := let ⟨l, _⟩ := hι fun _ ↦ k₀; l.proper.nonempty
    have := Fintype.ofFinite {u : P × (ι → W) // ∀ i, π (u.2 i) = u.1}
    let e := (partitePower A B π ι).overFinIso rfl
    refine ⟨_, (partitePower A B π ι).overFin rfl, fun x ↦ (e.symm x).val.1,
      fun h ↦ ⟨fun x y hxy ↦ ?_, fun n hn ↦ ?_⟩, fun χ ↦ ?_⟩
    · exact partitePower_le_comap h (e.symm.map_adj_iff.2 hxy)
    · exact (cliqueFree_partitePower h hn).comap e.isContained'
    · obtain ⟨l, k, hl⟩ := hι fun x ↦ χ (e.toEmbedding.comp (tupleEmbedding x))
      refine ⟨e.toEmbedding.comp (lineEmbedding l), fun w ↦ ?_, fun e₁ e₂ h₁ h₂ ↦ ?_⟩
      · simp [lineEmbedding_apply, linePoint]
      · have key (e' : α) : χ ((e.toEmbedding.comp (lineEmbedding l)).comp e'.val) = k :=
          (congrArg (fun g ↦ χ (e.toEmbedding.comp g)) (lineEmbedding_comp l e')).trans (hl e')
        exact (key ⟨e₁, h₁⟩).trans (key ⟨e₂, h₂⟩).symm
  · have := Fintype.ofFinite W
    let e := B.overFinIso rfl
    refine ⟨_, B.overFin rfl, π ∘ e.symm, fun h ↦ ⟨fun x y hxy ↦ ?_, fun n hn ↦ ?_⟩,
      fun χ ↦ ⟨e.toEmbedding, fun w ↦ by simp, fun e₁ _ h₁ ↦ absurd
        ⟨⟨e₁, h₁⟩, ⟨χ (e.toEmbedding.comp e₁)⟩⟩ h⟩⟩
    · exact h (e.symm.map_adj_iff.2 hxy)
    · exact hn.comap e.isContained'

end SimpleGraph
