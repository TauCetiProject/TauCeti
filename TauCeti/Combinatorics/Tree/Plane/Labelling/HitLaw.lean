/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Labelling.ConditionedLaw

/-!
# The fringe subtrees at the first hits of a level

Start a labelled plane tree at the label `i`, by adding `i` to all its labels. A vertex is a *first
hit* of the level `b` if it has the label `b` and all its strict ancestors have labels below `b`.
Labels change by at most `1` along an edge, so for `i ≤ b` the first vertex on a line of descent
with label at least `b` is a first hit. Two first hits are never comparable.

For a uniform labelled tree started at `i` and conditioned to have positive labels, the fringe
subtree at a first hit of `b` is, given its number of edges, a uniform labelled tree started at `b`
and conditioned to have positive labels. More generally, given the tree pruned at all first hits of
`b` and the numbers of edges of the fringe subtrees there, these subtrees are independent with such
laws. For a level `b` that grows with the size of the tree, this replaces the conditioning on
positive labels from a small starting label by a conditioning from a large one.

## Main definitions

* `TauCeti.LabelledTree.IsFirstHit i b x u`: the vertex `u` of `x`, started at `i`, is a first hit
  of `b`.
* `TauCeti.LabelledTree.firstHits i b x`: the finite set of the first hits of `b`.

## Main statements

* `TauCeti.LabelledTree.exists_isFirstHit_prefix`: a vertex with label at least `b` has an ancestor,
  or is itself, a first hit of `b`.
* `TauCeti.LabelledTree.firstHits_eq_of_agreeOff`: the first hits only depend on the tree pruned at
  them.
* `TauCeti.LabelledTree.positiveLaw_real_isFirstHit_hasFringe`: the law of the fringe subtree at a
  first hit.
* `TauCeti.LabelledTree.positiveLaw_real_agreeOff_firstHits_hasFringe`: the joint law of the fringe
  subtrees at all first hits.

## References

* J.-F. Le Gall, *A conditional limit theorem for tree-indexed random walk*, Stochastic Process.
  Appl. 116 (2006), 539–567, Corollary 5.2, for the joint law of the subtrees at the first
  hits, for trees with general offspring and spatial laws.
  https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/Invar.pdf
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.PlaneTree

namespace TauCeti.LabelledTree

variable {n i b : ℕ} {x x' : LabelledTree n} {u v : List ℕ}

/-- The vertex `u` of the labelled tree `x`, started at the label `i`, is a first hit of the level
`b`: its label is `b`, and the labels of its strict ancestors are below `b`. -/
def IsFirstHit (i b : ℕ) (x : LabelledTree n) (u : List ℕ) : Prop :=
  u ∈ x.val.1.vertices ∧ (i : ℤ) + x.val.2 u = b ∧
    ∀ v, v <+: u → v ≠ u → (i : ℤ) + x.val.2 v < b

/-- The defining formula of `TauCeti.LabelledTree.IsFirstHit`. -/
theorem isFirstHit_def : IsFirstHit i b x u ↔
    u ∈ x.val.1.vertices ∧ (i : ℤ) + x.val.2 u = b ∧
      ∀ v, v <+: u → v ≠ u → (i : ℤ) + x.val.2 v < b :=
  Iff.rfl

/-- First hits in terms of the ancestors `u.take j` of `u` at the depths `j < u.length`. -/
theorem isFirstHit_iff_take : IsFirstHit i b x u ↔
    u ∈ x.val.1.vertices ∧ (i : ℤ) + x.val.2 u = b ∧
      ∀ j < u.length, (i : ℤ) + x.val.2 (u.take j) < b := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h v hv hne ↦ ?_⟩
  · refine h _ (List.take_prefix j u) fun hju ↦ ?_
    have := congrArg List.length hju
    rw [List.length_take] at this
    omega
  · rw [List.prefix_iff_eq_take.1 hv]
    exact h _ (lt_of_le_of_ne hv.length_le fun hl ↦ hne (hv.eq_of_length hl))

/-- The root is a first hit of its own label, and of no other level. -/
@[simp] theorem isFirstHit_nil_iff : IsFirstHit i b x [] ↔ i = b := by
  simp [isFirstHit_iff_take, x.property.2.apply_nil]

namespace IsFirstHit

/-- A first hit is a vertex. -/
theorem mem_vertices (h : IsFirstHit i b x u) : u ∈ x.val.1.vertices := h.1

/-- The label of a first hit of `b` is `b`. -/
theorem add_apply_eq (h : IsFirstHit i b x u) : (i : ℤ) + x.val.2 u = b := h.2.1

/-- The labels of the strict ancestors of a first hit of `b` are below `b`. -/
theorem add_apply_lt (h : IsFirstHit i b x u) (hv : v <+: u) (hne : v ≠ u) :
    (i : ℤ) + x.val.2 v < b :=
  h.2.2 v hv hne

/-- A first hit does not strictly extend a first hit. -/
theorem eq_of_prefix (hu : IsFirstHit i b x u) (hv : IsFirstHit i b x v) (h : u <+: v) :
    u = v := by
  by_contra hne
  exact (hv.add_apply_lt h hne).ne hu.add_apply_eq

/-- Being a first hit only depends on the vertices and labels at the prefixes of the address. -/
theorem of_forall_prefix (h : IsFirstHit i b x u)
    (hx : ∀ v, v <+: u →
      (v ∈ x.val.1.vertices ↔ v ∈ x'.val.1.vertices) ∧ x.val.2 v = x'.val.2 v) :
    IsFirstHit i b x' u := by
  have hu := hx u (List.prefix_refl u)
  refine ⟨hu.1.1 h.mem_vertices, hu.2 ▸ h.add_apply_eq, fun v hv hne ↦ ?_⟩
  rw [← (hx v hv).2]
  exact h.add_apply_lt hv hne

/-- If two trees agree off the strict descendants of `u`, and `u` is a first hit in one of them,
then it is a first hit in the other. -/
theorem of_agreeOff (h : IsFirstHit i b x u) (hx : AgreeOff {u} x x') : IsFirstHit i b x' u :=
  h.of_forall_prefix fun v hv ↦
    agreeOff_def.1 hx v (by simpa using fun h' ↦ hv.eq_of_length_le h'.length_le)

end IsFirstHit

/-- **A level is not jumped over.** Let the tree be started at a label `i ≤ b`. If the vertex `v`
has a label at least `b`, then a first hit of `b` is `v` or an ancestor of `v`. An address `v` that
is not a vertex has the label `i`, and then the root is a first hit of `b = i`. -/
theorem exists_isFirstHit_prefix (hib : i ≤ b) (hbv : (b : ℤ) ≤ i + x.val.2 v) :
    ∃ u, u <+: v ∧ IsFirstHit i b x u := by
  classical
  by_cases hv : v ∈ x.val.1.vertices
  swap
  · rw [x.property.2.apply_eq_zero_of_notMem hv] at hbv
    exact ⟨[], List.nil_prefix, isFirstHit_nil_iff.2 (by omega)⟩
  -- The first ancestor of `v` with a label at least `b`.
  have hex : ∃ j, (b : ℤ) ≤ i + x.val.2 (v.take j) := ⟨v.length, by rwa [List.take_length]⟩
  have hmem := take_mem_vertices hv (Nat.find hex)
  refine ⟨v.take (Nat.find hex), List.take_prefix _ _, isFirstHit_iff_take.2 ⟨hmem, ?_, ?_⟩⟩
  · refine le_antisymm ?_ (Nat.find_spec hex)
    cases hj : Nat.find hex with
    | zero => simpa [x.property.2.apply_nil] using hib
    | succ j =>
      have hlt := Nat.find_min hex (m := j) (by omega)
      have hstep := x.property.2.abs_sub_dropLast_le_one (hj ▸ hmem)
      have hjv : j < v.length := by
        by_contra hle
        refine hlt ?_
        rw [List.take_of_length_le (by omega)]
        exact hbv
      rw [List.dropLast_take (by omega), Nat.add_sub_cancel, abs_le] at hstep
      omega
  · intro j hj
    rw [List.length_take] at hj
    have := Nat.find_min hex (m := j) (by omega)
    rw [List.take_take, min_eq_left (by omega)]
    omega

open Classical in
/-- The first hits of the level `b` in the labelled tree `x`, started at the label `i`. -/
noncomputable def firstHits (i b : ℕ) (x : LabelledTree n) : Finset (List ℕ) :=
  {u ∈ x.val.1.vertices.toFinset | IsFirstHit i b x u}

@[simp] theorem mem_firstHits : u ∈ firstHits i b x ↔ IsFirstHit i b x u := by
  simpa [firstHits] using IsFirstHit.mem_vertices

/-- Two different first hits are not comparable. -/
theorem isAntichain_firstHits (i b : ℕ) (x : LabelledTree n) :
    IsAntichain (· <+: ·) (firstHits i b x : Set (List ℕ)) := by
  intro u hu v hv hne h
  rw [Finset.mem_coe, mem_firstHits] at hu hv
  exact hne (hu.eq_of_prefix hv h)

/-- The first hits only depend on the tree pruned at them: if a tree agrees with `x` off the strict
descendants of the first hits of `x`, then it has the same first hits. -/
theorem firstHits_eq_of_agreeOff (h : AgreeOff (firstHits i b x : Set (List ℕ)) x x') :
    firstHits i b x' = firstHits i b x := by
  rw [agreeOff_def] at h
  -- The trees agree at the ancestors of `v`, unless `v` strictly extends a first hit of `x`.
  have hanc {v w : List ℕ} (hv : ∀ u, IsFirstHit i b x u → u <+: v → v = u) (hw : w <+: v) :=
    h w fun u hu huw ↦ by
      rw [Finset.mem_coe, mem_firstHits] at hu
      obtain rfl := hv u hu (huw.trans hw)
      exact hw.eq_of_length_le huw.length_le
  have hself {u : List ℕ} (hu : IsFirstHit i b x u) :
      ∀ u', IsFirstHit i b x u' → u' <+: u → u = u' :=
    fun u' hu' hle ↦ (hu'.eq_of_prefix hu hle).symm
  ext v
  rw [mem_firstHits, mem_firstHits]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hoff : ∀ u, IsFirstHit i b x u → u <+: v → v = u := by
      intro u hu huv
      by_contra hne
      have := hv.add_apply_lt huv (Ne.symm hne)
      rw [← (hanc (hself hu) (List.prefix_refl u)).2, hu.add_apply_eq] at this
      exact this.false
    exact hv.of_forall_prefix fun w hw ↦ ⟨(hanc hoff hw).1.symm, (hanc hoff hw).2.symm⟩
  · exact hv.of_forall_prefix fun w hw ↦ hanc (hself hv) hw

/-- **The fringe subtree at a first hit.** Take a uniform labelled tree with `n` edges started at
the label `i` and conditioned to have positive labels. Given that the address `u` is a first hit of
the level `b` with a fringe subtree with `m` edges, this subtree is a uniform labelled tree with `m`
edges started at `b` and conditioned to have positive labels. The statement is multiplied through by
the probability of the conditioning. -/
theorem positiveLaw_real_isFirstHit_hasFringe (n i b : ℕ) (u : List ℕ) {m : ℕ}
    (A : Set (LabelledTree m)) :
    (positiveLaw n i).real {x | IsFirstHit i b x u ∧ ∃ y ∈ A, x.HasFringe u y} =
      (positiveLaw n i).real {x | IsFirstHit i b x u ∧ ∃ y : LabelledTree m, x.HasFringe u y} *
        (positiveLaw m b).real A :=
  positiveLaw_real_exists_hasFringe (E := {x | IsFirstHit i b x u})
    (fun _ hx _ h ↦ IsFirstHit.of_agreeOff hx h) (fun _ hx ↦ IsFirstHit.add_apply_eq hx) A

/-- **The fringe subtrees at all first hits.** Take a uniform labelled tree `x` with `n` edges
started at the label `i` and conditioned to have positive labels. Given that `x` agrees with a tree
`x₀` off the strict descendants of the first hits of the level `b`, and given the numbers of edges
`m u` of the fringe subtrees at these first hits `u`, the fringe subtrees are independent, and that
at `u` is a uniform labelled tree with `m u` edges started at `b` and conditioned to have positive
labels. The statement is multiplied through by the probability of the conditioning. -/
theorem positiveLaw_real_agreeOff_firstHits_hasFringe (i b : ℕ) (x₀ : LabelledTree n)
    (m : List ℕ → ℕ) (A : ∀ u, Set (LabelledTree (m u))) :
    (positiveLaw n i).real {x | AgreeOff (firstHits i b x₀ : Set (List ℕ)) x₀ x ∧
        ∀ u ∈ firstHits i b x₀, ∃ y ∈ A u, x.HasFringe u y} =
      (positiveLaw n i).real {x | AgreeOff (firstHits i b x₀ : Set (List ℕ)) x₀ x ∧
          ∀ u ∈ firstHits i b x₀, ∃ y : LabelledTree (m u), x.HasFringe u y} *
        ∏ u ∈ firstHits i b x₀, (positiveLaw (m u) b).real (A u) := by
  refine positiveLaw_real_forall_exists_hasFringe
    (E := {x | AgreeOff (firstHits i b x₀ : Set (List ℕ)) x₀ x}) (b := fun _ ↦ b)
    (isAntichain_firstHits i b x₀) (fun u hu x hx x' h ↦ ?_) (fun u hu x hx ↦ ?_) m A
  · exact AgreeOff.trans hx (h.mono (by simpa using hu))
  · have hux : u ∈ firstHits i b x := (firstHits_eq_of_agreeOff hx).symm ▸ hu
    exact (mem_firstHits.1 hux).add_apply_eq

end TauCeti.LabelledTree
