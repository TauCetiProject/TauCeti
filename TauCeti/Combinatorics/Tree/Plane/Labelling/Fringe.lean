/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Labelling.Basic

/-!
# Fringe subtrees of labelled plane trees

Let `u` be a vertex of a labelled tree `x`. The descendants of `u`, including `u` itself, form the
*fringe subtree* of `x` at `u`. With the label of `u` subtracted from all its labels, it is again a
labelled tree. This file introduces the relation `x.HasFringe u y`, which says that `y` is this
labelled tree, and the operation `x.graft u y`, which replaces the fringe subtree at `u` by another
labelled tree `y` with as many edges, shifted to keep the label of `u`.

The relation `TauCeti.LabelledTree.AgreeOff U` says that two labelled trees have the same vertices
and labels off the strict descendants of the addresses in `U`. In these terms, replacing the fringe
subtree at `u` by `y` gives the only labelled tree that agrees with `x` off the strict descendants
of `u` and has the fringe subtree `y` at `u`. This is what makes the fringe subtrees of a uniform
labelled tree independent of the rest of the tree, given their sizes.

## Main definitions

* `TauCeti.LabelledTree.HasFringe x u y`: the fringe subtree of `x` at `u`, with labels relative to
  that of `u`, is `y`.
* `TauCeti.LabelledTree.AgreeOff U x x'`: the trees `x` and `x'` have the same vertices and labels
  off the strict descendants of the addresses in `U`.
* `TauCeti.LabelledTree.graft x u y h`: the labelled tree `x` with its fringe subtree at `u`
  replaced by `y`.

## Main statements

* `TauCeti.LabelledTree.exists_hasFringe`: there is a fringe subtree at every vertex.
* `TauCeti.LabelledTree.HasFringe.unique`: the fringe subtree at a vertex is unique.
* `TauCeti.LabelledTree.hasFringe_graft`, `TauCeti.LabelledTree.agreeOff_graft` and
  `TauCeti.LabelledTree.eq_graft`: the characterization of the replacement of a fringe subtree.
* `TauCeti.LabelledTree.HasFringe.of_agreeOff`: replacing the fringe subtree at an address does not
  change the fringe subtree at an incomparable address.

## References

* J.-F. Le Gall, *A conditional limit theorem for tree-indexed random walk*, Stochastic Process.
  Appl. 116 (2006), 539–567, §5, for the subtrees above the first hits of a level.
  https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/Invar.pdf
-/

public section

namespace TauCeti

open PlaneTree

namespace LabelledTree

variable {n m k : ℕ} {x x' x'' : LabelledTree n} {u v : List ℕ}

/-- Two labelled trees with the same vertices and the same labels at the vertices are equal. -/
theorem ext_of_vertices (hv : ∀ v, v ∈ x.val.1.vertices ↔ v ∈ x'.val.1.vertices)
    (hl : ∀ v ∈ x.val.1.vertices, x.val.2 v = x'.val.2 v) : x = x' := by
  refine Subtype.ext (Prod.ext (eq_of_forall_mem_vertices_iff hv) (funext fun v ↦ ?_))
  by_cases h : v ∈ x.val.1.vertices
  · exact hl v h
  · rw [x.property.2.apply_eq_zero_of_notMem h,
      x'.property.2.apply_eq_zero_of_notMem (mt (hv v).2 h)]

/-! ### Fringe subtrees -/

/-- The labelled tree `y` is the fringe subtree of `x` at `u`: the descendants of `u` in `x`,
including `u`, are the addresses `u ++ v` for the vertices `v` of `y`, and the label of `u ++ v` in
`x` is the label of `u` plus the label of `v` in `y`. -/
def HasFringe (x : LabelledTree n) (u : List ℕ) (y : LabelledTree m) : Prop :=
  x.val.1.fringe? u = some y.val.1 ∧
    ∀ v ∈ y.val.1.vertices, x.val.2 (u ++ v) = x.val.2 u + y.val.2 v

/-- The defining formula of `TauCeti.LabelledTree.HasFringe`. -/
theorem hasFringe_def {y : LabelledTree m} : x.HasFringe u y ↔
    x.val.1.fringe? u = some y.val.1 ∧
      ∀ v ∈ y.val.1.vertices, x.val.2 (u ++ v) = x.val.2 u + y.val.2 v :=
  Iff.rfl

/-- The fringe subtree at the root is the whole tree. -/
@[simp] theorem hasFringe_nil_iff {y : LabelledTree n} : x.HasFringe [] y ↔ x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ht : x.val.1 = y.val.1 := by simpa using h.1
    refine ext_of_vertices (fun v ↦ by rw [ht]) fun v hv ↦ ?_
    simpa [x.property.2.apply_nil] using h.2 v (ht ▸ hv)
  · rintro rfl
    exact ⟨by simp, by simp [x.property.2.apply_nil]⟩

namespace HasFringe

variable {y y' : LabelledTree m}

/-- An address with a fringe subtree is a vertex. -/
theorem mem_vertices (h : x.HasFringe u y) : u ∈ x.val.1.vertices :=
  mem_vertices_of_fringe?_eq_some h.1

/-- The descendants of `u` are the vertices of the fringe subtree at `u`. -/
theorem append_mem_vertices_iff (h : x.HasFringe u y) :
    u ++ v ∈ x.val.1.vertices ↔ v ∈ y.val.1.vertices :=
  append_mem_vertices_iff_of_fringe?_eq_some h.1

/-- The label of a descendant of `u` is the label of `u` plus its label in the fringe subtree. -/
theorem apply_append (h : x.HasFringe u y) (hv : v ∈ y.val.1.vertices) :
    x.val.2 (u ++ v) = x.val.2 u + y.val.2 v :=
  h.2 v hv

/-- All fringe subtrees at an address have the same number of edges. -/
theorem edgeCount_unique {z : LabelledTree k} (h : x.HasFringe u y) (h' : x.HasFringe u z) :
    m = k := by
  have ht := Option.some_inj.1 (h.1.symm.trans h'.1)
  have := y.property.1.symm.trans ((congrArg size ht).trans z.property.1)
  omega

/-- The fringe subtree at an address is unique. -/
theorem unique (h : x.HasFringe u y) (h' : x.HasFringe u y') : y = y' :=
  ext_of_vertices (fun _ ↦ h.append_mem_vertices_iff.symm.trans h'.append_mem_vertices_iff)
    fun v hv ↦ by
      have h₁ := h.apply_append hv
      have h₂ := h'.apply_append (h'.append_mem_vertices_iff.1 (h.append_mem_vertices_iff.2 hv))
      omega

end HasFringe

/-- Every vertex of a labelled tree has a fringe subtree. -/
theorem exists_hasFringe (hu : u ∈ x.val.1.vertices) :
    ∃ (m : ℕ) (y : LabelledTree m), x.HasFringe u y := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (mem_vertices_iff_isSome_fringe?.1 hu)
  have hmem {v : List ℕ} := append_mem_vertices_iff_of_fringe?_eq_some hs (v := v)
  -- The labels relative to that of `u`; the anonymous constructor unfolds the `@[expose]`
  -- definition `LabelledTree` to its subtype, as recorded by `labelledTree_def`.
  refine ⟨s.size - 1, ⟨(s, fun v ↦ if v ∈ s.vertices then x.val.2 (u ++ v) - x.val.2 u else 0),
    (Nat.succ_pred_eq_of_pos s.size_pos).symm, (isLabelling_def _ _).2 ⟨by simp,
      fun v hv j hj ↦ ?_, fun v hv ↦ by simp [hv]⟩⟩, hs, fun v hv ↦ by simp [hv]⟩
  have := x.property.2.abs_sub_le_one (u := u ++ v) (j := j)
    (by rw [List.append_assoc]; exact hmem.2 hj)
  rw [List.append_assoc] at this
  simpa [hv, hj] using this

/-! ### Trees that agree off the strict descendants of some addresses -/

/-- The labelled trees `x` and `x'` agree off the strict descendants of the addresses in `U`: an
address that strictly extends no `u ∈ U` is a vertex of both trees or of neither, and it has the
same label in both. In particular, the vertices in `U` that extend no other element of `U` keep
their labels. -/
def AgreeOff (U : Set (List ℕ)) (x x' : LabelledTree n) : Prop :=
  ∀ v, (∀ u ∈ U, u <+: v → v = u) →
    (v ∈ x.val.1.vertices ↔ v ∈ x'.val.1.vertices) ∧ x.val.2 v = x'.val.2 v

variable {U V : Set (List ℕ)}

/-- The defining formula of `TauCeti.LabelledTree.AgreeOff`. -/
theorem agreeOff_def : AgreeOff U x x' ↔ ∀ v, (∀ u ∈ U, u <+: v → v = u) →
    (v ∈ x.val.1.vertices ↔ v ∈ x'.val.1.vertices) ∧ x.val.2 v = x'.val.2 v :=
  Iff.rfl

/-- Agreement off the strict descendants of no address is equality. -/
@[simp] theorem agreeOff_empty : AgreeOff ∅ x x' ↔ x = x' := by
  refine ⟨fun h ↦ ext_of_vertices (fun v ↦ (h v (by simp)).1) fun v _ ↦ (h v (by simp)).2, ?_⟩
  rintro rfl
  exact fun _ _ ↦ ⟨Iff.rfl, rfl⟩

namespace AgreeOff

@[refl] theorem refl (U : Set (List ℕ)) (x : LabelledTree n) : AgreeOff U x x :=
  fun _ _ ↦ ⟨Iff.rfl, rfl⟩

@[symm] theorem symm (h : AgreeOff U x x') : AgreeOff U x' x :=
  fun v hv ↦ ⟨(h v hv).1.symm, (h v hv).2.symm⟩

@[trans] theorem trans (h : AgreeOff U x x') (h' : AgreeOff U x' x'') : AgreeOff U x x'' :=
  fun v hv ↦ ⟨(h v hv).1.trans (h' v hv).1, (h v hv).2.trans (h' v hv).2⟩

/-- Trees that agree off the strict descendants of fewer addresses agree off those of more. -/
theorem mono (hUV : U ⊆ V) (h : AgreeOff U x x') : AgreeOff V x x' :=
  fun v hv ↦ h v fun u hu ↦ hv u (hUV hu)

/-- Trees that agree off the strict descendants of `u` have the same label at `u`. -/
theorem apply_self (h : AgreeOff {u} x x') : x.val.2 u = x'.val.2 u :=
  (h u (by simp)).2

/-- Trees that agree off the strict descendants of `u` and have the same fringe subtree at `u` are
equal. -/
theorem eq_of_hasFringe {y : LabelledTree m} (h : AgreeOff {u} x x') (hx : x.HasFringe u y)
    (hx' : x'.HasFringe u y) : x = x' := by
  refine ext_of_vertices (fun v ↦ ?_) fun v hv ↦ ?_ <;> by_cases huv : u <+: v
  · obtain ⟨w, rfl⟩ := huv
    rw [hx.append_mem_vertices_iff, hx'.append_mem_vertices_iff]
  · exact (h v (by simp [huv])).1
  · obtain ⟨w, rfl⟩ := huv
    have hw := hx.append_mem_vertices_iff.1 hv
    rw [hx.apply_append hw, hx'.apply_append hw, h.apply_self]
  · exact (h v (by simp [huv])).2

end AgreeOff

/-- Let `u` and `w` be incomparable addresses. If two trees agree off the strict descendants of `w`,
then they have the same fringe subtree at `u`. -/
theorem HasFringe.of_agreeOff {w : List ℕ} {y : LabelledTree m} (h : x.HasFringe u y)
    (hx : AgreeOff {w} x x') (huw : ¬u <+: w) (hwu : ¬w <+: u) : x'.HasFringe u y := by
  -- No descendant of `u` extends `w`.
  have hoff (v : List ℕ) := hx (u ++ v) (by
    rintro _ rfl hv
    exact ((List.prefix_or_prefix_of_prefix hv (List.prefix_append u v)).elim hwu huw).elim)
  have hu := hoff []
  rw [List.append_nil] at hu
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1
    (mem_vertices_iff_isSome_fringe?.1 (hu.1.1 h.mem_vertices))
  have hsy : s = y.val.1 := eq_of_forall_mem_vertices_iff fun v ↦ by
    rw [← append_mem_vertices_iff_of_fringe?_eq_some hs, ← (hoff v).1, h.append_mem_vertices_iff]
  exact ⟨hsy ▸ hs, fun v hv ↦ by rw [← (hoff v).2, ← hu.2, h.apply_append hv]⟩

/-! ### Replacing a fringe subtree -/

/-- The labels after the fringe subtree of `x` at `u` is replaced by `y`. -/
private def graftLabel (x : LabelledTree n) (u : List ℕ) (y : LabelledTree m) (v : List ℕ) : ℤ :=
  if u <+: v then
    if v.drop u.length ∈ y.val.1.vertices then x.val.2 u + y.val.2 (v.drop u.length) else 0
  else x.val.2 v

private theorem graftLabel_append (x : LabelledTree n) (u : List ℕ) {y : LabelledTree m}
    (hv : v ∈ y.val.1.vertices) : graftLabel x u y (u ++ v) = x.val.2 u + y.val.2 v := by
  simp [graftLabel, hv]

private theorem graftLabel_self (x : LabelledTree n) (u : List ℕ) (y : LabelledTree m) :
    graftLabel x u y u = x.val.2 u := by
  simpa [y.property.2.apply_nil] using graftLabel_append x u (nil_mem_vertices y.val.1)

private theorem graftLabel_of_not_prefix (x : LabelledTree n) (y : LabelledTree m)
    (hv : ¬u <+: v) : graftLabel x u y v = x.val.2 v := by
  simp [graftLabel, hv]

private theorem isLabelling_graftLabel (x : LabelledTree n) (y : LabelledTree m)
    (hu : u ∈ x.val.1.vertices) :
    (x.val.1.graft u y.val.1).IsLabelling (graftLabel x u y) := by
  refine (isLabelling_def _ _).2 ⟨?_, fun v _ j hj ↦ ?_, fun v hv ↦ ?_⟩
  · rcases eq_or_ne u [] with rfl | hne
    · rw [graftLabel_self, x.property.2.apply_nil]
    · rw [graftLabel_of_not_prefix x y (by simpa using hne), x.property.2.apply_nil]
  · rw [mem_vertices_graft_iff hu] at hj
    by_cases huv : u <+: v
    · obtain ⟨w, rfl⟩ := huv
      rw [List.append_assoc] at hj ⊢
      rw [ite_eq_left (List.prefix_append _ _), List.drop_left] at hj
      rw [graftLabel_append x u hj, graftLabel_append x u (mem_vertices_of_append_mem hj)]
      simpa using y.property.2.abs_sub_le_one hj
    · rw [graftLabel_of_not_prefix x y huv]
      by_cases huj : u <+: v ++ [j]
      · -- The edge from the parent of `u` to `u` is an edge of `x`, with the same labels.
        obtain rfl : u = v ++ [j] := (List.prefix_concat_iff.1 huj).resolve_right huv
        rw [graftLabel_self]
        exact x.property.2.abs_sub_le_one hu
      · rw [ite_eq_right huj] at hj
        rw [graftLabel_of_not_prefix x y huj]
        exact x.property.2.abs_sub_le_one hj
  · rw [mem_vertices_graft_iff hu] at hv
    by_cases huv : u <+: v
    · rw [ite_eq_left huv] at hv
      simp [graftLabel, huv, hv]
    · rw [ite_eq_right huv] at hv
      rw [graftLabel_of_not_prefix x y huv, x.property.2.apply_eq_zero_of_notMem hv]

/-- The labelled tree obtained from `x` by replacing its fringe subtree at `u`, assumed to have `m`
edges, by the labelled tree `y` with `m` edges, whose labels are shifted by the label of `u`. -/
def graft (x : LabelledTree n) (u : List ℕ) (y : LabelledTree m)
    (h : ∃ z : LabelledTree m, x.HasFringe u z) : LabelledTree n :=
  -- The anonymous constructor unfolds the `@[expose]` definition `LabelledTree` to its subtype, as
  -- recorded by `labelledTree_def`.
  ⟨(x.val.1.graft u y.val.1, graftLabel x u y), by
    obtain ⟨z, hz⟩ := h
    have := size_graft_add_size hz.1 y.val.1
    have := z.property.1
    have := y.property.1
    have := x.property.1
    dsimp only
    omega, isLabelling_graftLabel x y h.choose_spec.mem_vertices⟩

section Graft

variable {y : LabelledTree m} {h : ∃ z : LabelledTree m, x.HasFringe u z}

/-- The underlying plane tree of a graft is the graft of the underlying plane trees. -/
@[simp] theorem graft_val_fst : (x.graft u y h).val.1 = x.val.1.graft u y.val.1 := (rfl)

/-- After the replacement, the fringe subtree at `u` is `y`. -/
theorem hasFringe_graft : (x.graft u y h).HasFringe u y := by
  refine ⟨fringe?_graft_self h.choose_spec.mem_vertices _, fun v hv ↦ ?_⟩
  exact (graftLabel_append x u hv).trans (congrArg (· + _) (graftLabel_self x u y).symm)

/-- The replacement of the fringe subtree at `u` changes nothing off the strict descendants of
`u`. -/
theorem agreeOff_graft : AgreeOff {u} x (x.graft u y h) := by
  intro v hv
  have hu := h.choose_spec.mem_vertices
  by_cases huv : u <+: v
  · obtain rfl : v = u := hv u rfl huv
    exact ⟨iff_of_true hu hasFringe_graft.mem_vertices, (graftLabel_self x v y).symm⟩
  · refine ⟨?_, (graftLabel_of_not_prefix x y huv).symm⟩
    rw [graft_val_fst, mem_vertices_graft_iff hu, ite_eq_right huv]

/-- The replacement of the fringe subtree at `u` by `y` is the only tree that agrees with `x` off
the strict descendants of `u` and has the fringe subtree `y` at `u`. -/
theorem eq_graft (hx : AgreeOff {u} x x') (hy : x'.HasFringe u y) : x' = x.graft u y h :=
  (hx.symm.trans agreeOff_graft).eq_of_hasFringe hy hasFringe_graft

/-- Putting back the original fringe subtree gives back the tree. -/
@[simp] theorem graft_graft {z : LabelledTree m} (hz : x.HasFringe u z) :
    (x.graft u y h).graft u z ⟨y, hasFringe_graft⟩ = x :=
  (eq_graft agreeOff_graft.symm hz).symm

end Graft

end LabelledTree

end TauCeti
