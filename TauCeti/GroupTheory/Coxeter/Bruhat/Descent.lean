/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Path
public import TauCeti.GroupTheory.Coxeter.Geometric.Reflection.Basic
public import TauCeti.Combinatorics.Enumerative.Composition.Descent
import TauCeti.Combinatorics.Enumerative.Composition.Refinement

/-!
# Descent compositions of directed Bruhat paths

Label each edge by the positive root of its right reflection. Cutting the list of labels
at its descents gives the composition used in Brenti's lattice-path formula for
Kazhdan–Lusztig polynomials (Björner and Brenti, *Combinatorics of Coxeter Groups*,
Theorem 5.5.7). The combinatorial properties here work for any linear order on the roots.

A label may recur, but consecutive labels are distinct. Thus a composition refines the
descent composition exactly when the labels increase strictly within each of its blocks.
This lets one count paths with prescribed allowed descents by splitting them into
increasing paths.
-/

public section

namespace CoxeterSystem.IsBruhatPath

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {u v : W} {p q : List W}

/-- The positive root corresponding to the right reflection at position `i` of the path. -/
noncomputable def rootLabel (h : cs.IsBruhatPath u v p) (i : Fin p.length) :
    cs.posGeometricRoots :=
  cs.posGeometricRootsEquiv.symm ⟨p.get i, h.isReflection (List.get_mem ..)⟩

/-- The root label is the inverse image of the edge reflection under the root bijection. -/
theorem rootLabel_def (h : cs.IsBruhatPath u v p) (i : Fin p.length) :
    h.rootLabel i = cs.posGeometricRootsEquiv.symm ⟨p.get i, h.isReflection (List.get_mem ..)⟩ :=
  (rfl)

/-- The label recovers the reflection at that position. -/
@[simp] theorem reflectionOfRoot_rootLabel (h : cs.IsBruhatPath u v p) (i : Fin p.length) :
    cs.reflectionOfRoot (h.rootLabel i) = p.get i := by
  rw [rootLabel_def, cs.reflectionOfRoot_posGeometricRootsEquiv_symm]

/-- Labels on two paths agree exactly when the corresponding right reflections agree. -/
@[simp] theorem rootLabel_eq_iff {x y : W} (h : cs.IsBruhatPath u v p) (g : cs.IsBruhatPath x y q)
    (i : Fin p.length) (j : Fin q.length) :
    h.rootLabel i = g.rootLabel j ↔ p.get i = q.get j := by
  rw [rootLabel_def, rootLabel_def, Equiv.apply_eq_iff_eq, Subtype.mk.injEq]

/-- Consecutive root labels are distinct, since traversing the same reflection twice
would return to an earlier vertex. -/
theorem rootLabel_ne (h : cs.IsBruhatPath u v p) {i j : Fin p.length}
    (hij : (j : ℕ) = i + 1) : h.rootLabel i ≠ h.rootLabel j := by
  rw [Ne, rootLabel_eq_iff]
  simpa only [List.get_eq_getElem, hij] using
    List.isChain_iff_getElem.mp h.isChain_ne i (by omega)

variable (h : cs.IsBruhatPath u v p) (o : LinearOrder cs.posGeometricRoots)

/-- The composition of the number of edges with interior boundaries immediately after
the descents of the root labels in order `o`. -/
noncomputable def descentComposition (h : cs.IsBruhatPath u v p)
    (o : LinearOrder cs.posGeometricRoots) : Composition p.length :=
  -- Override the pointwise order inherited from the ambient vector space.
  let _ := o
  let _ := o.toLT
  Composition.ofDescentSet p.length (TauCeti.descentSet h.rootLabel)

/-- The descent set uses the chosen order on positive roots. -/
theorem descentComposition_eq_ofDescentSet :
    let _ := o
    let _ := o.toLT
    h.descentComposition o =
      Composition.ofDescentSet p.length (TauCeti.descentSet h.rootLabel) :=
  (rfl)

/-- Interior partial sums record exactly the drops in the sequence of roots. -/
theorem castSucc_mem_boundaries_descentComposition {i j : Fin p.length}
    (hij : (j : ℕ) = i + 1) :
    j.castSucc ∈ (h.descentComposition o).boundaries ↔ o.lt (h.rootLabel j) (h.rootLabel i) := by
  let _ := o
  let _ := o.toLT
  rw [descentComposition_eq_ofDescentSet, Composition.castSucc_mem_boundaries_ofDescentSet hij,
    TauCeti.mem_descentSet_iff_lt hij]

/-- Refining the descent composition is equivalent to strict increase within each block,
even for paths that repeat reflections. -/
theorem boundaries_descentComposition_subset_iff (α : Composition p.length) :
    (h.descentComposition o).boundaries ⊆ α.boundaries ↔
      ∀ ⦃i j⦄, i < j → α.index i = α.index j → o.lt (h.rootLabel i) (h.rootLabel j) := by
  let _ := o
  let _ := o.toLT
  rw [descentComposition_eq_ofDescentSet]
  exact α.ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_lt_of_adjacent_ne
    fun _ _ hij ↦ h.rootLabel_ne hij

/-- A nonempty path has a single part exactly when all labels are increasing. -/
theorem descentComposition_eq_single_iff (hp : 0 < p.length) :
    h.descentComposition o = Composition.single p.length hp ↔
      ∀ ⦃i j⦄, i < j → o.lt (h.rootLabel i) (h.rootLabel j) := by
  have hsub : (Composition.single p.length hp).boundaries ⊆
      (h.descentComposition o).boundaries := by
    simp [Finset.subset_iff, Composition.boundaries_single, Composition.zero_mem_boundaries,
      Composition.last_mem_boundaries]
  rw [← Composition.boundaries_injective.eq_iff, Finset.Subset.antisymm_iff,
    and_iff_left hsub, h.boundaries_descentComposition_subset_iff]
  have hi (i j : Fin p.length) :
      (Composition.single p.length hp).index i = (Composition.single p.length hp).index j := by
    apply Fin.ext
    have hi := ((Composition.single p.length hp).index i).isLt
    have hj := ((Composition.single p.length hp).index j).isLt
    simp only [Composition.single_length] at hi hj
    omega
  exact ⟨fun hs i j hij ↦ hs hij (hi i j), fun hs _ _ hij _ ↦ hs hij⟩

/-- Interior boundaries after transporting a path composition to an equal length. -/
theorem castSucc_mem_boundaries_cast_descentComposition {n : ℕ} (e : p.length = n)
    {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    j.castSucc ∈ ((h.descentComposition o).cast e).boundaries ↔
      o.lt (h.rootLabel (j.cast e.symm)) (h.rootLabel (i.cast e.symm)) := by
  subst n
  simpa using h.castSucc_mem_boundaries_descentComposition o hij

variable (hpq : cs.IsBruhatPath u v (p ++ q))

/-- The label at a position in the prefix agrees with its label in the full path. -/
@[simp] theorem rootLabel_append_left (k : Fin p.length) :
    hpq.rootLabel ((k.castAdd q.length).cast List.length_append.symm) =
      (cs.isBruhatPath_append.mp hpq).1.rootLabel k := by
  rw [rootLabel_eq_iff]
  simp only [List.get_eq_getElem,
    Fin.val_cast, Fin.val_castAdd, List.getElem_append_left k.isLt]

/-- The label at a position in the suffix agrees with its label in the full path. -/
@[simp] theorem rootLabel_append_right (k : Fin q.length) :
    hpq.rootLabel ((Fin.natAdd p.length k).cast List.length_append.symm) =
      (cs.isBruhatPath_append.mp hpq).2.rootLabel k := by
  rw [rootLabel_eq_iff]
  simp only [List.get_eq_getElem,
    Fin.val_cast, Fin.val_natAdd, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- Cutting the descent composition at the length of a prefix recovers the descent
composition of that prefix, whether or not the cut is a descent. -/
@[simp] theorem restrictLeft_descentComposition_append :
    Composition.restrictLeft ((hpq.descentComposition o).cast List.length_append) =
      ((cs.isBruhatPath_append.mp hpq).1.descentComposition o) := by
  let _ := o
  let _ := o.toLT
  rw [descentComposition_eq_ofDescentSet, Composition.cast_ofDescentSet,
    ← TauCeti.descentSet_comp_cast List.length_append.symm,
    Composition.restrictLeft_ofDescentSet_descentSet,
    descentComposition_eq_ofDescentSet]
  exact congrArg (fun f ↦ Composition.ofDescentSet _ (TauCeti.descentSet f))
    (funext hpq.rootLabel_append_left)

/-- The right piece of a path composition records the descents internal to the suffix. -/
@[simp] theorem restrictRight_descentComposition_append :
    Composition.restrictRight ((hpq.descentComposition o).cast List.length_append) =
      ((cs.isBruhatPath_append.mp hpq).2.descentComposition o) := by
  let _ := o
  let _ := o.toLT
  rw [descentComposition_eq_ofDescentSet, Composition.cast_ofDescentSet,
    ← TauCeti.descentSet_comp_cast List.length_append.symm,
    Composition.restrictRight_ofDescentSet_descentSet,
    descentComposition_eq_ofDescentSet]
  exact congrArg (fun f ↦ Composition.ofDescentSet _ (TauCeti.descentSet f))
    (funext hpq.rootLabel_append_right)

/-- Allowed descents split independently across a cut at a block boundary. -/
theorem boundaries_descentComposition_subset_append_iff
    (α : Composition p.length) (β : Composition q.length) :
    ((hpq.descentComposition o).cast List.length_append).boundaries ⊆ (α.append β).boundaries ↔
      ((cs.isBruhatPath_append.mp hpq).1.descentComposition o).boundaries ⊆ α.boundaries ∧
      ((cs.isBruhatPath_append.mp hpq).2.descentComposition o).boundaries ⊆ β.boundaries := by
  rw [Composition.boundaries_subset_append_iff, restrictLeft_descentComposition_append,
    restrictRight_descentComposition_append]

end CoxeterSystem.IsBruhatPath
