/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.ContourMap
public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Basic
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Rooted tree maps are plane trees

A tree map with `n ≠ 0` edges has one face, whose boundary passes through its `2 * n` darts. If the
map is rooted at a dart `r`, number the darts along this boundary, starting with `0` at `r`. The
map becomes the contour map of a plane tree with `n` edges. Both the numbering and the unlabelled
plane tree are unique (`TauCeti.CombinatorialMap.IsTree.existsUnique_isContourMap_transport`).

Therefore sending an unlabelled plane tree to the class of its contour map, rooted at the dart `0`,
is a bijection from the plane trees with `n` edges to the rooted classes of trees on `Fin (2 * n)`,
and there are `catalan n` such classes. The case `n = 0` is excluded, since a map without darts has
no root.

## Main definitions

* `TauCeti.PlaneTree.rootedClassEquiv`: for `n ≠ 0`, unlabelled plane trees with `n` edges are the
  rooted classes of trees on `Fin (2 * n)`.

## Main statements

* `TauCeti.CombinatorialMap.IsTree.existsUnique_isContourMap_transport`: a rooted tree map
  with at least one edge is the contour map of exactly one unlabelled plane tree, for exactly one
  numbering of its darts that gives the root the number `0`.
* `TauCeti.CombinatorialMap.natCard_rootedClass_isTree`: for `n ≠ 0`, there are `catalan n` rooted
  classes of trees with `n` edges.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, §5.4.2, p. 31, for plane trees embedded in
  the plane.
-/

open Equiv

public section

namespace TauCeti

variable {n : ℕ} [NeZero n]

/-- **A rooted tree map is the contour map of a plane tree.** Let `T` be a tree with `n ≠ 0` edges
and `r` one of its darts. There are exactly one numbering of the darts by `Fin (2 * n)` and one
unlabelled plane tree such that `r` has the number `0` and the numbered map is the contour map of
the plane tree. -/
theorem CombinatorialMap.IsTree.existsUnique_isContourMap_transport {D : Type*} [Finite D]
    {T : CombinatorialMap D} (hT : T.IsTree) (hn : T.edgeCount = n) (r : D) :
    ∃! p : (D ≃ Fin (2 * n)) × PlaneTree Unit,
      p.1 r = 0 ∧ p.2.IsContourMap (T.transport p.1) := by
  obtain ⟨e, ⟨her, he⟩, huniq⟩ := existsUnique_equiv_permCongr_eq_finRotate
    (T.faceCount_def ▸ hT.faceCount_eq_one) (T.two_mul_edgeCount.symm.trans (by rw [hn])) r 0
  obtain ⟨t, ht⟩ := ((T.isTree_transport_iff e).2 hT).exists_isContourMap
    ((T.facePerm_transport e).trans he)
  refine ⟨(e, t), ⟨her, ht⟩, fun ⟨e', t'⟩ ⟨her', ht'⟩ ↦ ?_⟩
  obtain rfl : e' = e := huniq e' ⟨her', (T.facePerm_transport e').symm.trans ht'.facePerm_eq⟩
  rw [ht.left_unique ht']

namespace PlaneTree

open CombinatorialMap

variable (n) in
/-- **Plane trees are rooted tree maps.** For `n ≠ 0`, sending a plane tree to the class of its
contour map, rooted at the dart `0`, is a bijection from the unlabelled plane trees with `n` edges
to the rooted classes of trees on `Fin (2 * n)`. -/
noncomputable def rootedClassEquiv : {t : PlaneTree Unit // t.size = n + 1} ≃
    RootedClass (IsTree (D := Fin (2 * n))) 0 :=
  .ofBijective (fun t ↦ .mk 0 ⟨t.val.contourMap t.property,
      (t.val.isContourMap_contourMap t.property).isTree (NeZero.ne n)⟩) <| by
    refine ⟨fun t t' h ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨τ, hτ, h⟩ := RootedClass.mk_eq_mk_iff.1 h
      have ht := t.val.isContourMap_contourMap t.property
      have ht' := t'.val.isContourMap_contourMap t'.property
      have := ((ht.isTree (NeZero.ne n)).existsUnique_isContourMap_transport
        (edgeCount_fin _) 0).unique (y₁ := (Equiv.refl _, t.val)) (y₂ := (τ, t'.val))
        ⟨rfl, by rwa [transport_refl]⟩ ⟨hτ, by rwa [← smul_eq_transport, h]⟩
      exact Subtype.ext (congrArg Prod.snd this)
    · obtain ⟨T, rfl⟩ := RootedClass.mk_surjective c
      obtain ⟨⟨τ, t⟩, ⟨hτ, ht⟩, -⟩ :=
        T.property.existsUnique_isContourMap_transport (edgeCount_fin _) 0
      exact ⟨⟨t, ht.size_eq⟩, (RootedClass.mk_eq_mk_iff.2
        ⟨τ, hτ, by
          simpa only [smul_eq_transport] using
            (isContourMap_iff_eq_contourMap ht.size_eq).1 ht⟩).symm⟩

/-- The equivalence sends a plane tree to the class of its contour map. -/
@[simp]
theorem rootedClassEquiv_apply (t : {t : PlaneTree Unit // t.size = n + 1}) :
    rootedClassEquiv n t = .mk 0 ⟨t.val.contourMap t.property,
      (t.val.isContourMap_contourMap t.property).isTree (NeZero.ne n)⟩ := (rfl)

/-- The plane tree of the class of a tree `T` is `t` iff a relabelling of the darts of `T` that
fixes the root `0` gives the contour map of `t`. -/
theorem rootedClassEquiv_symm_mk_eq_iff {T : {T : CombinatorialMap (Fin (2 * n)) // T.IsTree}}
    {t : {t : PlaneTree Unit // t.size = n + 1}} :
    (rootedClassEquiv n).symm (.mk 0 T) = t ↔
      ∃ τ : Perm (Fin (2 * n)), τ 0 = 0 ∧ t.val.IsContourMap (τ • T.val) := by
  simp only [symm_apply_eq, rootedClassEquiv_apply, RootedClass.mk_eq_mk_iff,
    isContourMap_iff_eq_contourMap t.property]

end PlaneTree

variable (n) in
/-- **Counting rooted tree maps.** For `n ≠ 0`, there are `catalan n` rooted classes of trees with
`n` edges. -/
theorem CombinatorialMap.natCard_rootedClass_isTree :
    Nat.card (RootedClass (IsTree (D := Fin (2 * n))) 0) = catalan n := by
  rw [← Nat.card_congr (PlaneTree.rootedClassEquiv n), PlaneTree.card_planeTree_size (by omega),
    Nat.add_sub_cancel]

end TauCeti
