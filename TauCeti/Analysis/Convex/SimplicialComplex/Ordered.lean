/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Finset.Sort

/-!
# Ordered simplices of a geometric simplicial complex

Let `w` be a family of points indexed by a preordered type, and let `K` be a geometric simplicial
complex. Then `K.orderedSimplices w n` is the set of the simplices of `K` with `n + 1` vertices that
can be listed as points `w i` with strictly increasing indices, each as such a family. If the
indices are linearly ordered, every simplex with `n + 1` vertices among the points `w i` has such a
listing. For a preorder this can fail, because the indices of the vertices may be incomparable.

## Main definitions

* `Geometry.SimplicialComplex.orderedSimplices`: the simplices of `K` with `n + 1` vertices, each
  listed in the order of `w`.

## Main statements

* `Geometry.SimplicialComplex.exists_mem_orderedSimplices_image_eq`: if the indices are linearly
  ordered and `w` lists the vertices of a simplex with `n + 1` vertices, the simplex is the set of
  points of an ordered simplex.
* `Geometry.SimplicialComplex.injOn_image_orderedSimplices`: if the points `w i` are distinct, an
  ordered simplex is determined by its set of points.
-/

public section

open Finset

namespace Geometry.SimplicialComplex

variable {𝕜 E ι : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [DecidableEq E]
  {K : SimplicialComplex 𝕜 E} {w : ι → E} {n : ℕ}

section Preorder

variable [Preorder ι]

/-- The simplices of `K` with `n + 1` vertices, as families of distinct points `w i` listed with
strictly increasing indices. If the indices are linearly ordered, every simplex with `n + 1`
vertices among the points `w i` has such a listing
(`Geometry.SimplicialComplex.exists_mem_orderedSimplices_image_eq`). -/
def orderedSimplices (K : SimplicialComplex 𝕜 E) (w : ι → E) (n : ℕ) : Set (Fin (n + 1) → E) :=
  {v | v.Injective ∧ univ.image v ∈ K.faces ∧ ∃ e : Fin (n + 1) → ι, StrictMono e ∧ w ∘ e = v}

/-- The defining equation of `orderedSimplices`. -/
theorem orderedSimplices_def (K : SimplicialComplex 𝕜 E) (w : ι → E) (n : ℕ) :
    K.orderedSimplices w n = {v | v.Injective ∧ univ.image v ∈ K.faces ∧
      ∃ e : Fin (n + 1) → ι, StrictMono e ∧ w ∘ e = v} := (rfl)

/-- A family is an ordered simplex of `K` exactly when it lists the vertices of a face, without
repetition, in the order of their indices. -/
theorem mem_orderedSimplices {v : Fin (n + 1) → E} : v ∈ K.orderedSimplices w n ↔
    v.Injective ∧ univ.image v ∈ K.faces ∧ ∃ e : Fin (n + 1) → ι, StrictMono e ∧ w ∘ e = v :=
  Iff.rfl

/-- The set of points of an ordered simplex is a face. -/
theorem image_mem_faces_of_mem_orderedSimplices {v : Fin (n + 1) → E}
    (hv : v ∈ K.orderedSimplices w n) : univ.image v ∈ K.faces := hv.2.1

/-- An ordered simplex is affinely independent. -/
theorem affineIndependent_of_mem_orderedSimplices {v : Fin (n + 1) → E}
    (hv : v ∈ K.orderedSimplices w n) : AffineIndependent 𝕜 v :=
  .of_set_of_injective (Fintype.coe_image_univ (f := v) ▸ K.indep hv.2.1) hv.1

/-- An ordered simplex has `n + 1` vertices. -/
theorem card_image_of_mem_orderedSimplices {v : Fin (n + 1) → E}
    (hv : v ∈ K.orderedSimplices w n) : #(univ.image v) = n + 1 :=
  (card_image_of_injective _ hv.1).trans (card_fin _)

/-- There are finitely many ordered simplices if there are finitely many indices. -/
theorem finite_orderedSimplices [Finite ι] : (K.orderedSimplices w n).Finite :=
  (Set.finite_range fun e : Fin (n + 1) → ι ↦ w ∘ e).subset fun _ ⟨_, _, e, _, he⟩ ↦ ⟨e, he⟩

end Preorder

/-- If the points `w i` are distinct, an ordered simplex is determined by its set of points. -/
theorem injOn_image_orderedSimplices [Preorder ι] (hw : w.Injective) :
    Set.InjOn (univ.image ·) (K.orderedSimplices w n) := by
  rintro _ ⟨-, -, e, he, rfl⟩ _ ⟨-, -, e', he', rfl⟩ h
  have h : Set.range (w ∘ e) = Set.range (w ∘ e') := by
    simpa only [coe_image, coe_univ, Set.image_univ] using congrArg ((↑) : _ → Set E) h
  rw [Set.range_comp, Set.range_comp, hw.image_injective.eq_iff] at h
  rw [(he.range_inj_of_wellFoundedLT he').1 h]

/-- A face with `n + 1` vertices is the set of points of an ordered simplex, if the indices are
linearly ordered and the points `w i` include its vertices. -/
theorem exists_mem_orderedSimplices_image_eq [LinearOrder ι] {s : Finset E} (hs : s ∈ K.faces)
    (hw : (s : Set E) ⊆ Set.range w) (hcard : #s = n + 1) :
    ∃ v ∈ K.orderedSimplices w n, univ.image v = s := by
  obtain ⟨u, -, hu, rfl⟩ :=
    exists_subset_injOn_image_eq_of_surjOn Set.univ s (f := w) (by rwa [Set.SurjOn, Set.image_univ])
  have hc : #u = n + 1 := (card_image_of_injOn hu).symm.trans hcard
  have himage : univ.image (w ∘ u.orderEmbOfFin hc) = u.image w := by
    rw [← image_image, image_orderEmbOfFin_univ]
  exact ⟨_, ⟨fun i j h ↦ (u.orderEmbOfFin hc).injective
    (hu (u.orderEmbOfFin_mem hc i) (u.orderEmbOfFin_mem hc j) h), himage.symm ▸ hs, _,
    (u.orderEmbOfFin hc).strictMono, rfl⟩, himage⟩

end Geometry.SimplicialComplex
