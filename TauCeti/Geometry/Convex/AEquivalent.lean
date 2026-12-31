/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
public import TauCeti.Geometry.Convex.LatticeIndex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# A-equivalent ordered simplices

Two families of points `v 0, …, v n` and `w 0, …, w n` are A-equivalent if the differences
`w (i + 1) - w i` of consecutive points of the second are the differences `v (i + 1) - v i` of
consecutive points of the first, in some order. For ordered simplices this says that, up to
translation, `w` is a cell of the arrangement of hyperplanes of type `A` whose cells triangulate the
dilates of `v` canonically, with its vertices listed so that the differences of consecutive vertices
are those of `v` in some order.

A-equivalent families have the same differences up to integer combinations. So they are
affinely independent at the same time, and if the differences of the points of one of them lie in a
lattice, so do those of the other, and both have the same edge lattice and the same index.

Every cell of the canonical triangulation of a dilate of an ordered simplex, listed from its last
vertex to its first, is A-equivalent to the simplex. Repeated canonical subdivision therefore stays
in one class. An affine function on the whole space that increases along the simplex increases along
each cell, so it lists the vertices of all cells in this order at the same time.

## Main definitions

* `TauCeti.AEquivalent v w`: the families `v` and `w` have the same differences of consecutive
  points, up to order.
* `TauCeti.AEquivalent.setoid`: A-equivalence of families of `n + 1` points as a setoid.

## Main statements

* `TauCeti.AEquivalent.refl`, `TauCeti.AEquivalent.symm`, `TauCeti.AEquivalent.trans`:
  A-equivalence is an equivalence relation.
* `TauCeti.AEquivalent.vectorSpan_eq`, `TauCeti.AEquivalent.affineIndependent_iff`: A-equivalent
  families have the same vector span over every ring and are affinely independent at the same time.
* `TauCeti.AEquivalent.edgeLattice_eq`, `TauCeti.AEquivalent.latticeIndex_eq`: A-equivalent families
  whose integer vector span lies in a lattice have the same edge lattice and index.
* `TauCeti.AEquivalent.map`, `TauCeti.AEquivalent.strictMono`: A-equivalence is preserved by affine
  maps, and among families of scalars it preserves strict monotonicity.
* `TauCeti.aEquivalent_kuhnVertex`: the cells of the canonical triangulations of the dilates of an
  ordered simplex are A-equivalent to the simplex.
* `Submodule.latticeIndex_image_kuhnCellVertices`: these cells have the index of the simplex with
  respect to `L`, if the differences of the vertices of the simplex lie in `L`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §4.3 and
  Lemma 4.24.
-/

public section

open Finset TauCeti.TopologicalCombinatorics

namespace TauCeti

variable {E : Type*} [AddCommGroup E] {n : ℕ} {u v w : Fin (n + 1) → E}

/-- Two families `v` and `w` of `n + 1` points are A-equivalent if the differences of consecutive
points of `w` are those of `v` in some order. -/
def AEquivalent (v w : Fin (n + 1) → E) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, w i.succ - w i.castSucc = v (σ i).succ - v (σ i).castSucc

/-- Two families are A-equivalent exactly when a permutation matches the differences of their
consecutive points. -/
theorem aEquivalent_iff : AEquivalent v w ↔
    ∃ σ : Equiv.Perm (Fin n), ∀ i, w i.succ - w i.castSucc = v (σ i).succ - v (σ i).castSucc :=
  Iff.rfl

namespace AEquivalent

/-- A family is A-equivalent to itself. -/
@[refl, simp]
protected theorem refl (v : Fin (n + 1) → E) : AEquivalent v v := ⟨1, fun _ ↦ rfl⟩

/-- A-equivalence is symmetric. -/
@[symm]
protected theorem symm (h : AEquivalent v w) : AEquivalent w v := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, fun i ↦ by rw [hσ, σ.apply_symm_apply]⟩

/-- A-equivalence is transitive. -/
@[trans]
protected theorem trans (h : AEquivalent u v) (h' : AEquivalent v w) : AEquivalent u w := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  exact ⟨τ.trans σ, fun i ↦ by rw [hτ, hσ, Equiv.trans_apply]⟩

/-- A-equivalence as a setoid on all families of `n + 1` points, including those with repeated or
affinely dependent points. On ordered simplices it restricts to their A-equivalence. -/
protected def setoid (E : Type*) [AddCommGroup E] (n : ℕ) : Setoid (Fin (n + 1) → E) where
  r := AEquivalent
  iseqv := ⟨AEquivalent.refl, AEquivalent.symm, AEquivalent.trans⟩

/-- The relation of the setoid is A-equivalence. -/
@[simp]
theorem setoid_r_iff : (AEquivalent.setoid E n).r v w ↔ AEquivalent v w := Iff.rfl

/-- Two families have the same class exactly when they are A-equivalent. -/
@[simp]
theorem quotientMk_eq_iff :
    Quotient.mk (AEquivalent.setoid E n) v = Quotient.mk _ w ↔ AEquivalent v w := Quotient.eq

/-- An affine map carries A-equivalent families to A-equivalent families. -/
theorem map {𝕜 F : Type*} [Ring 𝕜] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (h : AEquivalent v w) (f : E →ᵃ[𝕜] F) : AEquivalent (f ∘ v) (f ∘ w) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun i ↦ ?_⟩
  simp only [Function.comp_apply, ← vsub_eq_sub, ← f.linear_apply_vsub]
  simp only [vsub_eq_sub, hσ]

/-- A family of scalars that is A-equivalent to a strictly increasing family is strictly
increasing. With `TauCeti.AEquivalent.map`, an affine function that increases along an ordered
simplex increases along every A-equivalent one. -/
theorem strictMono {𝕜 : Type*} [AddCommGroup 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
    {p q : Fin (n + 1) → 𝕜} (h : AEquivalent p q) (hp : StrictMono p) : StrictMono q := by
  obtain ⟨σ, hσ⟩ := h
  refine Fin.strictMono_iff_lt_succ.2 fun i ↦ sub_pos.1 ?_
  rw [hσ]
  exact sub_pos.2 (hp Fin.castSucc_lt_succ)

private theorem vectorSpan_le (R : Type*) [Ring R] [Module R E] (h : AEquivalent v w) :
    vectorSpan R (Set.range w) ≤ vectorSpan R (Set.range v) := by
  obtain ⟨σ, hσ⟩ := h
  refine vectorSpan_range_le_iff_forall_succ_vsub_castSucc_mem.2 fun i ↦ ?_
  rw [vsub_eq_sub, hσ]
  exact vsub_mem_vectorSpan R (Set.mem_range_self _) (Set.mem_range_self _)

/-- The differences of the points of A-equivalent families span the same submodule, over any
ring. -/
theorem vectorSpan_eq (R : Type*) [Ring R] [Module R E] (h : AEquivalent v w) :
    vectorSpan R (Set.range v) = vectorSpan R (Set.range w) :=
  (h.symm.vectorSpan_le R).antisymm (h.vectorSpan_le R)

/-- Two A-equivalent families are affinely independent at the same time. -/
theorem affineIndependent_iff {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 E] (h : AEquivalent v w) :
    AffineIndependent 𝕜 v ↔ AffineIndependent 𝕜 w := by
  rw [affineIndependent_iff_finrank_vectorSpan_eq 𝕜 v (Fintype.card_fin _),
    affineIndependent_iff_finrank_vectorSpan_eq 𝕜 w (Fintype.card_fin _), h.vectorSpan_eq 𝕜]

variable [DecidableEq E] {L : Submodule ℤ E}

/-- If the differences of the points of `v` lie in `L`, every family A-equivalent to `v` has the
same edge lattice as `v`. -/
theorem edgeLattice_eq (h : AEquivalent v w) (hv : vectorSpan ℤ (Set.range v) ≤ L) :
    L.edgeLattice (univ.image v) = L.edgeLattice (univ.image w) := by
  rw [L.edgeLattice_eq_vectorSpan_int_of_vectorSpan_le _ (by simpa using hv),
    L.edgeLattice_eq_vectorSpan_int_of_vectorSpan_le _ (by simpa [← h.vectorSpan_eq ℤ] using hv)]
  simp [h.vectorSpan_eq ℤ]

variable [Module ℝ E]

/-- A-equivalent families have the same direction lattice. -/
theorem directionLattice_eq (h : AEquivalent v w) (L : Submodule ℤ E) :
    L.directionLattice (univ.image v) = L.directionLattice (univ.image w) := by
  simp [Submodule.directionLattice_def, h.vectorSpan_eq ℝ]

/-- If the differences of the points of `v` lie in `L`, every family A-equivalent to `v` has the
same index as `v`. -/
theorem latticeIndex_eq (h : AEquivalent v w) (hv : vectorSpan ℤ (Set.range v) ≤ L) :
    L.latticeIndex (univ.image v) = L.latticeIndex (univ.image w) := by
  rw [Submodule.latticeIndex_def, Submodule.latticeIndex_def, h.edgeLattice_eq hv,
    h.directionLattice_eq]

end AEquivalent

/-- **Canonical cells are A-equivalent to the simplex.** The cells of the canonical triangulations
of the dilates of an ordered simplex `v 0, …, v n` are the images of the staircases `kuhnVertex x σ`
under `y ↦ ∑ i, y i • v i`. Listed from its last vertex to its first, each of them is A-equivalent
to `v`. -/
theorem aEquivalent_kuhnVertex (v : Fin (n + 1) → E) (x : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) :
    AEquivalent v fun t ↦ ∑ i, kuhnVertex x σ t.rev i • v i := by
  refine ⟨Fin.revPerm.trans σ, fun i ↦ ?_⟩
  simp [Fin.rev_succ, Fin.rev_castSucc, add_smul, sum_add_distrib]

end TauCeti

/-- The canonical cells of the dilates of an ordered simplex `v 0, …, v n` have the index of the
simplex, if the differences of the points `v i` lie in `L`. This holds in particular if the points
themselves lie in `L`. -/
theorem Submodule.latticeIndex_image_kuhnCellVertices {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {L : Submodule ℤ E} {n : ℕ} {v : Fin (n + 1) → E}
    (hv : vectorSpan ℤ (Set.range v) ≤ L) (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    L.latticeIndex ((kuhnCellVertices c).image fun x ↦ ∑ i, x i • v i) =
      L.latticeIndex (univ.image v) := by
  rw [image_kuhnCellVertices_eq_image_rev,
    (TauCeti.aEquivalent_kuhnVertex v c.1 c.2).latticeIndex_eq hv]
