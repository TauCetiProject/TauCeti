/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Ordered
public import TauCeti.Geometry.Convex.AEquivalent
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Data.Set.Image

/-!
# A-equivalence classes of simplices of maximal index

Let `K` be a geometric simplicial complex whose simplices have at most `n + 1` vertices, and let `w`
be a linearly ordered list of points that includes the vertices of `K`. The order of the list makes
each simplex with `n + 1` vertices an ordered simplex, and `L.indexClasses K w n V` is the set of
the A-equivalence classes of those of index `V` with respect to a lattice `L`. It is empty exactly
when no simplex with `n + 1` vertices has index `V`, and it is finite if the list is finite.

Let `T` be a set of finite sets, such as faces of `K` with a non-degenerate box point, and let `K'`
be a refinement of the dilate `c • K` with two properties. In the dilate of a simplex with `n + 1`
vertices that contains a member of `T`, every simplex of `K'` with `n + 1` vertices has smaller
index. In the dilate of any other simplex with `n + 1` vertices, those simplices are cells of the
canonical triangulation; by `Geometry.SimplicialComplex.exists_mem_kuhnCells_eq_image` this holds
for `c > 0` if these cells are faces of `K'`. This file compares the indices of the simplices of
`K'` and `K` with `n + 1` vertices. Assume that the differences of the vertices of each of those of
`K` lie in `L`, and let `V` be a bound for their indices.

* `V` is also a bound for those of `K'`.
* If every simplex of `K` with `n + 1` vertices and index `V` contains a member of `T`, the indices
  for `K'` are smaller than `V`.
* If only the simplices in one A-equivalence class of index `V` are known to contain a member of
  `T`, this class disappears and no class of index `V` is added, provided that the vertices of `K'`
  are listed along the canonical cells of the simplices of index `V` that contain no member of `T`.
  If `w` is a finite list, there are finitely many classes at the start, so finitely many such steps
  remove all simplices of index `V` with `n + 1` vertices.

If `V` is prime, the vertices of `K` lie in `L`, `L` is a lattice in the sense of
`Submodule.IsLattice`, and `V` bounds the indices of all faces of `K`, not only of those with
`n + 1` vertices, a set `T` as in the second item is given by
`Submodule.exists_subset_faces_latticeIndex_eq_iff_of_prime`. If every face of `K` lies in one with
`n + 1` vertices, the bound for all faces follows from the bound for those, because the index of a
face divides the index of the simplex (`Submodule.latticeIndex_dvd_of_subset`). For `V ≠ 1`, a set
`T` as in the third item is given by `Submodule.exists_subset_faces_of_latticeIndex_ne_one` if the
vertices of `K` lie in `L`.

## Main definitions

* `Submodule.indexClasses`: the A-equivalence classes of the simplices of `K` with `n + 1` vertices
  and index `V`.

## Main statements

All of them are about simplices with `n + 1` vertices.

* `Submodule.exists_latticeIndex_lt_or_eq_image_kuhnCellVertices`: each simplex of the refinement
  with `n + 1` vertices either has smaller index than a simplex of `K` whose dilate contains it, or
  is a canonical cell.
* `Submodule.latticeIndex_le_of_refinement`: a bound `V` for the indices of the simplices of `K`
  with `n + 1` vertices is one for those of the refinement.
* `Submodule.latticeIndex_lt_of_refinement`: the simplices of the refinement with `n + 1` vertices
  have index below `V` if every simplex of `K` with `n + 1` vertices and index `V` contains a member
  of `T`.
* `Submodule.indexClasses_subset_sdiff_singleton_of_refinement`: if every simplex of one class
  contains a member of `T`, the classes of index `V` of the refinement are among the other classes
  of index `V` of `K`.
* `Submodule.indexClasses_ssubset_of_refinement`: so their set strictly decreases if this class has
  index `V`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Theorem 4.19,
  Corollary 4.23 and Lemma 4.24.
-/

public section

open Finset Geometry TauCeti TauCeti.TopologicalCombinatorics
open scoped Pointwise

namespace Submodule

variable {E ι κ : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {L : Submodule ℤ E} {K K' : SimplicialComplex ℝ E} {w : ι → E} {w' : κ → E} {n V c : ℕ}
  {T : Set (Finset E)}

section Preorder

variable [Preorder ι]

/-- The A-equivalence classes of the simplices of `K` with `n + 1` vertices and index `V`, each
listed in the order of the points `w i`. -/
def indexClasses (L : Submodule ℤ E) (K : SimplicialComplex ℝ E) (w : ι → E) (n V : ℕ) :
    Set (_root_.Quotient (AEquivalent.setoid E n)) :=
  _root_.Quotient.mk _ '' {v ∈ K.orderedSimplices w n | L.latticeIndex (univ.image v) = V}

/-- The defining equation of `indexClasses`. -/
theorem indexClasses_def (L : Submodule ℤ E) (K : SimplicialComplex ℝ E) (w : ι → E) (n V : ℕ) :
    L.indexClasses K w n V = _root_.Quotient.mk (AEquivalent.setoid E n) ''
      {v ∈ K.orderedSimplices w n | L.latticeIndex (univ.image v) = V} := (rfl)

/-- A class belongs to `indexClasses` exactly when it contains an ordered simplex of index `V`. -/
theorem mem_indexClasses {q : _root_.Quotient (AEquivalent.setoid E n)} :
    q ∈ L.indexClasses K w n V ↔ ∃ v ∈ K.orderedSimplices w n,
      L.latticeIndex (univ.image v) = V ∧ _root_.Quotient.mk _ v = q := by
  simp only [indexClasses, Set.mem_image, Set.mem_sep_iff, and_assoc]

/-- There are finitely many classes of simplices of given index if there are finitely many
indices. -/
theorem finite_indexClasses [Finite ι] : (L.indexClasses K w n V).Finite :=
  (SimplicialComplex.finite_orderedSimplices.subset (Set.sep_subset _ _)).image _

end Preorder

/-- There are no classes of index `V` exactly when no simplex with `n + 1` vertices has index `V`,
if the indices are linearly ordered and the points `w i` include the vertices of `K`. -/
theorem indexClasses_eq_empty_iff [LinearOrder ι] (hw : K.vertices ⊆ Set.range w) :
    L.indexClasses K w n V = ∅ ↔ ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≠ V := by
  refine ⟨fun h s hs hcard hsV ↦ ?_, fun h ↦ Set.eq_empty_of_forall_notMem fun q hq ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := K.exists_mem_orderedSimplices_image_eq hs
      (fun x hx ↦ hw (SimplicialComplex.mem_vertices_of_mem_faces hs hx)) hcard
    exact h.subset (mem_indexClasses.2 ⟨v, hv, hsV, rfl⟩)
  · obtain ⟨v, hv, hvV, -⟩ := mem_indexClasses.1 hq
    exact h _ (SimplicialComplex.image_mem_faces_of_mem_orderedSimplices hv)
      (SimplicialComplex.card_image_of_mem_orderedSimplices hv) hvV

section Refinement

variable [LinearOrder ι] (hw : K.vertices ⊆ Set.range w) (hdim : ∀ s ∈ K.faces, #s ≤ n + 1)
  (hsub : ∀ t ∈ K'.faces, ∃ s ∈ K.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E))
  (hlt : ∀ s ∈ K.faces, #s = n + 1 → (∃ F ∈ T, F ⊆ s) → ∀ t ∈ K'.faces, #t = n + 1 →
    (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E) → L.latticeIndex t < L.latticeIndex s)
  (hcell : ∀ v ∈ K.orderedSimplices w n, (∀ F ∈ T, ¬F ⊆ univ.image v) → ∀ t ∈ K'.faces,
    #t = n + 1 → (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (Set.range v) →
      ∃ a ∈ kuhnCells n c, t = (kuhnCellVertices a).image fun x ↦ ∑ i, x i • v i)

include hw hdim hsub hlt hcell

/-- **Simplices of a refinement.** Let `K'` refine the dilate `c • K`, so that every simplex of `K'`
with `n + 1` vertices has smaller index than `s` if it lies in the dilate of a simplex `s` of `K`
containing a member of `T`, and is a canonical cell if it lies in the dilate of another simplex with
`n + 1` vertices. Then every simplex of `K'` with `n + 1` vertices either has smaller index than
some ordered simplex `v` of `K`, or is a canonical cell of a dilated ordered simplex `v` of `K` that
contains no member of `T`. -/
theorem exists_latticeIndex_lt_or_eq_image_kuhnCellVertices {t : Finset E} (ht : t ∈ K'.faces)
    (hcard : #t = n + 1) : ∃ v ∈ K.orderedSimplices w n,
      (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (Set.range v) ∧
      (L.latticeIndex t < L.latticeIndex (univ.image v) ∨ (∀ F ∈ T, ¬F ⊆ univ.image v) ∧
        ∃ a ∈ kuhnCells n c, t = (kuhnCellVertices a).image fun x ↦ ∑ i, x i • v i) := by
  obtain ⟨s, hs, hts⟩ := hsub t ht
  -- The `n + 1` affinely independent points of `t` lie in the affine span of the dilate of `s`.
  have hle : #t ≤ #(s.image ((c : ℝ) • ·)) := by
    refine (K'.indep ht).card_le_card_of_subset_affineSpan (hts.trans ?_)
    rw [← convexHull_smul, coe_image]
    exact convexHull_subset_affineSpan _
  obtain ⟨v, hv, rfl⟩ := K.exists_mem_orderedSimplices_image_eq hs
    (fun x hx ↦ hw (SimplicialComplex.mem_vertices_of_mem_faces hs hx))
    ((hdim s hs).antisymm (hcard.ge.trans (hle.trans card_image_le)))
  have htv : (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (Set.range v) := by simpa using hts
  refine ⟨v, hv, htv, ?_⟩
  by_cases hT : ∃ F ∈ T, F ⊆ univ.image v
  · exact .inl (hlt _ hs (SimplicialComplex.card_image_of_mem_orderedSimplices hv)
      hT t ht hcard hts)
  · push Not at hT
    exact .inr ⟨hT, hcell v hv hT t ht hcard htv⟩

/-- In the situation of `Submodule.exists_latticeIndex_lt_or_eq_image_kuhnCellVertices`, let `V`
bound the indices of the simplices of `K` with `n + 1` vertices, and let the differences of the
vertices of these simplices lie in `L`. Then a simplex of `K'` with `n + 1` vertices has index
smaller than `V`, or it has index `V` and is a canonical cell of a dilated ordered simplex of `K` of
index `V` that contains no member of `T`. -/
private theorem latticeIndex_lt_or_eq_and_eq_image_kuhnCellVertices
    (hK : ∀ s ∈ K.faces, #s = n + 1 → vectorSpan ℤ (s : Set E) ≤ L)
    (hV : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≤ V) {t : Finset E} (ht : t ∈ K'.faces)
    (hcard : #t = n + 1) : L.latticeIndex t < V ∨ L.latticeIndex t = V ∧
      ∃ v ∈ K.orderedSimplices w n, L.latticeIndex (univ.image v) = V ∧
        (∀ F ∈ T, ¬F ⊆ univ.image v) ∧
        ∃ a ∈ kuhnCells n c, t = (kuhnCellVertices a).image fun x ↦ ∑ i, x i • v i := by
  obtain ⟨v, hv, -, h⟩ := exists_latticeIndex_lt_or_eq_image_kuhnCellVertices hw hdim hsub hlt hcell
    ht hcard
  have hvK := SimplicialComplex.image_mem_faces_of_mem_orderedSimplices hv
  have hvc := SimplicialComplex.card_image_of_mem_orderedSimplices hv
  obtain h | ⟨hvT, a, ha, hta⟩ := h
  · exact .inl (h.trans_le (hV _ hvK hvc))
  · have htv : L.latticeIndex t = L.latticeIndex (univ.image v) := by
      rw [hta, latticeIndex_image_kuhnCellVertices (by simpa using hK _ hvK hvc)]
    exact (hV _ hvK hvc).lt_or_eq.imp htv.trans_lt
      fun h ↦ ⟨htv.trans h, v, hv, h, hvT, a, ha, hta⟩

/-- **Refinements do not raise the maximal index.** In the situation of
`Submodule.exists_latticeIndex_lt_or_eq_image_kuhnCellVertices`, a bound for the indices of the
simplices of `K` with `n + 1` vertices is one for those of `K'`, if the differences of the vertices
of these simplices of `K` lie in `L`. -/
theorem latticeIndex_le_of_refinement
    (hK : ∀ s ∈ K.faces, #s = n + 1 → vectorSpan ℤ (s : Set E) ≤ L)
    (hV : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≤ V) {t : Finset E} (ht : t ∈ K'.faces)
    (hcard : #t = n + 1) : L.latticeIndex t ≤ V :=
  (latticeIndex_lt_or_eq_and_eq_image_kuhnCellVertices hw hdim hsub hlt hcell hK hV ht hcard).elim
    le_of_lt (·.1.le)

/-- **All indices drop below the bound.** In the situation of
`Submodule.exists_latticeIndex_lt_or_eq_image_kuhnCellVertices`, let `V` bound the indices of the
simplices of `K` with `n + 1` vertices, let the differences of the vertices of these simplices lie
in `L`, and let each of those of index `V` contain a member of `T`. Then the simplices of `K'` with
`n + 1` vertices have index smaller than `V`. If `L` is a lattice, the vertices of `K` lie in `L`,
and `V` is prime and bounds the indices of all faces of `K`, such a set `T` is given by
`Submodule.exists_subset_faces_latticeIndex_eq_iff_of_prime`. -/
theorem latticeIndex_lt_of_refinement
    (hK : ∀ s ∈ K.faces, #s = n + 1 → vectorSpan ℤ (s : Set E) ≤ L)
    (hV : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≤ V)
    (hT : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s = V → ∃ F ∈ T, F ⊆ s) {t : Finset E}
    (ht : t ∈ K'.faces) (hcard : #t = n + 1) : L.latticeIndex t < V := by
  refine (latticeIndex_lt_or_eq_and_eq_image_kuhnCellVertices hw hdim hsub hlt hcell hK hV ht
    hcard).resolve_right ?_
  rintro ⟨-, v, hv, hvV, hvT, -⟩
  obtain ⟨F, hF, hFv⟩ := hT _ (SimplicialComplex.image_mem_faces_of_mem_orderedSimplices hv)
    (SimplicialComplex.card_image_of_mem_orderedSimplices hv) hvV
  exact hvT F hF hFv

/-- **A class of simplices of maximal index disappears.** In the situation of
`Submodule.exists_latticeIndex_lt_or_eq_image_kuhnCellVertices`, let `V` bound the indices of the
simplices of `K` with `n + 1` vertices, let the differences of the vertices of these simplices lie
in `L`, and let every ordered simplex of `K` that is A-equivalent to `r` contain a member of `T`.
Let `w'` be a list of points, such as the vertices of `K'`, in which the vertices of the canonical
cells of the ordered simplices of `K` of index `V` that contain no member of `T` appear in the
reverse order of the staircase. Then the A-equivalence classes of the simplices of `K'` with `n + 1`
vertices and index `V` are classes of such simplices of `K`, and the class of `r` is not among them.
If `r` is affinely independent of index different from `1` and the vertices of `K` lie in `L`, such
a set `T` is given by `Submodule.exists_subset_faces_of_latticeIndex_ne_one`. -/
theorem indexClasses_subset_sdiff_singleton_of_refinement [Preorder κ]
    (hK : ∀ s ∈ K.faces, #s = n + 1 → vectorSpan ℤ (s : Set E) ≤ L)
    (hV : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≤ V) {r : Fin (n + 1) → E}
    (hT : ∀ v ∈ K.orderedSimplices w n, AEquivalent r v → ∃ F ∈ T, F ⊆ univ.image v)
    (hanti : ∀ v ∈ K.orderedSimplices w n, L.latticeIndex (univ.image v) = V →
      (∀ F ∈ T, ¬F ⊆ univ.image v) → ∀ a ∈ kuhnCells n c, ∀ i j, i < j → ∀ p q,
        w' p = ∑ l, kuhnVertex a.1 a.2 i l • v l →
          w' q = ∑ l, kuhnVertex a.1 a.2 j l • v l → q < p) :
    L.indexClasses K' w' n V ⊆ L.indexClasses K w n V \ {_root_.Quotient.mk _ r} := by
  intro q hq
  obtain ⟨u, hu, huV, rfl⟩ := mem_indexClasses.1 hq
  obtain ⟨-, v, hv, hvV, hvT, a, ha, hua⟩ :=
    (latticeIndex_lt_or_eq_and_eq_image_kuhnCellVertices hw hdim hsub hlt hcell hK hV
      (SimplicialComplex.image_mem_faces_of_mem_orderedSimplices hu)
      (SimplicialComplex.card_image_of_mem_orderedSimplices hu)).resolve_left huV.not_lt
  -- The reversed staircase lists the points of `u` in the order of `w'`, so it is `u`.
  have hvu : AEquivalent v u := by
    rw [image_kuhnCellVertices_eq_image_rev] at hua
    obtain ⟨hinj, -, e, he, rfl⟩ := SimplicialComplex.mem_orderedSimplices.1 hu
    obtain ⟨f, hf, -⟩ := hinj.existsUnique_comp_eq_of_range_subset
      (g := fun t : Fin (n + 1) ↦ ∑ i, kuhnVertex a.1 a.2 t.rev i • v i)
      (by rw [← Fintype.coe_image_univ, ← hua, Fintype.coe_image_univ])
    have hfm : StrictMono f := fun i j hij ↦ he.lt_iff_lt.1 <|
      hanti v hv hvV hvT a ha _ _ (Fin.rev_lt_rev.2 hij) _ _ (congrFun hf j) (congrFun hf i)
    rw [← Function.comp_id (w' ∘ e), ← hfm.eq_id, hf]
    exact aEquivalent_kuhnVertex v a.1 a.2
  refine ⟨mem_indexClasses.2 ⟨v, hv, hvV, AEquivalent.quotientMk_eq_iff.2 hvu⟩, fun hur ↦ ?_⟩
  obtain ⟨F, hF, hFv⟩ := hT v hv ((AEquivalent.quotientMk_eq_iff.1 hur).symm.trans hvu.symm)
  exact hvT F hF hFv

/-- **The classes of maximal index strictly decrease.** In the situation of
`Submodule.indexClasses_subset_sdiff_singleton_of_refinement`, let `r` be an ordered simplex of `K`
of index `V`. Then the set of the A-equivalence classes of the simplices of `K'` with `n + 1`
vertices and index `V` is a proper subset of the set of those of `K`. -/
theorem indexClasses_ssubset_of_refinement [Preorder κ]
    (hK : ∀ s ∈ K.faces, #s = n + 1 → vectorSpan ℤ (s : Set E) ≤ L)
    (hV : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≤ V) {r : Fin (n + 1) → E}
    (hr : r ∈ K.orderedSimplices w n) (hrV : L.latticeIndex (univ.image r) = V)
    (hT : ∀ v ∈ K.orderedSimplices w n, AEquivalent r v → ∃ F ∈ T, F ⊆ univ.image v)
    (hanti : ∀ v ∈ K.orderedSimplices w n, L.latticeIndex (univ.image v) = V →
      (∀ F ∈ T, ¬F ⊆ univ.image v) → ∀ a ∈ kuhnCells n c, ∀ i j, i < j → ∀ p q,
        w' p = ∑ l, kuhnVertex a.1 a.2 i l • v l →
          w' q = ∑ l, kuhnVertex a.1 a.2 j l • v l → q < p) :
    L.indexClasses K' w' n V ⊂ L.indexClasses K w n V :=
  (indexClasses_subset_sdiff_singleton_of_refinement hw hdim hsub hlt hcell hK hV hT hanti)
    |>.trans_ssubset (Set.sdiff_singleton_ssubset.2 (mem_indexClasses.2 ⟨r, hr, hrV, rfl⟩))

end Refinement

end Submodule
