/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
public import TauCeti.Geometry.Convex.AEquivalent
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# A-equivalence classes of simplices of maximal index

Let `K` be a geometric simplicial complex with vertices in a lattice `L`, listed by `w`, whose
simplices have at most `n + 1` vertices. The order of the list makes each simplex with `n + 1`
vertices an ordered simplex, and `L.indexClasses K w n V` is the finite set of the A-equivalence
classes of those of index `V`. It is empty exactly when no simplex with `n + 1` vertices has index
`V`.

Let `T` be a set of finite sets, such as faces of `K` with a non-degenerate box point, and let `K'`
be a refinement of the dilate `c • K` with two properties. In the dilate of a simplex that contains
a member of `T`, every simplex of `K'` with `n + 1` vertices has smaller index. In the dilate of any
other simplex with `n + 1` vertices, those simplices are cells of the canonical triangulation. This
file compares the indices of the simplices of `K'` and `K` with `n + 1` vertices. Let `V` be a bound
for those of `K`.

* `V` is also a bound for those of `K'`.
* If every simplex of `K` of index `V` contains a member of `T`, the indices for `K'` are smaller
  than `V`.
* If only the simplices in one A-equivalence class of index `V` are known to contain a member of
  `T`, this class disappears and no class of index `V` is added, provided that the vertices of `K'`
  are listed along the canonical cells. So finitely many such steps remove all simplices of index
  `V`.

For prime `V`, a set `T` as in the second item is given by
`Submodule.exists_subset_faces_latticeIndex_eq_iff_of_prime`. For every `V ≠ 1`, one as in the third
is given by `Submodule.exists_subset_faces_of_latticeIndex_ne_one`.

## Main definitions

* `Geometry.SimplicialComplex.orderedSimplices`: the simplices of `K` with `n + 1` vertices, each
  listed in the order of `w`.
* `Submodule.indexClasses`: the A-equivalence classes of those of index `V`.

## Main statements

* `Submodule.exists_latticeIndex_lt_or_eq_image_kuhnCellVertices`: each simplex of the refinement
  either has smaller index than a simplex of `K` whose dilate contains it, or is a canonical cell.
* `Submodule.latticeIndex_le_of_refinement`: the maximal index does not grow.
* `Submodule.latticeIndex_lt_of_refinement`: all indices drop if every simplex of maximal index
  contains a member of `T`.
* `Submodule.indexClasses_ssubset_of_refinement`: the set of classes of maximal index strictly
  decreases if every simplex of one class contains a member of `T`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Theorem 4.19,
  Corollary 4.23 and Lemma 4.24.
-/

public section

open Finset Geometry TauCeti TauCeti.TopologicalCombinatorics
open scoped Pointwise

namespace Geometry.SimplicialComplex

variable {𝕜 E ι : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [DecidableEq E]
  [LinearOrder ι] {K : SimplicialComplex 𝕜 E} {w : ι → E} {n : ℕ}

/-- The simplices of `K` with `n + 1` vertices among the points `w i`, as families of distinct
points listed in the order of the indices. -/
def orderedSimplices (K : SimplicialComplex 𝕜 E) (w : ι → E) (n : ℕ) : Set (Fin (n + 1) → E) :=
  {v | v.Injective ∧ univ.image v ∈ K.faces ∧ ∃ e : Fin (n + 1) → ι, StrictMono e ∧ w ∘ e = v}

/-- A family is an ordered simplex of `K` exactly when it lists the vertices of a face, without
repetition, in the order of their indices. -/
theorem mem_orderedSimplices {v : Fin (n + 1) → E} : v ∈ K.orderedSimplices w n ↔
    v.Injective ∧ univ.image v ∈ K.faces ∧ ∃ e : Fin (n + 1) → ι, StrictMono e ∧ w ∘ e = v :=
  Iff.rfl

/-- An ordered simplex is affinely independent. -/
theorem affineIndependent_of_mem_orderedSimplices {v : Fin (n + 1) → E}
    (hv : v ∈ K.orderedSimplices w n) : AffineIndependent 𝕜 v :=
  let f : Fin (n + 1) ↪ univ.image v :=
    ⟨fun i ↦ ⟨v i, mem_image_of_mem v (mem_univ i)⟩, fun _ _ h ↦ hv.1 (congrArg Subtype.val h)⟩
  (K.indep hv.2.1).comp_embedding f

/-- An ordered simplex has `n + 1` vertices. -/
theorem card_image_of_mem_orderedSimplices {v : Fin (n + 1) → E}
    (hv : v ∈ K.orderedSimplices w n) : #(univ.image v) = n + 1 :=
  (card_image_of_injective _ hv.1).trans (card_fin _)

/-- There are finitely many ordered simplices if there are finitely many indices. -/
theorem finite_orderedSimplices [Finite ι] : (K.orderedSimplices w n).Finite :=
  (Set.finite_range fun e : Fin (n + 1) → ι ↦ w ∘ e).subset fun _ ⟨_, _, e, _, he⟩ ↦ ⟨e, he⟩

/-- Every face with `n + 1` vertices is the set of points of an ordered simplex, if the points `w i`
include the vertices of `K`. -/
theorem exists_mem_orderedSimplices_image_eq (hw : K.vertices ⊆ Set.range w) {s : Finset E}
    (hs : s ∈ K.faces) (hcard : #s = n + 1) : ∃ v ∈ K.orderedSimplices w n, univ.image v = s := by
  choose i hi using fun x : s ↦ hw (mem_vertices_of_mem_faces hs x.property)
  have hinj : i.Injective := fun x y h ↦ Subtype.ext (by rw [← hi x, h, hi y])
  have hc : #(univ.image i) = n + 1 := by simp [card_image_of_injective _ hinj, hcard]
  have himage : univ.image (w ∘ (univ.image i).orderEmbOfFin hc) = s := by
    rw [← image_image, image_orderEmbOfFin_univ, image_image, image_congr (g := (↑)) fun x _ ↦ hi x]
    simp
  have hinjOn := card_image_iff.1 ((congrArg card himage).trans (hcard.trans (card_fin _).symm))
  exact ⟨_, ⟨Set.injOn_univ.1 (coe_univ (α := Fin (n + 1)) ▸ hinjOn), himage.symm ▸ hs, _,
    ((univ.image i).orderEmbOfFin hc).strictMono, rfl⟩, himage⟩

/-- If the points `w i` are distinct, an ordered simplex is determined by its set of points. -/
theorem injOn_image_orderedSimplices (hw : w.Injective) :
    Set.InjOn (univ.image ·) (K.orderedSimplices w n) := by
  rintro _ ⟨-, -, e, he, rfl⟩ _ ⟨-, -, e', he', rfl⟩ h
  have h : Set.range (w ∘ e) = Set.range (w ∘ e') := by
    simpa only [coe_image, coe_univ, Set.image_univ] using congrArg ((↑) : _ → Set E) h
  rw [Set.range_comp, Set.range_comp, hw.image_injective.eq_iff] at h
  rw [(he.range_inj_of_wellFoundedLT he').1 h]

end Geometry.SimplicialComplex

namespace Submodule

variable {E ι κ : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [LinearOrder ι]
  [LinearOrder κ] {L : Submodule ℤ E} {K K' : SimplicialComplex ℝ E} {w : ι → E} {w' : κ → E}
  {n V c : ℕ} {T : Set (Finset E)}

/-- The A-equivalence classes of the simplices of `K` with `n + 1` vertices and index `V`, each
listed in the order of the points `w i`. -/
def indexClasses (L : Submodule ℤ E) (K : SimplicialComplex ℝ E) (w : ι → E) (n V : ℕ) :
    Set (_root_.Quotient (AEquivalent.setoid E n)) :=
  _root_.Quotient.mk _ '' {v ∈ K.orderedSimplices w n | L.latticeIndex (univ.image v) = V}

/-- A class belongs to `indexClasses` exactly when it contains an ordered simplex of index `V`. -/
theorem mem_indexClasses {q : _root_.Quotient (AEquivalent.setoid E n)} :
    q ∈ L.indexClasses K w n V ↔ ∃ v ∈ K.orderedSimplices w n,
      L.latticeIndex (univ.image v) = V ∧ _root_.Quotient.mk _ v = q := by
  simp only [indexClasses, Set.mem_image, Set.mem_sep_iff, and_assoc]

/-- There are finitely many classes of simplices of given index. -/
theorem finite_indexClasses [Finite ι] : (L.indexClasses K w n V).Finite :=
  (SimplicialComplex.finite_orderedSimplices.subset (Set.sep_subset _ _)).image _

/-- There are no classes of index `V` exactly when no simplex with `n + 1` vertices has index
`V`. -/
theorem indexClasses_eq_empty_iff (hw : K.vertices ⊆ Set.range w) :
    L.indexClasses K w n V = ∅ ↔ ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≠ V := by
  refine ⟨fun h s hs hcard hsV ↦ ?_, fun h ↦ Set.eq_empty_of_forall_notMem fun q hq ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := K.exists_mem_orderedSimplices_image_eq hw hs hcard
    exact h.subset (mem_indexClasses.2 ⟨v, hv, hsV, rfl⟩)
  · obtain ⟨v, hv, hvV, -⟩ := mem_indexClasses.1 hq
    exact h _ hv.2.1 (SimplicialComplex.card_image_of_mem_orderedSimplices hv) hvV

omit [Module ℝ E] in
/-- The points of a canonical cell, listed from its last vertex to its first. -/
private theorem image_kuhnCellVertices_eq_image_rev (v : Fin (n + 1) → E)
    (a : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    ((kuhnCellVertices a).image fun x ↦ ∑ i, x i • v i) =
      univ.image fun t : Fin (n + 1) ↦ ∑ i, kuhnVertex a.1 a.2 t.rev i • v i := by
  ext x
  simp only [mem_image, mem_kuhnCellVertices, exists_exists_eq_and, mem_univ, true_and]
  exact Fin.rev_surjective.exists

/-- The canonical cells of the dilates of a simplex have the index of the simplex. -/
private theorem latticeIndex_image_kuhnCellVertices (hK : K.vertices ⊆ L) {v : Fin (n + 1) → E}
    (hv : univ.image v ∈ K.faces) (a : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    L.latticeIndex ((kuhnCellVertices a).image fun x ↦ ∑ i, x i • v i) =
      L.latticeIndex (univ.image v) := by
  have hvL (i : Fin (n + 1)) : v i ∈ L :=
    hK (SimplicialComplex.mem_vertices_of_mem_faces hv (by simp))
  rw [image_kuhnCellVertices_eq_image_rev, (aEquivalent_kuhnVertex v a.1 a.2).latticeIndex_eq
    (vectorSpan_range_le_iff_forall_succ_vsub_castSucc_mem.2 fun i ↦ L.sub_mem (hvL _) (hvL _))]

section Refinement

variable (hw : K.vertices ⊆ Set.range w) (hdim : ∀ s ∈ K.faces, #s ≤ n + 1)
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
  obtain ⟨v, hv, rfl⟩ := K.exists_mem_orderedSimplices_image_eq hw hs
    ((hdim s hs).antisymm (hcard.ge.trans (hle.trans card_image_le)))
  have htv : (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (Set.range v) := by simpa using hts
  refine ⟨v, hv, htv, ?_⟩
  by_cases hT : ∃ F ∈ T, F ⊆ univ.image v
  · exact .inl (hlt _ hs (SimplicialComplex.card_image_of_mem_orderedSimplices hv)
      hT t ht hcard hts)
  · push Not at hT
    exact .inr ⟨hT, hcell v hv hT t ht hcard htv⟩

/-- **Refinements do not raise the maximal index.** In the situation of
`Submodule.exists_latticeIndex_lt_or_eq_image_kuhnCellVertices`, a bound for the indices of the
simplices of `K` with `n + 1` vertices is one for those of `K'`. -/
theorem latticeIndex_le_of_refinement (hK : K.vertices ⊆ L)
    (hV : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≤ V) {t : Finset E} (ht : t ∈ K'.faces)
    (hcard : #t = n + 1) : L.latticeIndex t ≤ V := by
  obtain ⟨v, hv, -, h⟩ := exists_latticeIndex_lt_or_eq_image_kuhnCellVertices hw hdim hsub hlt hcell
    ht hcard
  have hvV := hV _ hv.2.1 (SimplicialComplex.card_image_of_mem_orderedSimplices hv)
  obtain h | ⟨-, a, -, rfl⟩ := h
  · exact h.le.trans hvV
  · rwa [latticeIndex_image_kuhnCellVertices hK hv.2.1]

/-- **All indices drop.** In the situation of
`Submodule.exists_latticeIndex_lt_or_eq_image_kuhnCellVertices`, let `V` bound the indices of the
simplices of `K` with `n + 1` vertices, and let each of those of index `V` contain a member of `T`.
Then the simplices of `K'` with `n + 1` vertices have index smaller than `V`. For prime `V` such a
set `T` is given by `Submodule.exists_subset_faces_latticeIndex_eq_iff_of_prime`. -/
theorem latticeIndex_lt_of_refinement (hK : K.vertices ⊆ L)
    (hV : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≤ V)
    (hT : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s = V → ∃ F ∈ T, F ⊆ s) {t : Finset E}
    (ht : t ∈ K'.faces) (hcard : #t = n + 1) : L.latticeIndex t < V := by
  obtain ⟨v, hv, -, h⟩ := exists_latticeIndex_lt_or_eq_image_kuhnCellVertices hw hdim hsub hlt hcell
    ht hcard
  have hvc := SimplicialComplex.card_image_of_mem_orderedSimplices hv
  obtain h | ⟨hvT, a, -, rfl⟩ := h
  · exact h.trans_le (hV _ hv.2.1 hvc)
  · rw [latticeIndex_image_kuhnCellVertices hK hv.2.1]
    refine (hV _ hv.2.1 hvc).lt_of_ne fun h ↦ ?_
    obtain ⟨F, hF, hFv⟩ := hT _ hv.2.1 hvc h
    exact hvT F hF hFv

/-- **A class of simplices of maximal index disappears.** In the situation of
`Submodule.exists_latticeIndex_lt_or_eq_image_kuhnCellVertices`, let `V` bound the indices of the
simplices of `K` with `n + 1` vertices, let `r` be an ordered simplex of `K` of index `V`, and let
every ordered simplex of `K` that is A-equivalent to `r` contain a member of `T`. Let `w'` be a list
of distinct points, such as the vertices of `K'`, in which the vertices of every canonical cell
appear in the reverse order of the staircase. Then the A-equivalence classes of the simplices of
`K'` with `n + 1` vertices and index `V` are classes of such simplices of `K`, and the class of `r`
is not among them. For `V ≠ 1` such a set `T` is given by
`Submodule.exists_subset_faces_of_latticeIndex_ne_one`. -/
theorem indexClasses_ssubset_of_refinement (hK : K.vertices ⊆ L)
    (hV : ∀ s ∈ K.faces, #s = n + 1 → L.latticeIndex s ≤ V) {r : Fin (n + 1) → E}
    (hr : r ∈ K.orderedSimplices w n) (hrV : L.latticeIndex (univ.image r) = V)
    (hT : ∀ v ∈ K.orderedSimplices w n, AEquivalent r v → ∃ F ∈ T, F ⊆ univ.image v)
    (hw' : w'.Injective)
    (hanti : ∀ v ∈ K.orderedSimplices w n, ∀ a ∈ kuhnCells n c, ∀ i j, i < j → ∀ p q,
      w' p = ∑ l, kuhnVertex a.1 a.2 i l • v l → w' q = ∑ l, kuhnVertex a.1 a.2 j l • v l → q < p) :
    L.indexClasses K' w' n V ⊂ L.indexClasses K w n V := by
  -- A simplex of index `V` of `K'` is A-equivalent to one of `K` containing no member of `T`.
  have key : ∀ u ∈ K'.orderedSimplices w' n, L.latticeIndex (univ.image u) = V →
      ∃ v ∈ K.orderedSimplices w n, L.latticeIndex (univ.image v) = V ∧ AEquivalent v u ∧
        ∀ F ∈ T, ¬F ⊆ univ.image v := by
    intro u hu huV
    obtain ⟨v, hv, -, h | ⟨hvT, a, ha, hua⟩⟩ :=
      exists_latticeIndex_lt_or_eq_image_kuhnCellVertices hw hdim hsub hlt hcell hu.2.1
        (SimplicialComplex.card_image_of_mem_orderedSimplices hu)
    · exact absurd (h.trans_le
        (hV _ hv.2.1 (SimplicialComplex.card_image_of_mem_orderedSimplices hv))) huV.not_lt
    refine ⟨v, hv, by rw [← latticeIndex_image_kuhnCellVertices hK hv.2.1 a, ← hua, huV], ?_, hvT⟩
    rw [image_kuhnCellVertices_eq_image_rev] at hua
    -- Both `u` and the reversed staircase list this cell in the order of `w'`.
    suffices hmem : (fun t : Fin (n + 1) ↦ ∑ i, kuhnVertex a.1 a.2 t.rev i • v i) ∈
        K'.orderedSimplices w' n by
      rw [SimplicialComplex.injOn_image_orderedSimplices hw' hu hmem hua]
      exact aEquivalent_kuhnVertex v a.1 a.2
    obtain ⟨-, huK, e, -, rfl⟩ := id hu
    have hex (t : Fin (n + 1)) : ∃ p, w' p = ∑ i, kuhnVertex a.1 a.2 t.rev i • v i := by
      have : ∑ i, kuhnVertex a.1 a.2 t.rev i • v i ∈ univ.image (w' ∘ e) :=
        hua ▸ mem_image_of_mem _ (mem_univ t)
      obtain ⟨j, -, hj⟩ := mem_image.1 this
      exact ⟨e j, hj⟩
    choose f hf using hex
    have hfm : StrictMono f := fun i j hij ↦
      hanti v hv a ha _ _ (Fin.rev_lt_rev.2 hij) _ _ (hf j) (hf i)
    have hfun : w' ∘ f = fun t : Fin (n + 1) ↦ ∑ i, kuhnVertex a.1 a.2 t.rev i • v i := funext hf
    exact ⟨hfun ▸ hw'.comp hfm.injective, hua ▸ huK, f, hfm, hfun⟩
  refine Set.ssubset_iff_of_subset (fun q hq ↦ ?_) |>.2
    ⟨_, mem_indexClasses.2 ⟨r, hr, hrV, rfl⟩, fun hq ↦ ?_⟩
  · obtain ⟨u, hu, huV, rfl⟩ := mem_indexClasses.1 hq
    obtain ⟨v, hv, hvV, hvu, -⟩ := key u hu huV
    exact mem_indexClasses.2 ⟨v, hv, hvV, AEquivalent.quotientMk_eq_iff.2 hvu⟩
  · obtain ⟨u, hu, huV, hur⟩ := mem_indexClasses.1 hq
    obtain ⟨v, hv, -, hvu, hvT⟩ := key u hu huV
    obtain ⟨F, hF, hFv⟩ := hT v hv ((AEquivalent.quotientMk_eq_iff.1 hur).symm.trans hvu.symm)
    exact hvT F hF hFv

end Refinement

end Submodule
