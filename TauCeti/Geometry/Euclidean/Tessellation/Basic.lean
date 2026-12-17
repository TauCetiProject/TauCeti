/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl

/-!
# Tessellations and their faces

A *tessellation* (or mosaic) of `ℝ^d` is a locally finite set of compact convex cells with nonempty
interiors that cover the space and have pairwise disjoint interiors. The cells are nonempty compact
sets. The `k`-faces of a convex set are its nonempty exposed subsets whose affine hull has dimension
`k`, and the `k`-faces of a tessellation are those of its cells. The definitions make sense in every
real topological vector space, and are stated there; `d` becomes the dimension of the space.

The main theorem is that the cells are polytopes. A cell `K` meets only finitely many other cells
near `K`. Each of them is separated from `K` by a hyperplane, and these hyperplanes cut out `K`: the
open polyhedron on the side of `K` is connected, and near `K` it is covered by `K` alone.

## Main definitions

* `TauCeti.IsTessellation T`: the set `T` of nonempty compact sets is a tessellation.
* `TauCeti.faces K k`, `TauCeti.tessFaces T k`: the `k`-faces of a set and of a tessellation.
* `TauCeti.IsFaceToFace T`: two cells that meet do so in a common face.
* `TauCeti.incidence T F k`: the number of `k`-faces of `T` containing `F` or contained in `F`.
* `TauCeti.IsNormal T`: `T` is face-to-face, and every `k`-face lies in exactly `d - k + 1` cells.
* `TauCeti.translate x K`: the translate `K + x` of a nonempty compact set.

## Main results

* `TauCeti.IsTessellation.eq_of_mem_interior`: an interior point of a cell lies in no other cell.
* `TauCeti.IsTessellation.isConvexPolyhedron`, `TauCeti.IsTessellation.exists_finset_eq_convexHull`:
  every cell is a convex polyhedron, and it is the convex hull of finitely many points.
* `TauCeti.mem_faces_finrank_iff`, `TauCeti.IsTessellation.tessFaces_finrank`: a compact convex set
  with nonempty interior is its only face of full dimension, so the full-dimensional faces of a
  tessellation are its cells.
* `TauCeti.IsTessellation.incidence_finrank`, `TauCeti.IsTessellation.isNormal_iff`: for a face `F`
  of a tessellation, `incidence T F d` is the number of cells containing `F`.
* `TauCeti.IsTessellation.image_translate`: the translate of a tessellation is a tessellation.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Definition 10.1.1
  and Lemma 10.1.1, p. 446, face-to-face mosaics, p. 447, and normal mosaics, p. 448.
-/

public section

open Module Set Topology TopologicalSpace
open scoped Pointwise

namespace TauCeti

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {T : Set (NonemptyCompacts E)} {F K L : NonemptyCompacts E} {S : Set E} {k : ℕ} {x y : E}

/-- A **tessellation**: a locally finite set of compact convex cells with nonempty interiors that
cover the space and have pairwise disjoint interiors. -/
def IsTessellation (T : Set (NonemptyCompacts E)) : Prop :=
  (∀ K ∈ T, Convex ℝ (K : Set E) ∧ (interior (K : Set E)).Nonempty) ∧
    (⋃ K ∈ T, (K : Set E)) = univ ∧
    (∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint (interior (K : Set E)) (interior (L : Set E))) ∧
    ∀ C : Set E, IsCompact C → {K ∈ T | ((K : Set E) ∩ C).Nonempty}.Finite

/-- The conditions that define a tessellation. -/
theorem isTessellation_iff :
    IsTessellation T ↔
      (∀ K ∈ T, Convex ℝ (K : Set E) ∧ (interior (K : Set E)).Nonempty) ∧
        (⋃ K ∈ T, (K : Set E)) = univ ∧
        (∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint (interior (K : Set E)) (interior (L : Set E))) ∧
        ∀ C : Set E, IsCompact C → {K ∈ T | ((K : Set E) ∩ C).Nonempty}.Finite := Iff.rfl

namespace IsTessellation

/-- The cells of a tessellation are convex. -/
theorem convex (hT : IsTessellation T) (hK : K ∈ T) : Convex ℝ (K : Set E) :=
  ((isTessellation_iff.1 hT).1 K hK).1

/-- The cells of a tessellation have nonempty interiors. -/
theorem nonempty_interior (hT : IsTessellation T) (hK : K ∈ T) :
    (interior (K : Set E)).Nonempty :=
  ((isTessellation_iff.1 hT).1 K hK).2

/-- The cells of a tessellation cover the space. -/
theorem iUnion_eq_univ (hT : IsTessellation T) : ⋃ K ∈ T, (K : Set E) = univ :=
  (isTessellation_iff.1 hT).2.1

/-- Every point lies in a cell of a tessellation. -/
theorem exists_mem (hT : IsTessellation T) (x : E) : ∃ K ∈ T, x ∈ K := by
  have hx : x ∈ ⋃ K ∈ T, (K : Set E) := by rw [hT.iUnion_eq_univ]; exact mem_univ x
  simpa only [mem_iUnion₂, SetLike.mem_coe, exists_prop] using hx

/-- The interiors of distinct cells of a tessellation are disjoint. -/
theorem disjoint_interior (hT : IsTessellation T) (hK : K ∈ T) (hL : L ∈ T) (h : K ≠ L) :
    Disjoint (interior (K : Set E)) (interior (L : Set E)) :=
  (isTessellation_iff.1 hT).2.2.1 K hK L hL h

/-- A tessellation is locally finite: only finitely many cells hit a given compact set. -/
theorem finite_inter_nonempty (hT : IsTessellation T) {C : Set E} (hC : IsCompact C) :
    {K ∈ T | ((K : Set E) ∩ C).Nonempty}.Finite :=
  (isTessellation_iff.1 hT).2.2.2 C hC

end IsTessellation

/-- The **`k`-faces** of a set `S`, in particular of a convex set: its nonempty compact exposed
subsets whose affine hull has dimension `k`. -/
def faces (S : Set E) (k : ℕ) : Set (NonemptyCompacts E) :=
  {F | IsExposed ℝ S (F : Set E) ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = k}

/-- A nonempty compact set is a `k`-face of `S` exactly when it is an exposed subset of `S` whose
affine hull has dimension `k`. -/
@[simp]
theorem mem_faces :
    F ∈ faces S k ↔ IsExposed ℝ S (F : Set E) ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = k := Iff.rfl

/-- The **`k`-faces** of a tessellation: the `k`-faces of its cells. -/
def tessFaces (T : Set (NonemptyCompacts E)) (k : ℕ) : Set (NonemptyCompacts E) :=
  {F | ∃ K ∈ T, F ∈ faces (K : Set E) k}

/-- A nonempty compact set is a `k`-face of `T` exactly when it is a `k`-face of a cell of `T`. -/
@[simp]
theorem mem_tessFaces : F ∈ tessFaces T k ↔ ∃ K ∈ T, F ∈ faces (K : Set E) k := Iff.rfl

/-- A set of cells is **face-to-face** when two cells meet, if at all, in a common face. -/
def IsFaceToFace (T : Set (NonemptyCompacts E)) : Prop :=
  ∀ K ∈ T, ∀ L ∈ T, ((K : Set E) ∩ L).Nonempty →
    IsExposed ℝ (K : Set E) (K ∩ L) ∧ IsExposed ℝ (L : Set E) (K ∩ L)

/-- A set of cells is face-to-face exactly when the intersection of any two of its cells is an
exposed subset of the first; the empty intersection is an exposed subset of every set. -/
theorem isFaceToFace_iff :
    IsFaceToFace T ↔ ∀ K ∈ T, ∀ L ∈ T, IsExposed ℝ (K : Set E) (K ∩ L : Set E) :=
  -- IsExposed takes nonemptiness of the intersection as its first proof argument.
  ⟨fun h K hK L hL hne ↦ (h K hK L hL hne).1 hne,
    fun h K hK L hL _ ↦ ⟨h K hK L hL, inter_comm (L : Set E) K ▸ h L hL K hK⟩⟩

/-- The number of `k`-faces of `T` incident with `F`: those containing `F` or contained in `F`. -/
noncomputable def incidence (T : Set (NonemptyCompacts E)) (F : NonemptyCompacts E) (k : ℕ) : ℕ∞ :=
  {G | G ∈ tessFaces T k ∧ ((G : Set E) ⊆ F ∨ (F : Set E) ⊆ G)}.encard

/-- The defining formula of the incidence number. -/
theorem incidence_def (T : Set (NonemptyCompacts E)) (F : NonemptyCompacts E) (k : ℕ) :
    incidence T F k = {G | G ∈ tessFaces T k ∧ ((G : Set E) ⊆ F ∨ (F : Set E) ⊆ G)}.encard :=
  (rfl)

/-- A set of cells in a space of dimension `d` is **normal** when it is face-to-face and, for every
`k ≤ d`, every `k`-face is incident with exactly `d - k + 1` faces of dimension `d`. For a
tessellation these are the cells containing the `k`-face, see
`TauCeti.IsTessellation.isNormal_iff`. -/
def IsNormal (T : Set (NonemptyCompacts E)) : Prop :=
  IsFaceToFace T ∧
    ∀ k ≤ finrank ℝ E, ∀ F ∈ tessFaces T k,
      incidence T F (finrank ℝ E) = (finrank ℝ E - k + 1 : ℕ)

/-- The conditions that define a normal set of cells. -/
theorem isNormal_def :
    IsNormal T ↔ IsFaceToFace T ∧
      ∀ k ≤ finrank ℝ E, ∀ F ∈ tessFaces T k,
        incidence T F (finrank ℝ E) = (finrank ℝ E - k + 1 : ℕ) := Iff.rfl

/-- A normal set of cells is face-to-face. -/
theorem IsNormal.isFaceToFace (hT : IsNormal T) : IsFaceToFace T :=
  (isNormal_def.1 hT).1

end Definitions

section Translate

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
  {K : NonemptyCompacts E} {x y : E}

/-- The translate `K + x` of a nonempty compact set. -/
def translate (x : E) (K : NonemptyCompacts E) : NonemptyCompacts E :=
  K.map (· + x) (continuous_add_const x)

/-- The translate is the image under `y ↦ y + x`. -/
theorem translate_def (x : E) (K : NonemptyCompacts E) :
    translate x K = K.map (· + x) (continuous_add_const x) := (rfl)

/-- The carrier of a translate is the translate of the carrier. -/
@[simp]
theorem coe_translate (x : E) (K : NonemptyCompacts E) :
    (translate x K : Set E) = x +ᵥ (K : Set E) := by
  simp only [translate_def, NonemptyCompacts.coe_map, ← image_vadd, vadd_eq_add, add_comm x]

/-- A point lies in `K + x` exactly when its difference with `x` lies in `K`. -/
@[simp]
theorem mem_translate : y ∈ translate x K ↔ y - x ∈ K := by
  simp [← SetLike.mem_coe, mem_vadd_set_iff_neg_vadd_mem, neg_add_eq_sub]

/-- Translation by zero is the identity. -/
@[simp]
theorem translate_zero (K : NonemptyCompacts E) : translate 0 K = K :=
  NonemptyCompacts.ext (by simp)

/-- Successive translations add up. -/
@[simp]
theorem translate_translate (x y : E) (K : NonemptyCompacts E) :
    translate x (translate y K) = translate (x + y) K :=
  NonemptyCompacts.ext (by simp only [coe_translate, vadd_vadd])

/-- Translation by a fixed vector is injective on nonempty compact sets. -/
theorem translate_injective (x : E) : Function.Injective (translate x) :=
  Function.LeftInverse.injective (g := translate (-x)) fun K ↦ by simp

end Translate

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {T : Set (NonemptyCompacts E)} {F K L : NonemptyCompacts E} {k : ℕ} {x : E}

/-- The faces of a translate are the translates of the faces. -/
theorem translate_mem_faces_iff :
    translate x F ∈ faces (x +ᵥ (K : Set E)) k ↔ F ∈ faces (K : Set E) k := by
  have h (v : E) {A B : Set E} (hAB : IsExposed ℝ A B) : IsExposed ℝ (v +ᵥ A) (v +ᵥ B) :=
    hAB.image_continuousAffineEquiv (ContinuousAffineEquiv.constVAdd ℝ E v)
  have hspan : vectorSpan ℝ (translate x F : Set E) = vectorSpan ℝ (F : Set E) := by
    rw [coe_translate, vectorSpan_vadd]
  rw [mem_faces, mem_faces, hspan, coe_translate]
  refine and_congr_left fun _ ↦ ⟨fun hF ↦ ?_, h x⟩
  simpa only [neg_vadd_vadd] using h (-x) hF

/-- Translating all cells preserves membership of the correspondingly translated face. -/
theorem translate_mem_tessFaces_iff :
    translate x F ∈ tessFaces (translate x '' T) k ↔ F ∈ tessFaces T k := by
  simp only [mem_tessFaces, Set.exists_mem_image, coe_translate, translate_mem_faces_iff]

namespace IsTessellation

/-- The translates of the cells of a tessellation by a fixed vector form a tessellation. -/
theorem image_translate (hT : IsTessellation T) (x : E) : IsTessellation (translate x '' T) := by
  refine isTessellation_iff.2 ⟨?_, ?_, ?_, fun C hC ↦ ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    rw [coe_translate, interior_vadd]
    exact ⟨(hT.convex hK).vadd x, (hT.nonempty_interior hK).vadd_set⟩
  · refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨K, hK, hy⟩ := hT.exists_mem (y - x)
    exact mem_biUnion (mem_image_of_mem _ hK) (mem_translate.2 hy)
  · rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩ hne
    simp only [coe_translate, interior_vadd]
    exact disjoint_vadd_set.2 (hT.disjoint_interior hK hL (ne_of_apply_ne _ hne))
  · refine ((hT.finite_inter_nonempty (hC.vadd (-x))).image (translate x)).subset ?_
    rintro _ ⟨⟨K, hK, rfl⟩, y, hy, hyC⟩
    refine mem_image_of_mem _ ⟨hK, y - x, mem_translate.1 hy, ?_⟩
    exact ⟨y, hyC, by simp [neg_add_eq_sub]⟩

variable [ContinuousSMul ℝ E]

/-- An interior point of a cell of a tessellation lies in no other cell. -/
theorem eq_of_mem_interior (hT : IsTessellation T) (hK : K ∈ T) (hL : L ∈ T)
    (hxK : x ∈ interior (K : Set E)) (hxL : x ∈ L) : K = L := by
  by_contra hne
  have hx : x ∈ closure (interior (L : Set E)) := by
    rw [(hT.convex hL).closure_interior_eq_closure_of_nonempty_interior (hT.nonempty_interior hL)]
    exact subset_closure hxL
  obtain ⟨y, hyK, hyL⟩ := mem_closure_iff.1 hx _ isOpen_interior hxK
  exact (hT.disjoint_interior hK hL hne).notMem_of_mem_left hyK hyL

/-- Two cells of a tessellation, one of which contains the other, are equal. -/
theorem eq_of_subset (hT : IsTessellation T) (hK : K ∈ T) (hL : L ∈ T)
    (h : (K : Set E) ⊆ L) : K = L := by
  obtain ⟨x, hx⟩ := hT.nonempty_interior hK
  exact hT.eq_of_mem_interior hK hL hx (h (interior_subset hx))

/-- Two distinct cells of a tessellation are separated by a closed hyperplane which the interior of
the first does not meet. -/
theorem exists_lt_and_le (hT : IsTessellation T) (hK : K ∈ T) (hL : L ∈ T) (hne : K ≠ L) :
    ∃ (f : StrongDual ℝ E) (u : ℝ), (∀ a ∈ interior (K : Set E), f a < u) ∧
      ∀ b ∈ L, u ≤ f b :=
  geometric_hahn_banach_open (hT.convex hK).interior isOpen_interior (hT.convex hL)
    (disjoint_left.2 fun _ ha hb ↦ hne (hT.eq_of_mem_interior hK hL ha hb))

/-- **Cells are polyhedra.** Every cell of a tessellation is the set of solutions of finitely many
affine inequalities. Since the cells are compact with nonempty interiors, a Hausdorff space with a
tessellation is finite-dimensional. -/
theorem isConvexPolyhedron [T2Space E] (hT : IsTessellation T) (hK : K ∈ T) :
    IsConvexPolyhedron (K : Set E) := by
  obtain ⟨x, hx⟩ := hT.nonempty_interior hK
  have : LocallyCompactSpace E :=
    K.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup (mem_interior_iff_mem_nhds.1 hx)
  -- Near `K`, in the compact neighbourhood `B`, there are finitely many other cells `L`.
  obtain ⟨B, hB, hKB⟩ := exists_compact_superset K.isCompact
  let N := {L ∈ T | ((L : Set E) ∩ B).Nonempty ∧ L ≠ K}
  have : Finite N := ((hT.finite_inter_nonempty hB).subset
    fun L (hL : L ∈ N) ↦ ⟨hL.1, hL.2.1⟩).to_subtype
  choose f u hfK hfL using fun L : N ↦
    hT.exists_lt_and_le hK L.property.1 L.property.2.2.symm
  let P := {x | ∀ L, f L x < u L}
  have hPc : Convex ℝ P := by
    simp only [P, ofPred_forall]
    exact convex_iInter fun L ↦ convex_halfSpace_lt (f L).isLinear (u L)
  have hPo : IsOpen P := by
    simp only [P, ofPred_forall]
    exact isOpen_iInter_of_finite fun L ↦ isOpen_lt (f L).continuous continuous_const
  -- A point of `P` in `B` lies in some cell, which can only be `K`.
  have hPB : P ∩ B ⊆ K := fun y hy ↦ by
    obtain ⟨L, hL, hyL⟩ := hT.exists_mem y
    by_cases hLK : L = K
    · exact hLK ▸ hyL
    · exact absurd (hy.1 ⟨L, hL, ⟨y, hyL, hy.2⟩, hLK⟩) (hfL _ y hyL).not_gt
  -- Hence `K ∩ P` is open in the connected set `P`, and it is closed, so `P` lies in `K`.
  have hPK : P ⊆ interior (K : Set E) := by
    refine hPc.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨x, fun L ↦ hfK L x hx, hx⟩ fun y ⟨hyK, hyP⟩ ↦ ?_
    have hyB := hKB (closure_minimal interior_subset K.isCompact.isClosed hyK)
    exact interior_maximal ((inter_subset_inter_right P interior_subset).trans hPB)
      (hPo.inter isOpen_interior) ⟨hyP, hyB⟩
  -- The closed half-spaces have the same intersection as the open ones, up to closure.
  have hK' : (K : Set E) = {y | ∀ L, ((f L).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E (u L)) y ≤ 0} := by
    refine Subset.antisymm (fun y hy L ↦ ?_) fun y hy ↦ ?_
    · have hcl : closure (interior (K : Set E)) ⊆ {y | f L y ≤ u L} :=
        closure_minimal (fun z hz ↦ (hfK L z hz).le) (isClosed_le (f L).continuous continuous_const)
      rw [(hT.convex hK).closure_interior_eq_closure_of_nonempty_interior ⟨x, hx⟩] at hcl
      exact sub_nonpos.2 (hcl (subset_closure hy))
    · refine K.isCompact.isClosed.closure_subset_iff.2 (fun z hz ↦ interior_subset (hPK fun L ↦ ?_))
        (segment_subset_closure_openSegment (right_mem_segment ℝ x y))
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      calc f L (a • x + b • y) = a * f L x + b * f L y := by simp
        _ < a * u L + b * u L := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (hfK L x hx) ha)
          (mul_le_mul_of_nonneg_left (sub_nonpos.1 (hy L)) hb.le)
        _ = u L := by rw [← add_mul, hab, one_mul]
  rw [hK']
  exact isConvexPolyhedron_setOf_forall _

end IsTessellation

end VectorSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Set (NonemptyCompacts E)} {F K : NonemptyCompacts E} {k : ℕ}

private theorem finiteDimensional_of_cell_interior (hK : (interior (K : Set E)).Nonempty) :
    FiniteDimensional ℝ E := by
  obtain ⟨x, hx⟩ := hK
  exact .of_totallyBounded_nhds ℝ (mem_interior_iff_mem_nhds.1 hx) K.isCompact.totallyBounded

/-- **Cells are polytopes.** Every cell of a tessellation of a real normed space, which is then
finite-dimensional, is the convex hull of finitely many points. -/
theorem IsTessellation.exists_finset_eq_convexHull (hT : IsTessellation T) (hK : K ∈ T) :
    ∃ s : Finset E, (K : Set E) = convexHull ℝ (s : Set E) := by
  have := finiteDimensional_of_cell_interior (hT.nonempty_interior hK)
  exact isConvexPolyhedron_and_isBounded_iff_convexHull.1
    ⟨hT.isConvexPolyhedron hK, K.isCompact.isBounded⟩

/-- A nonempty compact set with nonempty interior is its only face of full dimension. -/
theorem mem_faces_finrank_iff (hK : (interior (K : Set E)).Nonempty) :
    F ∈ faces (K : Set E) (finrank ℝ E) ↔ F = K := by
  have := finiteDimensional_of_cell_interior hK
  have hdim : finrank ℝ (vectorSpan ℝ (K : Set E)) = finrank ℝ E := by
    rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E
      (affineSpan_eq_top_of_nonempty_interior (hK.mono (interior_mono (subset_convexHull ℝ _)))),
      finrank_top]
  refine ⟨fun hF ↦ ?_, by rintro rfl; exact mem_faces.2 ⟨.refl _, hdim⟩⟩
  rw [mem_faces] at hF
  exact NonemptyCompacts.ext
    (hF.1.eq_of_finrank_vectorSpan_eq F.nonempty (hF.2.trans hdim.symm))

namespace IsTessellation

/-- The full-dimensional faces of a tessellation are its cells. -/
theorem tessFaces_finrank (hT : IsTessellation T) : tessFaces T (finrank ℝ E) = T := by
  ext F
  rw [mem_tessFaces]
  constructor
  · rintro ⟨K, hK, hF⟩
    exact (mem_faces_finrank_iff (hT.nonempty_interior hK)).1 hF ▸ hK
  · exact fun hF ↦ ⟨F, hF, (mem_faces_finrank_iff (hT.nonempty_interior hF)).2 rfl⟩

/-- For a face `F` of a tessellation, the number of incident full-dimensional faces is the number of
cells containing `F`. -/
theorem incidence_finrank (hT : IsTessellation T) (hF : F ∈ tessFaces T k) :
    incidence T F (finrank ℝ E) = {K ∈ T | (F : Set E) ⊆ K}.encard := by
  obtain ⟨K, hK, hFK⟩ := mem_tessFaces.1 hF
  rw [incidence_def, hT.tessFaces_finrank]
  congr 1
  ext L
  refine and_congr_right fun hL ↦ ⟨fun h ↦ h.elim (fun hLF ↦ ?_) id, Or.inr⟩
  -- A cell contained in a face of the cell `K` is `K`.
  have hFK' := (mem_faces.1 hFK).1.subset
  exact hT.eq_of_subset hL hK (hLF.trans hFK') ▸ hFK'

/-- A tessellation of a space of dimension `d` is normal exactly when it is face-to-face and, for
every `k ≤ d`, every `k`-face lies in exactly `d - k + 1` cells. -/
theorem isNormal_iff (hT : IsTessellation T) :
    IsNormal T ↔ IsFaceToFace T ∧
      ∀ k ≤ finrank ℝ E, ∀ F ∈ tessFaces T k,
        {K ∈ T | (F : Set E) ⊆ K}.encard = (finrank ℝ E - k + 1 : ℕ) := by
  rw [isNormal_def]
  refine and_congr_right fun _ ↦ forall₄_congr fun k _ F hF ↦ ?_
  rw [hT.incidence_finrank hF]

end IsTessellation

end NormedSpace

end TauCeti
