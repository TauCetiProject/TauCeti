/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Hausdorff
public import TauCeti.Topology.CWComplex.Classical.Normal
import Mathlib.Data.Set.Finite.List
import TauCeti.Topology.CWComplex.Classical.CompactSupport
import TauCeti.Topology.CWComplex.Classical.OpenCells
import TauCeti.Topology.PiCurry

/-!
# The CW structure of the James reduced product

For a Hausdorff CW complex pointed at a zero-cell, the James reduced product has one cell for
each list of cells of the original complex that excludes the basepoint cell. A characteristic
map applies the characteristic maps of the constituent cells coordinatewise and reduces the
resulting word. Its dimension is the sum of the dimensions of its constituents, and the
word-length stages are subcomplexes. These are the cell structures used to study the
connectivity of the inclusions of the stages and the attaching maps of the James filtration.

The weak topology is verified on continuous families of words parametrized by compact Hausdorff
spaces. The letters in such a family lie in a compact subset of the original CW complex, which
meets only finitely many open cells. Since the word length is bounded, the family meets only
finitely many cells of the James reduced product.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~Hatcher/AT/ATch3.pdf),
  Section 3.2, p. 224.
* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
-/

public section

noncomputable section

open Set Topology Metric
open Topology.RelCWComplex hiding map
open scoped BigOperators

namespace TauCeti.JamesReducedProduct

universe u

variable (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] (x₀ : X)

local notation "Cells" => (Σ n, cell (univ : Set X) n)

/-- An ordered list of cells of the pointed complex, excluding the cell of the basepoint. -/
abbrev CellWord :=
  List {a : Cells // x₀ ∉ openCell a.fst a.snd}

variable {X x₀}

/-- The dimension of a word of cells is the sum of the dimensions of its constituent cells. -/
def CellWord.dimension (c : CellWord X x₀) : ℕ :=
  ∑ i : Fin c.length, c[i].val.fst

/-- The dimension is the sum over the positions in the word. -/
theorem CellWord.dimension_eq_sum (c : CellWord X x₀) :
    c.dimension = ∑ i : Fin c.length, c[i].val.fst :=
  (rfl)

private theorem exists_pointCell (x : {x : X // x ≠ x₀})
    (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a) :
    ∃ a : {a : Cells // x₀ ∉ openCell a.fst a.snd}, (x : X) ∈ openCell a.val.fst a.val.snd := by
  classical
  have he : ∃ a : Cells, (x : X) ∈ openCell a.fst a.snd := by
    have hx : (x : X) ∈ ⋃ (n : ℕ) (i : cell (univ : Set X) n), openCell n i := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      trivial
    obtain ⟨n, i, hi⟩ := mem_iUnion₂.1 hx
    exact ⟨⟨n, i⟩, hi⟩
  obtain ⟨a, ha⟩ := he
  refine ⟨⟨a, fun h => x.property ?_⟩, ha⟩
  obtain ⟨i, hi⟩ := h₀
  have heq : a = (⟨0, i⟩ : Cells) := by
    by_contra hne
    exact (disjoint_left.1 (disjoint_openCell_of_ne hne)) h hi
  have hx := ha
  rw [heq, openCell_zero_eq_singleton, mem_singleton_iff] at hx
  rw [openCell_zero_eq_singleton, mem_singleton_iff] at hi
  exact hx.trans hi.symm

private def pointCell (x : {x : X // x ≠ x₀})
    (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a) :
    {a : Cells // x₀ ∉ openCell a.fst a.snd} :=
  (exists_pointCell x h₀).choose

private theorem mem_openCell_pointCell (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a)
    (x : {x : X // x ≠ x₀}) :
    (x : X) ∈ openCell (pointCell x h₀).val.fst (pointCell x h₀).val.snd :=
  (exists_pointCell x h₀).choose_spec

private theorem pointCell_val_eq_of_mem_openCell
    (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a)
    {x : {x : X // x ≠ x₀}} {a : Cells}
    (ha : (x : X) ∈ openCell a.fst a.snd) : (pointCell x h₀).val = a := by
  by_contra hne
  exact disjoint_left.1 (disjoint_openCell_of_ne hne) (mem_openCell_pointCell h₀ x) ha

private def cellWord (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a)
    (w : JamesReducedProduct X x₀) : CellWord X x₀ :=
  (freeMonoidEquiv X x₀ w).toList.map (fun x => pointCell x h₀)

private theorem length_cellWord (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a)
    (w : JamesReducedProduct X x₀) : (cellWord h₀ w).length = length w := by
  simp [cellWord]

private theorem cellWord_mk_of_mem (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a)
    (c : CellWord X x₀) (v : Fin c.length → X)
    (hv : ∀ i, v i ∈ openCell c[i].val.fst c[i].val.snd) :
    cellWord h₀ (mk v) = c := by
  have hv₀ (i : Fin c.length) : v i ≠ x₀ :=
    fun h => c[i].property (by simpa only [h] using hv i)
  rw [cellWord, freeMonoidEquiv_mk_coe (fun i => ⟨v i, hv₀ i⟩), FreeMonoid.toList_ofList,
    List.map_ofFn]
  exact (congrArg List.ofFn (funext fun i =>
    Subtype.ext (pointCell_val_eq_of_mem_openCell h₀ (x := ⟨v i, hv₀ i⟩)
      (a := c[i].val) (hv i)))).trans
    (List.ofFn_get c)

private theorem exists_mk_of_cellWord
    (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a) (w : JamesReducedProduct X x₀) :
    ∃ v : Fin (cellWord h₀ w).length → X, mk v = w ∧
      ∀ i, v i ∈ openCell (cellWord h₀ w)[i].val.fst (cellWord h₀ w)[i].val.snd := by
  let l := (freeMonoidEquiv X x₀ w).toList
  have hl : (cellWord h₀ w).length = l.length := List.length_map _
  let v (i : Fin (cellWord h₀ w).length) := l.get (Fin.cast hl i)
  refine ⟨fun i => (v i : X), (freeMonoidEquiv X x₀).injective ?_, fun i => ?_⟩
  · rw [freeMonoidEquiv_mk_coe]
    have hv : List.ofFn v = l := by
      simpa only [v, List.ofFn_get] using (List.ofFn_congr hl.symm l.get).symm
    rw [hv, FreeMonoid.ofList_toList]
  · have hget : (cellWord h₀ w)[i] = pointCell (v i) h₀ :=
      List.getElem_map (fun x => pointCell x h₀) (l := l) (i := i.val)
    rw [hget]
    exact mem_openCell_pointCell h₀ (v i)

private def coordinateEquiv (c : CellWord X x₀) :
    Fin c.dimension ≃ Σ i : Fin c.length, Fin c[i].val.fst :=
  (Fintype.equivFinOfCardEq (by simp [CellWord.dimension])).symm

private def coordinates (c : CellWord X x₀) :
    (Fin c.dimension → ℝ) ≃ₜ ∀ i : Fin c.length, Fin c[i].val.fst → ℝ :=
  (piSigmaConstHomeomorph ℝ (coordinateEquiv c).symm).symm

private theorem mem_ball_coordinates (c : CellWord X x₀) (z : Fin c.dimension → ℝ) :
    z ∈ ball 0 1 ↔ ∀ i, coordinates c z i ∈ ball 0 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, coordinates,
    piSigmaConstHomeomorph_symm_apply]
  exact ⟨fun h i j => h _, fun h i => by
    simpa only [Sigma.eta, Equiv.symm_apply_apply] using
      h ((coordinateEquiv c) i).fst ((coordinateEquiv c) i).snd⟩

private theorem mem_closedBall_coordinates (c : CellWord X x₀) (z : Fin c.dimension → ℝ) :
    z ∈ closedBall 0 1 ↔ ∀ i, coordinates c z i ∈ closedBall 0 1 := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, coordinates,
    piSigmaConstHomeomorph_symm_apply]
  exact ⟨fun h i j => h _, fun h i => by
    simpa only [Sigma.eta, Equiv.symm_apply_apply] using
      h ((coordinateEquiv c) i).fst ((coordinateEquiv c) i).snd⟩

private def letters (c : CellWord X x₀) (z : Fin c.dimension → ℝ) (i : Fin c.length) : X :=
  RelCWComplex.map c[i].val.fst c[i].val.snd (coordinates c z i)

private def wordMap (c : CellWord X x₀) (z : Fin c.dimension → ℝ) :
    JamesReducedProduct X x₀ :=
  mk (letters c z)

private theorem letters_mem_openCell (c : CellWord X x₀) {z : Fin c.dimension → ℝ}
    (hz : z ∈ ball 0 1) (i : Fin c.length) :
    letters c z i ∈ openCell c[i].val.fst c[i].val.snd :=
  mem_image_of_mem _ ((mem_ball_coordinates c z).1 hz i)

private theorem letters_mem_closedCell (c : CellWord X x₀) {z : Fin c.dimension → ℝ}
    (hz : z ∈ closedBall 0 1) (i : Fin c.length) :
    letters c z i ∈ closedCell c[i].val.fst c[i].val.snd :=
  mem_image_of_mem _ ((mem_closedBall_coordinates c z).1 hz i)

private theorem wordMap_injOn_ball (c : CellWord X x₀) : InjOn (wordMap c) (ball 0 1) := by
  intro z hz z' hz' h
  have hletters : letters c z = letters c z' :=
    mk_injOn (x₀ := x₀) (x₁ := letters c z) (x₂ := letters c z')
      (fun i hi => c[i].property (by simpa only [hi] using letters_mem_openCell c hz i))
      (fun i hi => c[i].property (by simpa only [hi] using letters_mem_openCell c hz' i)) h
  apply (coordinates c).injective
  funext i
  have hinj := (RelCWComplex.map c[i].val.fst c[i].val.snd).injOn
  rw [source_eq] at hinj
  exact hinj ((mem_ball_coordinates c z).1 hz i) ((mem_ball_coordinates c z').1 hz' i)
    (congrFun hletters i)

private theorem continuousOn_wordMap (c : CellWord X x₀) :
    ContinuousOn (wordMap c) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let : CompactSpace (closedBall (0 : Fin c.dimension → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  apply continuous_mk
  rw [continuous_pi_iff]
  intro i
  exact (RelCWComplex.continuousOn c[i].val.fst c[i].val.snd).comp_continuous
    ((continuous_apply i).comp ((coordinates c).continuous.comp continuous_subtypeVal))
    (fun z => (mem_closedBall_coordinates c z).1 z.property i)

private theorem image_wordMap_pi (c : CellWord X x₀) {A : Set (Fin c.dimension → ℝ)}
    (B : ∀ i : Fin c.length, Set (Fin c[i].val.fst → ℝ))
    (hA : coordinates c ⁻¹' univ.pi B = A) :
    wordMap c '' A =
      mk '' (univ.pi fun i => RelCWComplex.map c[i].val.fst c[i].val.snd '' B i) := by
  have hB : coordinates c '' A = univ.pi B := by
    rw [← hA, (coordinates c).surjective.image_preimage]
  rw [← piMap_image_univ_pi, ← hB, ← image_comp, ← image_comp]
  rfl

private theorem image_wordMap_ball (c : CellWord X x₀) :
    wordMap c '' ball 0 1 = mk '' (univ.pi fun i => openCell c[i].val.fst c[i].val.snd) := by
  refine image_wordMap_pi c (fun _ => ball 0 1) ?_
  ext z
  simpa only [mem_preimage, mem_univ_pi] using (mem_ball_coordinates c z).symm

private theorem mem_image_wordMap_ball_iff
    (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a)
    (c : CellWord X x₀) (w : JamesReducedProduct X x₀) :
    w ∈ wordMap c '' ball 0 1 ↔ cellWord h₀ w = c := by
  rw [image_wordMap_ball]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact cellWord_mk_of_mem h₀ c v fun i => hv i (mem_univ i)
  · rintro rfl
    obtain ⟨v, hv, hmem⟩ := exists_mk_of_cellWord h₀ w
    exact ⟨v, fun i _ => hmem i, hv⟩

/-! ### Dimensions and closure finiteness -/

variable (h₀ : ∃ a : cell (univ : Set X) 0, x₀ ∈ openCell 0 a)

private def pointDimension (x : X) : ℕ :=
  open Classical in
  if h : x ≠ x₀ then (pointCell ⟨x, h⟩ h₀).val.fst else 0

private theorem pointDimension_eq_of_mem_openCell {n : ℕ} {i : cell (univ : Set X) n} {x : X}
    (hx : x ∈ openCell n i) : pointDimension h₀ x = n := by
  classical
  by_cases h : x = x₀
  · subst x
    obtain ⟨i₀, hi₀⟩ := h₀
    have heq : (⟨0, i₀⟩ : Cells) = ⟨n, i⟩ := by
      by_contra hne
      exact disjoint_left.1 (disjoint_openCell_of_ne hne) hi₀ hx
    simpa only [pointDimension, ne_self_iff_false, dite_false] using congrArg Sigma.fst heq
  · have heq := pointCell_val_eq_of_mem_openCell h₀ (x := ⟨x, h⟩) (a := ⟨n, i⟩) hx
    simpa only [pointDimension, dite_eq_left h] using congrArg Sigma.fst heq

private theorem pointDimension_lt_of_mem_cellFrontier {n : ℕ} {i : cell (univ : Set X) n}
    {x : X} (hx : x ∈ cellFrontier n i) : pointDimension h₀ x < n := by
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
  obtain ⟨k, hkn, j, _, hj⟩ := by simpa only [mem_iUnion, exists_prop] using hI hx
  rwa [pointDimension_eq_of_mem_openCell h₀ hj]

private theorem pointDimension_le_of_mem_closedCell {n : ℕ} {i : cell (univ : Set X) n}
    {x : X} (hx : x ∈ closedCell n i) : pointDimension h₀ x ≤ n := by
  rw [← cellFrontier_union_openCell_eq_closedCell, mem_union] at hx
  exact hx.elim (fun h => (pointDimension_lt_of_mem_cellFrontier h₀ h).le)
    (fun h => (pointDimension_eq_of_mem_openCell h₀ h).le)

private theorem dimension_cons (a : {a : Cells // x₀ ∉ openCell a.fst a.snd}) (c : CellWord X x₀) :
    CellWord.dimension (a :: c) = a.val.fst + c.dimension := by
  simp only [CellWord.dimension, List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin,
    Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]

private theorem dimension_cellWord_mk {r : ℕ} (v : Fin r → X) :
    (cellWord h₀ (mk v)).dimension = ∑ i, pointDimension h₀ (v i) := by
  classical
  induction r with
  | zero => simp [cellWord, CellWord.dimension]
  | succ r ih =>
    rw [← Fin.cons_self_tail v, mk_cons, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    by_cases h : v 0 = x₀
    · simpa only [h, letter_basepoint, one_mul, pointDimension, ne_self_iff_false,
        dite_false, zero_add] using ih (Fin.tail v)
    · have hword : cellWord h₀ (letter (v 0) * mk (Fin.tail v)) =
          pointCell ⟨v 0, h⟩ h₀ :: cellWord h₀ (mk (Fin.tail v)) := by
        rw [cellWord, toList_freeMonoidEquiv_letter_mul h, List.map_cons]
        rfl
      simp only [hword, dimension_cons, ih, pointDimension, dite_eq_left h]

private theorem dimension_cellWord_wordMap_lt (c : CellWord X x₀) {z : Fin c.dimension → ℝ}
    (hz : z ∈ sphere 0 1) : (cellWord h₀ (wordMap c z)).dimension < c.dimension := by
  classical
  have hz' := sphere_subset_closedBall hz
  have hclosed := (mem_closedBall_coordinates c z).1 hz'
  obtain ⟨i, hi⟩ : ∃ i, coordinates c z i ∉ ball 0 1 := by
    by_contra! h
    exact (sphere_disjoint_ball (x := (0 : Fin c.dimension → ℝ)) (ε := 1)).le_bot
      ⟨hz, (mem_ball_coordinates c z).2 h⟩
  have hsphere : coordinates c z i ∈ sphere 0 1 := by
    rw [← closedBall_sdiff_ball]
    exact ⟨hclosed i, hi⟩
  rw [wordMap, dimension_cellWord_mk, CellWord.dimension]
  exact Finset.sum_lt_sum
    (fun j _ => pointDimension_le_of_mem_closedCell h₀ (letters_mem_closedCell c hz' j))
    ⟨i, Finset.mem_univ _,
      pointDimension_lt_of_mem_cellFrontier h₀ (mem_image_of_mem _ hsphere)⟩

private theorem exists_finset_cellWords_of_isCompact {K : Set X} (hK : IsCompact K) (r : ℕ)
    [T2Space X] :
    ∃ S : Finset (CellWord X x₀), ∀ v : Fin r → X, (∀ i, v i ∈ K) → cellWord h₀ (mk v) ∈ S := by
  classical
  let T : Set {a : Cells // x₀ ∉ openCell a.fst a.snd} :=
    {a | (K ∩ openCell a.val.fst a.val.snd).Nonempty}
  have hT : T.Finite :=
    (finite_setOf_nonempty_inter_openCell_of_isCompact (C := univ) hK).preimage
      Subtype.val_injective.injOn
  let : Finite T := hT.to_subtype
  let S := (List.finite_length_le T r).image (List.map Subtype.val)
  refine ⟨S.toFinset, fun v hv => S.mem_toFinset.2 ?_⟩
  let c := cellWord h₀ (mk v)
  have hc (a) (ha : a ∈ c) : a ∈ T := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, hi⟩ := (mem_toList_freeMonoidEquiv_mk v x).1 hx
    exact ⟨x, hi ▸ hv i, mem_openCell_pointCell h₀ x⟩
  refine ⟨c.attachWith (· ∈ T) hc, ?_, ?_⟩
  · simpa only [mem_ofPred_eq, List.length_attachWith, c, length_cellWord] using length_mk_le v
  · exact List.unattach_attachWith

include h₀ in
private theorem wordMap_sphere (c : CellWord X x₀) [T2Space X] :
    ∃ I : Π n, Finset {d : CellWord X x₀ // d.dimension = n},
      MapsTo (wordMap c) (sphere 0 1)
        (⋃ (n < c.dimension) (d ∈ I n), wordMap d.val '' closedBall 0 1) := by
  classical
  let K : Set X := ⋃ i : Fin c.length, closedCell c[i].val.fst c[i].val.snd
  have hK : IsCompact K := isCompact_iUnion fun _ => isCompact_closedCell
  obtain ⟨S, hS⟩ := exists_finset_cellWords_of_isCompact h₀ hK c.length
  refine ⟨fun n => S.preimage Subtype.val Subtype.val_injective.injOn, fun z hz => ?_⟩
  let w := wordMap c z
  let d := cellWord h₀ w
  have hd : d.dimension < c.dimension := dimension_cellWord_wordMap_lt h₀ c hz
  have hmem : d ∈ S := hS (letters c z) fun i =>
    mem_iUnion.2 ⟨i, letters_mem_closedCell c (sphere_subset_closedBall hz) i⟩
  have hball : w ∈ wordMap d '' ball 0 1 := (mem_image_wordMap_ball_iff h₀ d w).2 rfl
  simp only [mem_iUnion, exists_prop]
  exact ⟨d.dimension, hd, ⟨d, rfl⟩, Finset.mem_preimage.2 hmem,
    image_mono ball_subset_closedBall hball⟩

/-! ### The characteristic partial equivalences -/

private def wordPartialEquiv (c : CellWord X x₀) : PartialEquiv (Fin c.dimension → ℝ)
    (JamesReducedProduct X x₀) :=
  (wordMap_injOn_ball c).toPartialEquiv _ _

include h₀ in
private theorem continuousOn_wordPartialEquiv_symm [T2Space X] (c : CellWord X x₀) :
    ContinuousOn (wordPartialEquiv c).symm (wordPartialEquiv c).target := by
  let e := wordPartialEquiv c
  have hball {z : Fin c.dimension → ℝ} (hz : z ∈ closedBall 0 1) (he : wordMap c z ∈ e.target) :
      z ∈ ball 0 1 := by
    by_contra hn
    have hs : z ∈ sphere 0 1 := by
      rw [← closedBall_sdiff_ball]
      exact ⟨hz, hn⟩
    have hlt := dimension_cellWord_wordMap_lt h₀ c hs
    have h := (mem_image_wordMap_ball_iff h₀ c (wordMap c z)).1 he
    exact (lt_irrefl _ <| h ▸ hlt)
  -- A closed subset of the characteristic disk has closed image by compactness. The boundary
  -- misses the open word cell, so these images detect closedness for the inverse there.
  refine continuousOn_iff_isClosed.2 fun F hF => ?_
  have hcompact : IsCompact (F ∩ closedBall 0 1) :=
    (isCompact_closedBall _ _).of_isClosed_subset (hF.inter isClosed_closedBall) inter_subset_right
  have hFimage : IsClosed (wordMap c '' (F ∩ closedBall 0 1)) :=
    (hcompact.image_of_continuousOn ((continuousOn_wordMap c).mono inter_subset_right)).isClosed
  refine ⟨wordMap c '' (F ∩ closedBall 0 1), hFimage, ?_⟩
  ext w
  constructor
  · rintro ⟨hwF, hw⟩
    exact ⟨⟨e.symm w, ⟨hwF, ball_subset_closedBall (e.map_target hw)⟩, e.right_inv hw⟩, hw⟩
  · rintro ⟨⟨z, ⟨hzF, hz⟩, rfl⟩, hw⟩
    have he : (wordPartialEquiv c).symm (wordMap c z) = z := e.left_inv (hball hz hw)
    exact ⟨by simpa only [mem_preimage, he] using hzF, hw⟩

private def characteristicMap {n : ℕ} (c : {c : CellWord X x₀ // c.dimension = n}) :
    PartialEquiv (Fin n → ℝ) (JamesReducedProduct X x₀) := by
  obtain ⟨c, rfl⟩ := c
  exact wordPartialEquiv c

private theorem coe_characteristicMap (c : CellWord X x₀) :
    ⇑(characteristicMap ⟨c, rfl⟩) = wordMap c :=
  (rfl)

private theorem image_characteristicMap_ball {n : ℕ} (c : {c : CellWord X x₀ // c.dimension = n}) :
    characteristicMap c '' ball 0 1 = wordMap c.val '' ball 0 1 := by
  obtain ⟨c, rfl⟩ := c
  rfl

private theorem image_characteristicMap_closedBall {n : ℕ}
    (c : {c : CellWord X x₀ // c.dimension = n}) :
    characteristicMap c '' closedBall 0 1 = wordMap c.val '' closedBall 0 1 := by
  obtain ⟨c, rfl⟩ := c
  rfl

include h₀ in
private theorem isClosed_of_isClosed_inter_wordMap [T2Space X] (A : Set (JamesReducedProduct X x₀))
    (hA : ∀ c : CellWord X x₀, IsClosed (A ∩ wordMap c '' closedBall 0 1)) :
    IsClosed A := by
  apply JamesReducedProduct.isClosed_iff.2
  intro r S g
  let K : Set X := ⋃ i : Fin r, range (fun s : S => g s i)
  have hK : IsCompact K := isCompact_iUnion fun i =>
    isCompact_range ((continuous_apply i).comp g.continuous)
  obtain ⟨T, hT⟩ := exists_finset_cellWords_of_isCompact h₀ hK r
  let f (s : S) : JamesReducedProduct X x₀ := mk (g s)
  have hcover : f ⁻¹' A = ⋃ c : T, f ⁻¹' (A ∩ wordMap c.val '' closedBall 0 1) := by
    ext s
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hmem := hT (g s) (fun i => mem_iUnion.2 ⟨i, mem_range_self s⟩)
      have hopen := (mem_image_wordMap_ball_iff h₀ (cellWord h₀ (f s)) (f s)).2 rfl
      exact mem_iUnion.2 ⟨⟨_, hmem⟩, hs, image_mono ball_subset_closedBall hopen⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hs
      exact hc.left
  rw [hcover]
  exact isClosed_iUnion_of_finite fun c => (hA c.val).preimage (continuous_mk g.continuous)

/-! ### The CW structure and the word-length subcomplexes -/

variable [T2Space X]

/-- The James reduced product of a Hausdorff CW complex pointed at a zero-cell has a CW structure.
Its cells are indexed by ordered lists of non-basepoint cells, graded by total dimension.
Use `cwComplexCellEquiv` to pass between its cells and their indexing words. -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set (JamesReducedProduct X x₀)) where
  cell n := {c : CellWord X x₀ // c.dimension = n}
  map _ := characteristicMap
  source_eq _ c := by
    obtain ⟨c, rfl⟩ := c
    rfl
  continuousOn _ c := by
    obtain ⟨c, rfl⟩ := c
    exact continuousOn_wordMap c
  continuousOn_symm _ c := by
    obtain ⟨c, rfl⟩ := c
    exact continuousOn_wordPartialEquiv_symm h₀ c
  pairwiseDisjoint' := by
    rintro ⟨n, c, rfl⟩ _ ⟨m, d, rfl⟩ _ hne
    simp only [Function.onFun, image_characteristicMap_ball]
    refine disjoint_left.2 fun w hw hw' => hne ?_
    have hc := (mem_image_wordMap_ball_iff h₀ c w).1 hw
    have hd := (mem_image_wordMap_ball_iff h₀ d w).1 hw'
    subst c
    subst d
    rfl
  mapsTo' := by
    rintro n ⟨c, rfl⟩
    simpa only [image_characteristicMap_closedBall, coe_characteristicMap] using wordMap_sphere h₀ c
  closed' A _ hA :=
    isClosed_of_isClosed_inter_wordMap h₀ A fun c => hA c.dimension ⟨c, rfl⟩
  union' := by
    refine eq_univ_of_forall fun w => ?_
    let c := cellWord h₀ w
    exact mem_iUnion₂.2 ⟨c.dimension, ⟨c, rfl⟩,
      image_mono ball_subset_closedBall ((mem_image_wordMap_ball_iff h₀ c w).2 rfl)⟩

/-- The n-cells of the James CW structure are the words of cells of total dimension n. -/
def cwComplexCellEquiv (n : ℕ) :
    @cell _ _ _ _ (cwComplex h₀).instRelCWComplex n ≃ {c : CellWord X x₀ // c.dimension = n} :=
  Equiv.refl _

/-- The open cell indexed by a word of cells is the image of their product under word reduction. -/
theorem openCell_cwComplexCellEquiv_symm {n : ℕ} (c : {c : CellWord X x₀ // c.dimension = n}) :
    letI := cwComplex h₀
    openCell n ((cwComplexCellEquiv h₀ n).symm c) =
      mk '' (univ.pi fun i : Fin c.val.length =>
        openCell c.val[i].val.fst c.val[i].val.snd) := by
  obtain ⟨c, rfl⟩ := c
  exact image_wordMap_ball c

/-- The closed cell indexed by a word of cells is obtained by reducing the product
of the corresponding closed cells, including the tuples that contain the basepoint. -/
theorem closedCell_cwComplexCellEquiv_symm {n : ℕ} (c : {c : CellWord X x₀ // c.dimension = n}) :
    letI := cwComplex h₀
    closedCell n ((cwComplexCellEquiv h₀ n).symm c) =
      mk '' (univ.pi fun i : Fin c.val.length =>
        closedCell c.val[i].val.fst c.val[i].val.snd) := by
  obtain ⟨c, rfl⟩ := c
  refine image_wordMap_pi c (fun _ => closedBall 0 1) ?_
  ext z
  simpa only [mem_preimage, mem_univ_pi] using (mem_closedBall_coordinates c z).symm

/-- The r-th word-length stage is the subcomplex of cells indexed by words of length at most r. -/
def cwComplexFiltration (r : ℕ) :
    @Subcomplex _ _ _ _ (cwComplex h₀).instRelCWComplex := by
  let : CWComplex (univ : Set (JamesReducedProduct X x₀)) := cwComplex h₀
  refine CWComplex.Subcomplex.mk' _ (filtration X x₀ r)
    (fun n => {c | ((cwComplexCellEquiv h₀ n) c).val.length ≤ r}) ?_ ?_
  · rintro n ⟨⟨c, rfl⟩, hc⟩ w ⟨z, _, rfl⟩
    exact mem_filtration_iff.2 ((length_mk_le (letters c z)).trans hc)
  · ext w
    simp only [mem_iUnion, mem_filtration_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, ⟨⟨c, rfl⟩, hc⟩, hw⟩
      have he := (mem_image_wordMap_ball_iff h₀ c w).1 hw
      rwa [← length_cellWord h₀, he]
    · intro hw
      let c := cellWord h₀ w
      exact ⟨c.dimension, ⟨⟨c, rfl⟩, (length_cellWord h₀ w).trans_le hw⟩,
        (mem_image_wordMap_ball_iff h₀ c w).2 rfl⟩

/-- The carrier of the word-length subcomplex is the corresponding filtration stage. -/
@[simp]
theorem coe_cwComplexFiltration (r : ℕ) :
    (cwComplexFiltration h₀ r : Set (JamesReducedProduct X x₀)) = filtration X x₀ r :=
  (rfl)

/-- A cell belongs to the word-length stage precisely when its indexing word has length at most
the stage number. -/
@[simp]
theorem cwComplexCellEquiv_symm_mem_cwComplexFiltration_I (r : ℕ) {n : ℕ}
    (c : {c : CellWord X x₀ // c.dimension = n}) :
    letI := cwComplex h₀
    (cwComplexCellEquiv h₀ n).symm c ∈ (cwComplexFiltration h₀ r).I n ↔ c.val.length ≤ r :=
  Iff.rfl

/-- If every non-basepoint cell has dimension at least d, every cell outside the r-th stage
has dimension at least (r + 1) * d. -/
theorem mul_le_dim_of_notMem_cwComplexFiltration_I {d r n : ℕ}
    (hd : ∀ m (a : cell (univ : Set X) m), x₀ ∉ openCell m a → d ≤ m)
    (c : @cell _ _ _ _ (cwComplex h₀).instRelCWComplex n)
    (hc : letI := cwComplex h₀
      c ∉ (cwComplexFiltration h₀ r).I n) :
    (r + 1) * d ≤ n := by
  obtain ⟨c, rfl⟩ := (cwComplexCellEquiv h₀ n).symm.surjective c
  have hlen : r < c.val.length := lt_of_not_ge fun h =>
    hc ((cwComplexCellEquiv_symm_mem_cwComplexFiltration_I h₀ r c).2 h)
  calc
    (r + 1) * d ≤ c.val.length * d := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlen)
    _ = ∑ _i : Fin c.val.length, d := by simp
    _ ≤ c.val.dimension := by
      rw [CellWord.dimension_eq_sum]
      exact Finset.sum_le_sum fun i _ => hd _ c.val[i].val.snd c.val[i].property
    _ = n := c.property

end TauCeti.JamesReducedProduct
