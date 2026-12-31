/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Ordered
public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.HeightRefinement
import TauCeti.Analysis.Convex.SimplicialComplex.Weights
import TauCeti.Geometry.Convex.Triangulation.BoxLayer
import TauCeti.Geometry.Convex.Triangulation.Canonical
import TauCeti.Geometry.Convex.Triangulation.Cayley
import TauCeti.Geometry.Convex.Triangulation.Layers

/-!
# Index reduction in the stars of box points

Let `K` be a lattice triangulation for a lattice `L`. A simplex whose edge vectors generate all
lattice vectors parallel to it has index `1`, and a simplex of larger index has a face `F` with a
non-degenerate box point: a lattice point `∑ x ∈ F, a x • x` with `∑ x ∈ F, a x = 1` and no `a x` an
integer. This file uses such faces to refine a dilate `c • K` so that the simplices of `K` that
contain them are divided into simplices of smaller index, while the other simplices get their
canonical triangulation, which does not change the index. Several faces `F` can be used at the same
time if no face of `K` contains two of them. This is the step that is iterated to find a dilate of a
lattice polytope with a unimodular triangulation.

The refinement consists of the lower faces, in the dilate of each simplex of `K`, of a finite set of
lattice points lifted to certain heights. They are generic heights close to those given by
`TauCeti.exists_heights_forall_isLowerFace_boxGrid` in the dilated star of each `F`, and to
`TauCeti.TopologicalCombinatorics.kuhnHeight` elsewhere, both in barycentric weights with respect to
one list `w` of the vertices of `K`. The heights are part of the statement: they show that the
refinement is regular in the dilate of each simplex of `K`, for the same heights.

Sets `F` as required are given by `Submodule.exists_subset_faces_of_latticeIndex_ne_one` and
`Submodule.exists_subset_faces_latticeIndex_eq_iff_of_prime`. The properties of the refinement are
those from which `Submodule.latticeIndex_lt_of_refinement` and
`Submodule.indexClasses_ssubset_of_refinement` deduce that the maximal index drops, or that the
simplices of maximal index form fewer A-equivalence classes.

## Main statements

* `Submodule.IsLatticeTriangulation.exists_latticeIndex_lt`: index reduction in the stars of box
  points.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemmas 4.15 and
  4.16 and Corollary 4.18.
-/

public section

open Finset Geometry TauCeti TauCeti.TopologicalCombinatorics
open scoped Pointwise

namespace Submodule

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E}
  {K : SimplicialComplex ℝ E} {w : Fin n → E} {F : Finset E} {m : Fin n → ℝ}

/-! ### Box points in barycentric weights -/

/-- The weights `m` of a non-degenerate box point of `F`, reduced modulo `1`, with respect to the
points `w i`: they lie strictly between `0` and `1` on `F` and vanish off `F`, their sum is a
natural number, and the combination of the points `w i` lies in `L`. -/
private structure IsBoxWeight (L : Submodule ℤ E) (w : Fin n → E) (F : Finset E)
    (m : Fin n → ℝ) : Prop where
  pos : ∀ i, w i ∈ F → 0 < m i
  lt_one : ∀ i, w i ∈ F → m i < 1
  eq_zero : ∀ i, w i ∉ F → m i = 0
  exists_sum_eq : ∃ h : ℕ, ∑ i, m i = h
  sum_smul_mem : ∑ i, m i • w i ∈ L

private theorem IsBoxWeight.nonneg (hm : IsBoxWeight L w F m) : 0 ≤ m := fun i ↦ by
  by_cases hi : w i ∈ F
  exacts [(hm.pos i hi).le, (hm.eq_zero i hi).ge]

omit [AddCommGroup E] [Module ℝ E] in
/-- A finite set listed by `w` is the image of its indices. -/
private theorem image_filter_mem_eq [DecidableEq E] {s : Finset E}
    (hs : (s : Set E) ⊆ Set.range w) : ({i | w i ∈ s} : Finset (Fin n)).image w = s := by
  ext x
  refine ⟨fun hx ↦ by obtain ⟨i, hi, rfl⟩ := mem_image.1 hx; simpa using hi, fun hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hs hx
  exact mem_image_of_mem w (by simpa using hx)

omit [AddCommGroup E] [Module ℝ E] in
/-- A finite set listed once by `w` has as many points as indices. -/
private theorem card_filter_mem_eq [DecidableEq E] {s : Finset E} (hw : Set.InjOn w (w ⁻¹' s))
    (hs : (s : Set E) ⊆ Set.range w) : #({i | w i ∈ s} : Finset (Fin n)) = #s := by
  conv_rhs => rw [← image_filter_mem_eq hs]
  exact (card_image_of_injOn (hw.mono fun i hi ↦ by simpa using hi)).symm

omit [AddCommGroup E] [Module ℝ E] in
/-- A sum over a finite set listed once by `w`, as a sum over the indices. -/
private theorem sum_ite_mem_eq_sum [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (hw : Set.InjOn w (w ⁻¹' F)) (hwF : (F : Set E) ⊆ Set.range w) (g : E → M) :
    ∑ i, (if w i ∈ F then g (w i) else 0) = ∑ x ∈ F, g x := by
  conv_rhs => rw [← image_filter_mem_eq hwF]
  rw [← sum_filter, sum_image (hw.mono fun i hi ↦ by simpa using hi)]

/-- The sum of the weights of a box point is a natural number, so there are at least two of them. -/
private theorem IsBoxWeight.one_lt_card (hm : IsBoxWeight L w F m) (hw : Set.InjOn w (w ⁻¹' F))
    {p : Fin n} (hp : w p ∈ F) : 1 < #F := by
  refine one_lt_card_iff_nontrivial.2 (by_contra fun hF ↦ ?_)
  have hFp (i) (hi : w i ∈ F) : w i = w p := by_contra fun h ↦ hF ⟨w i, hi, w p, hp, h⟩
  obtain ⟨h, hh⟩ := hm.exists_sum_eq
  rw [sum_eq_single p (fun i _ hi ↦ hm.eq_zero i fun hiF ↦ hi (hw hiF hp (hFp i hiF)))
    (by simp)] at hh
  have h₀ := hh ▸ hm.pos p hp
  have h₁ := hh ▸ hm.lt_one p hp
  norm_cast at h₀ h₁
  omega

/-- The fractional parts of the weights of a non-degenerate box point satisfy `IsBoxWeight`. -/
private theorem exists_isBoxWeight (hw : Set.InjOn w (w ⁻¹' F))
    (hwF : (F : Set E) ⊆ Set.range w) (hFL : (F : Set E) ⊆ L)
    (hbox : ∃ a : E → ℝ, ∑ x ∈ F, a x = 1 ∧ ∑ x ∈ F, a x • x ∈ L ∧ ∀ x ∈ F, ∀ j : ℤ, a x ≠ j) :
    ∃ m, IsBoxWeight L w F m := by
  classical
  obtain ⟨a, ha, haL, hne⟩ := hbox
  refine ⟨fun i ↦ if w i ∈ F then Int.fract (a (w i)) else 0, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i hi ↦ ite_eq_right hi, ?_, ?_⟩
  · rw [ite_eq_left hi]
    exact Int.fract_pos.2 (hne _ hi _)
  · rw [ite_eq_left hi]
    exact Int.fract_lt_one _
  · rw [sum_ite_mem_eq_sum hw hwF fun x ↦ Int.fract (a x)]
    have h₀ : (0 : ℝ) ≤ ∑ x ∈ F, Int.fract (a x) := sum_nonneg fun _ _ ↦ Int.fract_nonneg _
    have h : ∑ x ∈ F, Int.fract (a x) = ((1 - ∑ x ∈ F, ⌊a x⌋ : ℤ) : ℝ) := by
      simp [← Int.self_sub_floor, ha]
    rw [h] at h₀ ⊢
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.1 h₀)
    exact ⟨k, by rw [hk, Int.cast_natCast]⟩
  · simp only [ite_smul, zero_smul]
    rw [sum_ite_mem_eq_sum hw hwF fun x ↦ Int.fract (a x) • x]
    simp only [← Int.self_sub_floor, sub_smul, sum_sub_distrib, Int.cast_smul_eq_zsmul]
    exact L.sub_mem haL (sum_mem fun x hx ↦ L.smul_mem _ (hFL hx))

/-- **Index of a simplex between two layers.** Let `S` be weights of points of `L`, supported on the
simplex `s`, that lie on two consecutive layers at a point `w p` of `F`, and on each of them form a
staircase chain. If the points are affinely independent and as many as the vertices of `s`, they
have smaller index than `s`. -/
private theorem latticeIndex_image_lt_of_layers [DecidableEq E] [L.IsLattice ℝ]
    {s : Finset E} (hwinj : Set.InjOn w (w ⁻¹' s)) (hws : (s : Set E) ⊆ Set.range w)
    (hsL : (s : Set E) ⊆ L) (hFs : F ⊆ s) (hm : IsBoxWeight L w F m) {c : ℝ}
    {S : Finset (Fin n → ℝ)} (hSs : ∀ x ∈ S, ∀ i, x i ≠ 0 → w i ∈ s)
    (hSc : ∀ x ∈ S, ∑ i, x i = c) {p : Fin n} (hp : w p ∈ F) {l : ℕ}
    (hl : ∀ x ∈ S, ∃ z : Fin n → ℕ, z p = 0 ∧
      (x = boxLayer {i | w i ∈ F} m l + Nat.cast ∘ z ∨
        x = boxLayer {i | w i ∈ F} m (l + 1) + Nat.cast ∘ z))
    (hc : ∀ k, k = l ∨ k = l + 1 → ∀ z z' : Fin n → ℕ, z p = 0 → z' p = 0 →
      boxLayer {i | w i ∈ F} m k + Nat.cast ∘ z ∈ S →
      boxLayer {i | w i ∈ F} m k + Nat.cast ∘ z' ∈ S →
      (∀ i, prefixSum i z' = prefixSum i z ∨ prefixSum i z' = prefixSum i z + 1) ∨
        ∀ i, prefixSum i z = prefixSum i z' ∨ prefixSum i z = prefixSum i z' + 1)
    (hSL : ∀ x ∈ S, ∑ i, x i • w i ∈ L)
    (hind : AffineIndependent ℝ ((↑) : S.image (fun x ↦ ∑ i, x i • w i) → E))
    (hcard : #(S.image fun x ↦ ∑ i, x i • w i) = #s) :
    L.latticeIndex (S.image fun x ↦ ∑ i, x i • w i) < L.latticeIndex s := by
  obtain ⟨j, hj⟩ : ∃ j, #s = j + 2 := Nat.exists_eq_add_of_le' ((hm.one_lt_card
    (hwinj.mono (Set.preimage_mono hFs)) hp).trans_le (card_le_card hFs))
  let e := ({i | w i ∈ s} : Finset (Fin n)).orderEmbOfFin
    ((card_filter_mem_eq hwinj hws).trans hj)
  have he : Set.range e = {i | w i ∈ s} := by simp [e]
  obtain ⟨q, hq⟩ : ∃ q, e q = p := by
    rw [← Set.mem_range, he]
    exact hFs hp
  obtain ⟨Z, hZ, hZ'⟩ := e.exists_biUnion_image_sum_smul_of_layers q w (S := S) (D := {l, l + 1})
    (a := boxLayer {i | w i ∈ F} m) (t := c)
    (fun x hx i hi ↦ by_contra fun h ↦ hi (he ▸ hSs x hx i h)) hSc
    (fun x hx ↦ by
      obtain ⟨z, hz, h⟩ := hl x hx
      subst hq
      exact h.elim (fun h ↦ ⟨l, by simp, z, hz, h⟩) fun h ↦ ⟨l + 1, by simp, z, hz, h⟩)
    (fun k hk ↦ by subst hq; exact hc k (by simpa using hk))
  rw [biUnion_insert, singleton_biUnion] at hZ
  obtain ⟨hZ₀, hZc, hZs⟩ := hZ' l (by simp)
  obtain ⟨hW₀, hWc, hWs⟩ := hZ' (l + 1) (by simp)
  have hL (x) (hx : x ∈ S.image fun x ↦ ∑ i, x i • w i) : x ∈ L := by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact hSL y hy
  rw [hZ] at hind hcard hL ⊢
  have key := Submodule.latticeIndex_image_union_image_eq_abs_mul (L := L) (v := w ∘ e) (p := q)
    (a := boxLayer {i | w i ∈ F} m l ∘ e) (b := boxLayer {i | w i ∈ F} m (l + 1) ∘ e) (t := c)
    (fun i ↦ hsL (he.subset (Set.mem_range_self i)))
    hZ₀ hW₀ hZc hWc hZs hWs
    (fun z hz ↦ hL _ (mem_union_left _ (mem_image_of_mem _ hz)))
    (fun z hz ↦ hL _ (mem_union_right _ (mem_image_of_mem _ hz))) hind (hcard.trans hj).ge
  have hunivs : univ.image (w ∘ e) = s := by
    rw [← image_image, image_orderEmbOfFin_univ, image_filter_mem_eq hws]
  rw [hunivs, Function.comp_apply, Function.comp_apply, hq,
    boxLayer_succ_apply_sub (by simpa using hp)] at key
  have hs₀ : (0 : ℝ) < L.latticeIndex s :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (L.latticeIndex_ne_zero s hsL))
  have h₀ := hm.pos p hp
  have h₁ := hm.lt_one p hp
  rw [← Nat.cast_lt (α := ℝ)]
  refine key.trans_lt (mul_lt_of_lt_one_left hs₀ (abs_lt.2 ?_))
  split_ifs <;> constructor <;> linarith

/-! ### The heights and the refinement -/

variable {T : Set (Finset E)} {c : ℕ} {s : Finset E} {x : Fin n → ℝ} {M : Finset E → Fin n → ℝ}

/-- **The heights.** There is one height function `ω` on `E` which, in the dilate of a face `s` of
`K`, is the Kuhn height of the weights if `s` contains no member of `T`, and whose lower faces lie
between two consecutive layers if `s` contains `F ∈ T`, with a staircase chain on each layer. -/
private theorem exists_heights [DecidableEq E] (hw : Set.InjOn w (w ⁻¹' K.vertices))
    (hwK : K.vertices ⊆ Set.range w) (hTK : T ⊆ K.faces)
    (hT : ∀ s ∈ K.faces, ∀ F ∈ T, ∀ G ∈ T, F ⊆ s → G ⊆ s → F = G)
    (hM : ∀ F ∈ T, IsBoxWeight L w F (M F)) (hc : 0 < c) (hcT : ∀ F ∈ T, #F ∣ c) :
    ∃ ω : E → ℝ, ∀ s ∈ K.faces,
      ((∀ F ∈ T, ¬F ⊆ s) → ∀ x ∈ K.barycentricWeights w (c : ℝ), (∀ i, x i ≠ 0 → w i ∈ s) →
        ω (∑ i, x i • w i) = kuhnHeight x) ∧
      ∀ F ∈ T, F ⊆ s → ∀ S : Finset (Fin n → ℝ), S.Nonempty →
        {x ∈ boxGrid (M F) c | ∀ i, x i ≠ 0 → w i ∈ s}.IsLowerFace
          (fun x ↦ ω (∑ i, x i • w i)) S →
        ∃ p, w p ∈ F ∧ ∃ l,
          (∀ x ∈ S, ∃ z : Fin n → ℕ, z p = 0 ∧
            (x = boxLayer {i | w i ∈ F} (M F) l + Nat.cast ∘ z ∨
              x = boxLayer {i | w i ∈ F} (M F) (l + 1) + Nat.cast ∘ z)) ∧
          ∀ k, k = l ∨ k = l + 1 → ∀ z z' : Fin n → ℕ, z p = 0 → z' p = 0 →
            boxLayer {i | w i ∈ F} (M F) k + Nat.cast ∘ z ∈ S →
            boxLayer {i | w i ∈ F} (M F) k + Nat.cast ∘ z' ∈ S →
            (∀ i, prefixSum i z' = prefixSum i z ∨ prefixSum i z' = prefixSum i z + 1) ∨
              ∀ i, prefixSum i z = prefixSum i z' ∨ prefixSum i z = prefixSum i z' + 1 := by
  have hsub {F s : Finset E} (hF : F ∈ T) :
      (∀ i ∈ ({i | w i ∈ F} : Finset (Fin n)), w i ∈ s) ↔ F ⊆ s := by
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h x hx ↦ ?_, fun h i hi ↦ h hi⟩
    obtain ⟨i, rfl⟩ := hwK (SimplicialComplex.mem_vertices_of_mem_faces (hTK hF) hx)
    exact h i hx
  have hcard {F : Finset E} (hF : F ∈ T) : #({i | w i ∈ F} : Finset (Fin n)) = #F := by
    have hFK : (F : Set E) ⊆ K.vertices := fun _ ↦
      SimplicialComplex.mem_vertices_of_mem_faces (hTK hF)
    exact card_filter_mem_eq (hw.mono (Set.preimage_mono hFK)) (hFK.trans hwK)
  choose h hh using fun F : T ↦ (hM F F.property).exists_sum_eq
  choose a Φ hΦ ε₀ hε₀ hface using fun F : T ↦
    exists_heights_forall_isLowerFace_boxGrid (F := {i | w i ∈ F.val}) (m := M F) (c := c)
      (fun i hi ↦ ⟨(hM F F.property).pos i (by simpa using hi),
        (hM F F.property).lt_one i (by simpa using hi)⟩)
      (fun i hi ↦ (hM F F.property).eq_zero i (by simpa using hi)) (hh F) hc
      (hcard F.property ▸ hcT F F.property)
  -- Rescale the heights around each `F` so that the same Kuhn heights can be used everywhere.
  obtain ⟨ω, hω⟩ := K.exists_heights_forall_eq_add (c := (c : ℝ)) hw
    (F := fun F : T ↦ ({i | w i ∈ F.val} : Finset (Fin n)))
    (fun s hs F G hF hG ↦ Subtype.ext
      (hT s hs F F.property G G.property ((hsub F.property).1 hF) ((hsub G.property).1 hG)))
    (Φ := fun F x ↦ (ε₀ F / 2)⁻¹ * (Φ F x - a F 0))
    (fun F _ _ _ x hx _ i hi hxi ↦ by
      rw [hΦ F i hi 0 (Nat.zero_le _) x (mem_dilateFacet.2
        ⟨by simpa using (SimplicialComplex.mem_barycentricWeights.1 hx).1, by simpa using hxi⟩),
        sub_self, mul_zero]) kuhnHeight
  refine ⟨ω, fun s hs ↦ ⟨fun hsT x hx hxs ↦ (hω s hs x hx hxs).2 fun F ↦ ?_,
    fun F hF hFs S hS hSl ↦ ?_⟩⟩
  · by_contra h
    push Not at h
    exact hsT F F.property ((hsub F.property).1 h)
  · have hε : 0 < ε₀ ⟨F, hF⟩ / 2 := half_pos (hε₀ _)
    have hset : {x ∈ boxGrid (M F) c | ∀ i, x i ≠ 0 → w i ∈ s} =
        {x | x ∈ boxGrid (M F) c ∧ ∀ i ∉ ({i | w i ∈ s} : Finset (Fin n)), x i = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, not_imp_comm]
    have hclose (x) (hx : x ∈ boxGrid (M F) c)
        (hxs : ∀ i ∉ ({i | w i ∈ s} : Finset (Fin n)), x i = 0) :
        |ε₀ ⟨F, hF⟩ / 2 * ω (∑ i, x i • w i) + a ⟨F, hF⟩ 0 -
          (Φ ⟨F, hF⟩ x + ε₀ ⟨F, hF⟩ / 2 * kuhnHeight x)| < ε₀ ⟨F, hF⟩ / 2 / 2 := by
      have hxs (i) (hi : x i ≠ 0) : w i ∈ s := by_contra fun h ↦ hi (hxs i (by simpa using h))
      rw [(hω s hs x (SimplicialComplex.mem_barycentricWeights.2
        ⟨nonneg_of_mem_boxGrid (hM F hF).nonneg hx, (mem_boxGrid.1 hx).1, s, hs, hxs⟩) hxs).1
        ⟨F, hF⟩ ((hsub hF).2 hFs), mul_add, mul_inv_cancel_left₀ hε.ne', sub_add_eq_add_sub,
        sub_add_cancel, sub_self, abs_zero]
      exact half_pos hε
    obtain ⟨p, hp, l, -, h⟩ := hface ⟨F, hF⟩ _ hε (half_lt_self (hε₀ _)) _ _ hclose S hS
      (hset ▸ hSl.const_mul_add hε _)
    exact ⟨p, by simpa using hp, l, h⟩

/-- The weights of sum `c` for `K` that are natural numbers, or exceed the weights `M F` of the box
point of some `F ∈ T` by natural numbers. -/
private def boxWeights (K : SimplicialComplex ℝ E) (w : Fin n → E) (T : Set (Finset E))
    (m : Finset E → Fin n → ℝ) (c : ℕ) : Set (Fin n → ℝ) :=
  {x ∈ K.barycentricWeights w (c : ℝ) |
    (∃ z : Fin n → ℕ, x = Nat.cast ∘ z) ∨ ∃ F ∈ T, x ∈ boxGrid (m F) c}

private theorem finite_boxWeights (hT : T.Finite) : (boxWeights K w T M c).Finite := by
  refine ((finite_boxGrid (0 : Fin n → ℝ) c).union
    (hT.biUnion fun F _ ↦ finite_boxGrid (M F) c)).subset ?_
  rintro x ⟨hx, ⟨z, hz⟩ | h⟩
  · exact .inl (mem_boxGrid.2 ⟨(SimplicialComplex.mem_barycentricWeights.1 hx).2.1, z, .inl hz⟩)
  · exact .inr (by simpa using h)

/-- In the dilate of a face `s`, only the box points of members of `T` contained in `s` occur. -/
private theorem exists_eq_or_mem_boxGrid (hwT : ∀ F ∈ T, (F : Set E) ⊆ Set.range w)
    (hM : ∀ F ∈ T, IsBoxWeight L w F (M F)) (hx : x ∈ boxWeights K w T M c)
    (hxs : ∀ i, x i ≠ 0 → w i ∈ s) :
    (∃ z : Fin n → ℕ, x = Nat.cast ∘ z) ∨ ∃ F ∈ T, F ⊆ s ∧ x ∈ boxGrid (M F) c := by
  obtain ⟨-, h | ⟨F, hF, hxF⟩⟩ := hx
  · exact .inl h
  obtain ⟨-, z, rfl | rfl⟩ := mem_boxGrid.1 hxF
  · exact .inl ⟨z, rfl⟩
  · refine .inr ⟨F, hF, fun y hy ↦ ?_, hxF⟩
    obtain ⟨i, rfl⟩ := hwT F hF hy
    exact hxs i (add_pos_of_pos_of_nonneg ((hM F hF).pos i hy) (Nat.cast_nonneg _)).ne'

/-- In the dilate of a face `s` that contains `F ∈ T`, the weights are those of
`boxGrid (M F) c`. -/
private theorem sep_boxWeights_of_subset (hwT : ∀ F ∈ T, (F : Set E) ⊆ Set.range w)
    (hM : ∀ F ∈ T, IsBoxWeight L w F (M F)) (hs : s ∈ K.faces)
    (hT : ∀ F ∈ T, ∀ G ∈ T, F ⊆ s → G ⊆ s → F = G) {F : Finset E} (hF : F ∈ T) (hFs : F ⊆ s) :
    {x ∈ boxWeights K w T M c | ∀ i, x i ≠ 0 → w i ∈ s} =
      {x ∈ boxGrid (M F) c | ∀ i, x i ≠ 0 → w i ∈ s} := by
  ext x
  refine and_congr_left fun hxs ↦ ⟨fun hx ↦ ?_, fun hx ↦
    ⟨SimplicialComplex.mem_barycentricWeights.2 ⟨nonneg_of_mem_boxGrid (hM F hF).nonneg hx,
      (mem_boxGrid.1 hx).1, s, hs, hxs⟩, .inr ⟨F, hF, hx⟩⟩⟩
  obtain ⟨z, hz⟩ | ⟨G, hG, hGs, hxG⟩ := exists_eq_or_mem_boxGrid hwT hM hx hxs
  · exact mem_boxGrid.2 ⟨(SimplicialComplex.mem_barycentricWeights.1 hx.1).2.1, z, .inl hz⟩
  · exact hT F hF G hG hFs hGs ▸ hxG

/-- The points with weights in `boxWeights` lie in `L`. -/
private theorem sum_smul_mem_of_mem_boxWeights (hKL : K.vertices ⊆ L)
    (hM : ∀ F ∈ T, IsBoxWeight L w F (M F)) (hx : x ∈ boxWeights K w T M c) :
    ∑ i, x i • w i ∈ L := by
  have hnat (z : Fin n → ℕ) (hz : ∀ i, z i ≠ 0 → w i ∈ K.vertices) :
      ∑ i, (z i : ℝ) • w i ∈ L := sum_mem fun i _ ↦ by
    by_cases hi : z i = 0
    · simp [hi]
    · rw [Nat.cast_smul_eq_nsmul]
      exact L.nsmul_mem (hKL (hz i hi)) _
  obtain ⟨hx, h⟩ := hx
  obtain ⟨-, -, s, hs, hxs⟩ := SimplicialComplex.mem_barycentricWeights.1 hx
  have hsv (i) (hi : x i ≠ 0) := SimplicialComplex.mem_vertices_of_mem_faces hs (hxs i hi)
  obtain ⟨z, rfl⟩ | ⟨F, hF, hxF⟩ := h
  · exact hnat z fun i hi ↦ hsv i (by simpa using hi)
  obtain ⟨-, z, rfl | rfl⟩ := mem_boxGrid.1 hxF
  · exact hnat z fun i hi ↦ hsv i (by simpa using hi)
  · simp only [Pi.add_apply, add_smul, sum_add_distrib, Function.comp_apply]
    exact L.add_mem (hM F hF).sum_smul_mem (hnat z fun i hi ↦ hsv i
      (add_pos_of_nonneg_of_pos ((hM F hF).nonneg i) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi))).ne')

/-- The dilated vertices of `K` have the weights `c` at one index and `0` at the others. -/
private theorem smul_vertices_subset_image_boxWeights (hwK : K.vertices ⊆ Set.range w) :
    (c : ℝ) • K.vertices ⊆ (fun x : Fin n → ℝ ↦ ∑ i, x i • w i) '' boxWeights K w T M c := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨i, rfl⟩ := hwK hv
  have hsingle : (Nat.cast ∘ Pi.single i c : Fin n → ℝ) = Pi.single i (c : ℝ) :=
    funext fun j ↦ by by_cases h : j = i <;> simp [h]
  refine ⟨Pi.single i (c : ℝ), ⟨SimplicialComplex.mem_barycentricWeights.2
    ⟨Pi.single_nonneg.2 (Nat.cast_nonneg c), by simp, {w i}, hv, fun j hj ↦ ?_⟩,
    .inl ⟨Pi.single i c, hsingle.symm⟩⟩, by simp⟩
  obtain rfl : j = i := by_contra fun h ↦ hj (by simp [h])
  simp

/-- The weights of the vertices of a staircase cell, extended by zero, lie in `boxWeights`. -/
private theorem extend_mem_boxWeights (hs : s ∈ K.faces) {k : ℕ} {e : Fin (k + 1) ↪o Fin n}
    (hes : ∀ j, w (e j) ∈ s) {y : Fin (k + 1) → ℤ} (hy : y ∈ simplexGrid k c) :
    (Function.extend e (Int.cast ∘ y) 0 : Fin n → ℝ) ∈
      {x ∈ boxWeights K w T M c | ∀ i, x i ≠ 0 → w i ∈ s} := by
  obtain ⟨hy₀, hyc⟩ := mem_simplexGrid.1 hy
  have happ (j) : (Function.extend e (Int.cast ∘ y) 0 : Fin n → ℝ) (e j) = y j :=
    e.injective.extend_apply _ _ j
  have hzero (i) (hi : i ∉ Set.range e) :
      (Function.extend e (Int.cast ∘ y) 0 : Fin n → ℝ) i = 0 := Function.extend_apply' _ _ _ hi
  have hsupp (i) (hi : (Function.extend e (Int.cast ∘ y) 0 : Fin n → ℝ) i ≠ 0) : w i ∈ s := by
    by_contra his
    exact hi (hzero i fun ⟨j, hj⟩ ↦ his (hj ▸ hes j))
  have hnat (i) : ∃ z : ℕ, (Function.extend e (Int.cast ∘ y) 0 : Fin n → ℝ) i = z := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (hy₀ j)
      exact ⟨z, by rw [happ, hz, Int.cast_natCast]⟩
    · exact ⟨0, by rw [hzero i hi, Nat.cast_zero]⟩
  choose z hz using hnat
  refine ⟨⟨SimplicialComplex.mem_barycentricWeights.2 ⟨fun i ↦ ?_, ?_, s, hs, hsupp⟩,
    .inl ⟨z, funext hz⟩⟩, hsupp⟩
  · rw [hz i]
    exact Nat.cast_nonneg _
  · refine (Fintype.sum_of_injective e e.injective (fun j ↦ (y j : ℝ)) _ hzero
      fun j ↦ (happ j).symm).symm.trans ?_
    rw [← Int.cast_sum, hyc, Int.cast_natCast]

/-- In the dilate of a face that contains no member of `T`, the staircase cells are lower faces for
the Kuhn heights. -/
private theorem isLowerFace_boxWeights [DecidableEq E] (hw : Set.InjOn w (w ⁻¹' K.vertices))
    (hwT : ∀ F ∈ T, (F : Set E) ⊆ Set.range w) (hM : ∀ F ∈ T, IsBoxWeight L w F (M F))
    (hs : s ∈ K.faces) (hsT : ∀ F ∈ T, ¬F ⊆ s) {k : ℕ} {e : Fin (k + 1) ↪o Fin n}
    (he : univ.image (w ∘ e) = s) {a : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)}
    (ha : a ∈ kuhnCells k c) :
    {x ∈ boxWeights K w T M c | ∀ i, x i ≠ 0 → w i ∈ s}.IsLowerFace kuhnHeight
      ((kuhnCellVertices a).image fun y ↦ Function.extend e (Int.cast ∘ y) 0) := by
  have hes (j) : w (e j) ∈ s := he ▸ mem_image_of_mem (w ∘ e) (mem_univ j)
  have hac : ∑ i, (a.1 i : ℝ) = c := by
    rw [← Int.cast_sum, (mem_kuhnCells.1 ha).2, Int.cast_natCast]
  refine (isLowerFace_kuhnHeight_image_extend_kuhnCellVertices e a).mono (fun x hx ↦ ?_)
    fun x hx ↦ ?_
  · obtain ⟨z, hz⟩ | ⟨F, hF, hFs, -⟩ := exists_eq_or_mem_boxGrid hwT hM hx.1 hx.2
    · refine ⟨⟨fun i ↦ z i, hz.trans (funext fun i ↦ (Int.cast_natCast (z i)).symm)⟩,
        (SimplicialComplex.mem_barycentricWeights.1 hx.1.1).2.1.trans hac.symm,
        fun i hi ↦ by_contra fun h ↦ hi ?_⟩
      have hws := hx.2 i h
      obtain ⟨j, -, hj⟩ := mem_image.1 (he ▸ hws)
      exact ⟨j, hw (SimplicialComplex.mem_vertices_of_mem_faces hs (hes j))
        (SimplicialComplex.mem_vertices_of_mem_faces hs hws) hj⟩
    · exact absurd hFs (hsT F hF)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact extend_mem_boxWeights hs hes (mem_kuhnCells_iff_kuhnCellVertices_subset.1 ha hy)

/-- The points with the weights of the vertices of a staircase cell, extended by zero, form a
canonical cell. -/
private theorem image_image_extend_kuhnCellVertices [DecidableEq E] {k : ℕ}
    (e : Fin (k + 1) ↪o Fin n) (a : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)) :
    ((kuhnCellVertices a).image fun y ↦ (Function.extend e (Int.cast ∘ y) 0 : Fin n → ℝ)).image
      (fun x ↦ ∑ i, x i • w i) = (kuhnCellVertices a).image fun x ↦ ∑ i, x i • (w ∘ e) i := by
  ext p
  simp only [image_image, mem_image, Function.comp_apply]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ Eq.congr_left ?_
  refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj ↦ ?_) fun j ↦ ?_).symm
  · simp [Function.extend_apply' _ _ _ hj]
  · simp [e.injective.extend_apply, Int.cast_smul_eq_zsmul]

/-- If the heights `ω₀` are the Kuhn heights of the weights in the dilate of a face that contains no
member of `T`, the canonical cells of this face are affinely independent lower faces for `ω₀`. -/
private theorem isLowerFace_canonicalCell [DecidableEq E] (hw : Set.InjOn w (w ⁻¹' K.vertices))
    (hwT : ∀ F ∈ T, (F : Set E) ⊆ Set.range w) (hM : ∀ F ∈ T, IsBoxWeight L w F (M F))
    {ω₀ : E → ℝ} (hω₀ : ∀ s ∈ K.faces, (∀ F ∈ T, ¬F ⊆ s) →
      ∀ x ∈ K.barycentricWeights w (c : ℝ), (∀ i, x i ≠ 0 → w i ∈ s) →
        ω₀ (∑ i, x i • w i) = kuhnHeight x)
    {k : ℕ} {v : Fin (k + 1) → E} (hv : v ∈ K.orderedSimplices w k)
    (hvT : ∀ F ∈ T, ¬F ⊆ univ.image v) {a : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)}
    (ha : a ∈ kuhnCells k c) {t : Finset E}
    (ht : t = (kuhnCellVertices a).image fun x ↦ ∑ i, x i • v i) :
    t.Nonempty ∧ AffineIndependent ℝ ((↑) : t → E) ∧
      ((fun x : Fin n → ℝ ↦ ∑ i, x i • w i) '' boxWeights K w T M c ∩
        (c : ℝ) • convexHull ℝ (univ.image v : Finset E)).IsLowerFace ω₀ t := by
  subst ht
  have hind := SimplicialComplex.affineIndependent_of_mem_orderedSimplices hv
  obtain ⟨-, hv, e, he, rfl⟩ := SimplicialComplex.mem_orderedSimplices.1 hv
  have hcell : canonicalCell (w ∘ e) a =
      (kuhnCellVertices a).image fun x ↦ ∑ i, x i • (w ∘ e) i := by ext; simp
  have hne : ((kuhnCellVertices a).image fun x ↦ ∑ i, x i • (w ∘ e) i).Nonempty :=
    (card_pos.1 ((card_kuhnCellVertices a).symm ▸ k.succ_pos)).image _
  have hB : boxWeights K w T M c ⊆ K.barycentricWeights w (c : ℝ) := fun _ hx ↦ hx.1
  have hwv : Set.InjOn w (w ⁻¹' (univ.image (w ∘ e) : Finset E)) := hw.mono fun i hi ↦
    SimplicialComplex.mem_vertices_of_mem_faces hv hi
  refine ⟨hne, (hind.canonicalTriangulation c).indep
    (hind.mem_faces_canonicalTriangulation.2 ⟨hne, a, ha, hcell.superset⟩),
    (K.isLowerFace_image_inter_smul_convexHull_iff hwv hv hB).2 ⟨_, (Set.EqOn.isLowerFace_iff
      fun x hx ↦ ?_).1
        (isLowerFace_boxWeights hw hwT hM hv hvT (e := .ofStrictMono e he) rfl ha),
      image_image_extend_kuhnCellVertices (.ofStrictMono e he) a⟩⟩
  exact (hω₀ _ hv hvT x hx.1.1 hx.2).symm

/-- Any heights on a finite set `A` of lattice points that contains the dilated vertices of a
lattice triangulation have a generic refinement, whose lower faces triangulate the dilate. -/
private theorem exists_refinement_of_heights {P : Set E}
    (hK : L.IsLatticeTriangulation K P) (hc : 0 < c) {A : Set E} (hA : A.Finite)
    (hAL : A ⊆ L) (hKA : (c : ℝ) • K.vertices ⊆ A) (ω₀ : E → ℝ) :
    ∃ (K' : SimplicialComplex ℝ E) (ω : E → ℝ), L.IsLatticeTriangulation K' ((c : ℝ) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E)) ∧
      K'.vertices ⊆ A ∧ ∀ s ∈ K.faces,
        (∀ t ∈ K'.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E) →
          (A ∩ (c : ℝ) • convexHull ℝ (s : Set E)).IsLowerFace ω t ∧
            ∃ r, t ⊆ r ∧ (A ∩ (c : ℝ) • convexHull ℝ (s : Set E)).IsLowerFace ω₀ r) ∧
        ∀ t : Finset E, t.Nonempty → AffineIndependent ℝ ((↑) : t → E) →
          (A ∩ (c : ℝ) • convexHull ℝ (s : Set E)).IsLowerFace ω₀ t → t ∈ K'.faces := by
  classical
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  -- The dilate of `K`.
  let D := K.map (fun x ↦ (c : ℝ) • x) (smul_right_injective E hc').injOn
    fun _ _ ↦ ⟨((c : ℝ) • LinearMap.id).toAffineMap, fun _ _ ↦ rfl⟩
  have hD : L.IsLatticeTriangulation D ((c : ℝ) • P) := hK.map fun x hx ↦
    (Nat.cast_smul_eq_nsmul ℝ c x).symm ▸ L.nsmul_mem hx c
  have hhull (s : Finset E) : convexHull ℝ ((s.image fun x ↦ (c : ℝ) • x : Finset E) : Set E) =
      (c : ℝ) • convexHull ℝ (s : Set E) := by
    rw [coe_image, Set.image_smul, convexHull_smul]
  obtain ⟨K', ω, -, hsub, hfin, hvert, h⟩ :=
    D.exists_isSubdivision_forall_isLowerFace hA (by rwa [SimplicialComplex.vertices_map]) ω₀
  refine ⟨K', ω, hD.of_isSubdivision hsub hfin (hvert.trans hAL), fun t ht ↦ ?_, hvert,
    fun s hs ↦ ?_⟩
  · obtain ⟨_, hr, htr⟩ := hsub.exists_convexHull_subset ht
    rw [SimplicialComplex.faces_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    refine ⟨s, hs, (subset_convexHull ℝ _).trans ?_⟩
    simpa only [hhull] using htr
  · simpa only [hhull] using h _ (SimplicialComplex.image_mem_map_faces hs)

/-- In the dilate of a face `s` that contains `F ∈ T`, an affinely independent subset of a lower
face for the heights of `exists_heights` has smaller index than `s`, if it has as many points. -/
private theorem latticeIndex_lt_of_subset_isLowerFace [DecidableEq E] [L.IsLattice ℝ]
    (hwinj : Set.InjOn w (w ⁻¹' s)) (hKL : K.vertices ⊆ L)
    (hwT : ∀ F ∈ T, (F : Set E) ⊆ Set.range w) (hM : ∀ F ∈ T, IsBoxWeight L w F (M F))
    (hs : s ∈ K.faces) (hws : (s : Set E) ⊆ Set.range w)
    (hT : ∀ F ∈ T, ∀ G ∈ T, F ⊆ s → G ⊆ s → F = G) {F : Finset E} (hF : F ∈ T) (hFs : F ⊆ s)
    {ω₀ : E → ℝ} (hω₀ : ∀ S : Finset (Fin n → ℝ), S.Nonempty →
      {x ∈ boxGrid (M F) c | ∀ i, x i ≠ 0 → w i ∈ s}.IsLowerFace
        (fun x ↦ ω₀ (∑ i, x i • w i)) S →
      ∃ p, w p ∈ F ∧ ∃ l,
        (∀ x ∈ S, ∃ z : Fin n → ℕ, z p = 0 ∧
          (x = boxLayer {i | w i ∈ F} (M F) l + Nat.cast ∘ z ∨
            x = boxLayer {i | w i ∈ F} (M F) (l + 1) + Nat.cast ∘ z)) ∧
        ∀ k, k = l ∨ k = l + 1 → ∀ z z' : Fin n → ℕ, z p = 0 → z' p = 0 →
          boxLayer {i | w i ∈ F} (M F) k + Nat.cast ∘ z ∈ S →
          boxLayer {i | w i ∈ F} (M F) k + Nat.cast ∘ z' ∈ S →
          (∀ i, prefixSum i z' = prefixSum i z ∨ prefixSum i z' = prefixSum i z + 1) ∨
            ∀ i, prefixSum i z = prefixSum i z' ∨ prefixSum i z = prefixSum i z' + 1)
    {t r : Finset E} (ht : t.Nonempty) (hind : AffineIndependent ℝ ((↑) : t → E)) (hcard : #t = #s)
    (htr : t ⊆ r) (hr : ((fun x : Fin n → ℝ ↦ ∑ i, x i • w i) '' boxWeights K w T M c ∩
      (c : ℝ) • convexHull ℝ (s : Set E)).IsLowerFace ω₀ r) :
    L.latticeIndex t < L.latticeIndex s := by
  have hB : boxWeights K w T M c ⊆ K.barycentricWeights w (c : ℝ) := fun _ hx ↦ hx.1
  obtain ⟨S, hS, rfl⟩ := (K.isLowerFace_image_inter_smul_convexHull_iff hwinj hs hB).1 hr
  rw [sep_boxWeights_of_subset hwT hM hs hT hF hFs] at hS
  obtain ⟨S', hS', rfl⟩ := subset_image_iff.1 htr
  obtain ⟨p, hp, l, hl, hstair⟩ := hω₀ S ((image_nonempty.1 ht).mono hS') hS
  have hSB (x) (hx : x ∈ S') : x ∈ boxWeights K w T M c ∧ ∀ i, x i ≠ 0 → w i ∈ s :=
    (sep_boxWeights_of_subset hwT hM hs hT hF hFs).superset (hS.subset (hS' hx))
  exact latticeIndex_image_lt_of_layers hwinj hws
    (fun _ hx ↦ hKL (SimplicialComplex.mem_vertices_of_mem_faces hs hx)) hFs (hM F hF)
    (fun x hx ↦ (hSB x hx).2) (fun x hx ↦ (SimplicialComplex.mem_barycentricWeights.1
      (hB (hSB x hx).1)).2.1) hp (fun x hx ↦ hl x (hS' hx))
    (fun k hk z z' hz hz' hzS hzS' ↦ hstair k hk z z' hz hz' (hS' hzS) (hS' hzS'))
    (fun x hx ↦ sum_smul_mem_of_mem_boxWeights hKL hM (hSB x hx).1) hind hcard

/-! ### Reductions -/

/-- A list `w` of some of the vertices of `K` can be continued to a list of all vertices. The
simplices that are ordered simplices for `w` remain ordered simplices. -/
private theorem exists_orderedSimplices_subset [DecidableEq E] (hK : K.vertices.Finite)
    (hw : Set.InjOn w (w ⁻¹' K.vertices)) :
    ∃ (n' : ℕ) (w' : Fin n' → E), Set.InjOn w' (w' ⁻¹' K.vertices) ∧
      K.vertices ⊆ Set.range w' ∧ ∀ k, K.orderedSimplices w k ⊆ K.orderedSimplices w' k := by
  let r := hK.toFinset \ univ.image w
  let u (i : Fin #r) : E := r.equivFin.symm i
  have hu (i) : u i ∉ Set.range w := by
    simpa using (mem_sdiff.1 (r.equivFin.symm i).property).2
  refine ⟨n + #r, Fin.append w u, fun i hi j hj h ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j =>
        simp only [Set.mem_preimage, Fin.append_left] at hi hj h
        rw [hw hi hj h]
      | right j => exact absurd ⟨i, by simpa using h⟩ (hu j)
    | right i => induction j using Fin.addCases with
      | left j => exact absurd ⟨j, by simpa using h.symm⟩ (hu i)
      | right j =>
        simp only [Fin.append_right] at h
        rw [r.equivFin.symm.injective (Subtype.ext h)]
  · by_cases hxw : x ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hxw
      exact ⟨Fin.castAdd _ i, Fin.append_left _ _ i⟩
    · have hxr : x ∈ r := mem_sdiff.2 ⟨hK.mem_toFinset.2 hx, by simpa using hxw⟩
      exact ⟨Fin.natAdd _ (r.equivFin ⟨x, hxr⟩), by simp [u]⟩
  · rintro k v hv
    obtain ⟨hinj, hvK, e, he, rfl⟩ := SimplicialComplex.mem_orderedSimplices.1 hv
    exact SimplicialComplex.mem_orderedSimplices.2 ⟨hinj, hvK, Fin.castAdd _ ∘ e,
      (Fin.strictMono_castAdd _).comp he, funext fun i ↦ Fin.append_left _ _ (e i)⟩

/-- The dilate by `0` of a nonempty complex is a point, which is its own triangulation. -/
private theorem exists_refinement_zero [DecidableEq E] {P : Set E}
    (hK : L.IsLatticeTriangulation K P) :
    ∃ K' : SimplicialComplex ℝ E, L.IsLatticeTriangulation K' (((0 : ℕ) : ℝ) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces, (t : Set E) ⊆ ((0 : ℕ) : ℝ) • convexHull ℝ (s : Set E)) ∧
      (∀ A : Set E, ∀ t ∈ K'.faces, (t : Set E) ⊆ A → (K'.vertices ∩ A).IsLowerFace (0 : E → ℝ) t) ∧
      (∀ k, ∀ v ∈ K.orderedSimplices w k, ∀ a ∈ kuhnCells k 0,
        ((kuhnCellVertices a).image fun x ↦ ∑ i, x i • v i) ∈ K'.faces) ∧
      ∀ t ∈ K'.faces, #t = 1 := by
  obtain hK₀ | ⟨s, hs⟩ := K.faces.eq_empty_or_nonempty
  · have hP : P = ∅ := by simp [← hK.space_eq, SimplicialComplex.space, hK₀]
    refine ⟨K, by simpa [hP] using hK, by simp [hK₀], by simp [hK₀], fun k v hv ↦ ?_,
      by simp [hK₀]⟩
    exact absurd (SimplicialComplex.image_mem_faces_of_mem_orderedSimplices hv) (by simp [hK₀])
  have hzero {Q : Set E} (hQ : Q.Nonempty) : ((0 : ℕ) : ℝ) • Q = {0} := by
    rw [Nat.cast_zero, Set.zero_smul_set hQ, Set.singleton_zero]
  have hne := K.nonempty_of_mem_faces hs
  have hPne : P.Nonempty := hK.space_eq ▸
    ⟨_, K.convexHull_subset_space hs (subset_convexHull ℝ _ hne.choose_spec)⟩
  have hv : AffineIndependent ℝ (fun _ : Fin 1 ↦ (0 : E)) := affineIndependent_of_subsingleton ℝ _
  have hK' := hv.isLatticeTriangulation_canonicalTriangulation (L := L) one_pos fun _ ↦ L.zero_mem
  have hP : ((1 : ℕ) : ℝ) • convexHull ℝ (Set.range fun _ : Fin 1 ↦ (0 : E)) = {0} := by simp
  rw [hP] at hK'
  have hfaces {t} : t ∈ (hv.canonicalTriangulation 1).faces ↔ t = {0} := by
    have hsub {t} (ht : t ∈ (hv.canonicalTriangulation 1).faces) : t = {0} :=
      ((SimplicialComplex.nonempty_of_mem_faces ht).subset_singleton_iff).1 fun x hx ↦ by
        simpa using hK'.space_eq.subset (SimplicialComplex.convexHull_subset_space ht
          (subset_convexHull ℝ _ hx))
    refine ⟨hsub, ?_⟩
    rintro rfl
    have h₀ : (0 : E) ∈ (hv.canonicalTriangulation 1).space := hK'.space_eq.superset rfl
    obtain ⟨t, ht, -⟩ := SimplicialComplex.mem_space_iff.1 h₀
    exact hsub ht ▸ ht
  refine ⟨_, by rwa [hzero hPne], fun t ht ↦ ⟨s, hs, ?_⟩, fun A t ht htA ↦ ?_,
    fun k v _ a ha ↦ hfaces.2 (eq_singleton_iff_nonempty_unique_mem.2 ⟨?_, fun y hy ↦ ?_⟩),
    fun t ht ↦ by simp [hfaces.1 ht]⟩
  · rw [hfaces.1 ht, hzero (hne.to_set.convexHull)]
    simp
  · obtain rfl := hfaces.1 ht
    exact Set.isLowerFace_iff.2 ⟨Set.subset_inter (by simpa using hfaces.2 rfl) htA, 0, by simp,
      fun x hx hx₀ ↦ absurd (by simpa using hfaces.1 hx.1) (by simpa using hx₀)⟩
  · exact (card_pos.1 ((card_kuhnCellVertices a).symm ▸ k.succ_pos)).image _
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨hx₀, hxs⟩ := mem_simplexGrid.1 (mem_kuhnCells_iff_kuhnCellVertices_subset.1 ha hx)
    have := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hx₀ i).1 (by simpa using hxs)
    exact sum_eq_zero fun i hi ↦ by rw [this i hi, zero_smul]

/-- **Index reduction in the stars of box points.** Let `K` be a lattice triangulation of `P`, and
let the finite list `w` repeat no vertex of `K`; usually `w` lists all vertices. Let `T` be a set of
finite sets, each with a non-degenerate box point, that is, a point of `L` that is an affine
combination of its points with no integer weight, and let no face of `K` contain two members of `T`.
Let `c` be a multiple of the number of points of each member of `T`; the members that are faces of
`K` have at most `finrank ℝ E + 1` points, so for those every multiple of `(finrank ℝ E + 1)!` is
one. Then `c • P` has a lattice triangulation `K'` with the following properties.

* Every face of `K'` lies in the dilate `c • conv s` of a face `s` of `K`.
* For some heights `ω`, the faces of `K'` in the dilate of a face `s` of `K` are lower faces of the
  vertices of `K'` in this dilate.
* In the dilate of a face that has its vertices among the points `w i` and contains no member of
  `T`, `K'` contains all cells of the canonical triangulation for the order of the points `w i`. For
  `c > 0` its faces there are then the nonempty subsets of these cells, by
  `Geometry.SimplicialComplex.mem_faces_and_subset_smul_convexHull_iff`.
* If a face `s` of `K` contains a member of `T`, every face of `K'` in the dilate of `s` with as
  many vertices as `s` has smaller index than `s`. -/
theorem IsLatticeTriangulation.exists_latticeIndex_lt [DecidableEq E] [L.IsLattice ℝ] {P : Set E}
    (hK : L.IsLatticeTriangulation K P) (hw : Set.InjOn w (w ⁻¹' K.vertices))
    (hbox : ∀ F ∈ T, ∃ a : E → ℝ, ∑ x ∈ F, a x = 1 ∧ ∑ x ∈ F, a x • x ∈ L ∧
      ∀ x ∈ F, ∀ j : ℤ, a x ≠ j)
    (hT : T.Pairwise fun F G ↦ F ∪ G ∉ K.faces) (hcT : ∀ F ∈ T, #F ∣ c) :
    ∃ (K' : SimplicialComplex ℝ E) (ω : E → ℝ), L.IsLatticeTriangulation K' ((c : ℝ) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E)) ∧
      (∀ s ∈ K.faces, ∀ t ∈ K'.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E) →
        (K'.vertices ∩ (c : ℝ) • convexHull ℝ (s : Set E)).IsLowerFace ω t) ∧
      (∀ k, ∀ v ∈ K.orderedSimplices w k, (∀ F ∈ T, ¬F ⊆ univ.image v) →
        ∀ a ∈ kuhnCells k c, ((kuhnCellVertices a).image fun x ↦ ∑ i, x i • v i) ∈ K'.faces) ∧
      ∀ s ∈ K.faces, (∃ F ∈ T, F ⊆ s) → ∀ t ∈ K'.faces, #t = #s →
        (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E) →
          L.latticeIndex t < L.latticeIndex s := by
  -- We may assume that `w` lists all vertices of `K`.
  have hKfin := SimplicialComplex.finite_vertices hK.finite_faces
  obtain ⟨n', w', hw, hwK, hww'⟩ := exists_orderedSimplices_subset hKfin hw
  -- Members of `T` that are not faces of `K` play no role.
  wlog hTK : T ⊆ K.faces generalizing T
  · obtain ⟨K', ω, h₁, h₂, h₃, h₄, h₅⟩ := this (T := T ∩ K.faces) (fun F hF ↦ hbox F hF.1)
      (hT.mono Set.inter_subset_left) (fun F hF ↦ hcT F hF.1) Set.inter_subset_right
    refine ⟨K', ω, h₁, h₂, h₃, fun k v hv hvT ↦ h₄ k v hv fun F hF ↦ hvT F hF.1,
      fun s hs ⟨F, hF, hFs⟩ ↦ h₅ s hs ⟨F, ⟨hF, K.down_closed hs hFs ?_⟩, hFs⟩⟩
    obtain ⟨a, ha, -⟩ := hbox F hF
    exact nonempty_of_sum_ne_zero (ha.trans_ne one_ne_zero)
  have hsv {s : Finset E} (hs : s ∈ K.faces) : (s : Set E) ⊆ K.vertices := fun _ ↦
    SimplicialComplex.mem_vertices_of_mem_faces hs
  have hinj {s : Finset E} (hs : s ∈ K.faces) : Set.InjOn w' (w' ⁻¹' s) :=
    hw.mono (Set.preimage_mono (hsv hs))
  have hT' (s) (hs : s ∈ K.faces) (F) (hF : F ∈ T) (G) (hG : G ∈ T) (hFs : F ⊆ s) (hGs : G ⊆ s) :
      F = G := by_contra fun h ↦ hT hF hG h
    (K.down_closed hs (union_subset hFs hGs) ((K.nonempty_of_mem_faces (hTK hF)).inl))
  have hwT (F) (hF : F ∈ T) := (hsv (hTK hF)).trans hwK
  choose! M hM using fun F (hF : F ∈ T) ↦ exists_isBoxWeight (hinj (hTK hF))
    (hwT F hF) ((hsv (hTK hF)).trans hK.vertices_subset) (hbox F hF)
  obtain rfl | hc := c.eq_zero_or_pos
  · obtain ⟨K', h₁, h₂, h₃, h₄, h₅⟩ := exists_refinement_zero (w := w) hK
    refine ⟨K', 0, h₁, h₂, fun s _ ↦ h₃ _, fun k v hv _ ↦ h₄ k v hv, ?_⟩
    rintro s - ⟨F, hF, hFs⟩ t ht hcard -
    obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces (hTK hF)
    obtain ⟨p, rfl⟩ := hwT F hF hx
    have := (hM F hF).one_lt_card (hinj (hTK hF)) hx
    have := card_le_card hFs
    have := h₅ t ht
    omega
  obtain ⟨ω₀, hω₀⟩ := exists_heights hw hwK hTK hT' hM hc hcT
  obtain ⟨K', ω, hK', hsub, hvert, h⟩ := exists_refinement_of_heights hK hc
    (A := (fun x : Fin n' → ℝ ↦ ∑ i, x i • w' i) '' boxWeights K w' T M c)
    ((finite_boxWeights (hK.finite_faces.subset hTK)).image _)
    (Set.image_subset_iff.2 fun _ ↦ sum_smul_mem_of_mem_boxWeights hK.vertices_subset hM)
    (smul_vertices_subset_image_boxWeights hwK) ω₀
  refine ⟨K', ω, hK', hsub, fun s hs t ht hts ↦ ((h s hs).1 t ht hts).1.mono
    (Set.inter_subset_inter_left _ hvert) (Set.subset_inter
      (fun x hx ↦ SimplicialComplex.mem_vertices_of_mem_faces ht hx) hts), ?_, ?_⟩
  · intro k v hv hvT a ha
    obtain ⟨hne, hind, hlow⟩ := isLowerFace_canonicalCell hw hwT hM (fun s hs ↦ (hω₀ s hs).1)
      (hww' k hv) hvT ha rfl
    exact (h _ (SimplicialComplex.image_mem_faces_of_mem_orderedSimplices hv)).2 _ hne hind hlow
  · rintro s hs ⟨F, hF, hFs⟩ t ht hcard hts
    obtain ⟨-, r, htr, hr⟩ := (h s hs).1 t ht hts
    exact latticeIndex_lt_of_subset_isLowerFace (hinj hs) hK.vertices_subset hwT hM hs
      ((hsv hs).trans hwK) (hT' s hs) hF hFs ((hω₀ s hs).2 F hF hFs)
      (K'.nonempty_of_mem_faces ht) (K'.indep ht) hcard htr hr

end Submodule
