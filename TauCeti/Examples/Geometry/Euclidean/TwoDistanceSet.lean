/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Geometry.Euclidean.TwoDistanceSet
import TauCeti.Analysis.InnerProductSpace.RegularSimplex
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Set.PowersetCard

/-!
# Examples of two-distance sets

These examples exercise Blokhuis's bound `Finset.card_le_choose_of_dist_eq_or_eq`: a finite set of
points of an `n`-dimensional Euclidean space in which any two distinct points are at distance `a`
or `b` has at most `C(n + 2, 2)` points.

* On the line the points `0, 1, 2` have the distances `1` and `2`, and there are `C(3, 2) = 3` of
  them: the bound is attained for `n = 1`. It is also attained for `n = 0`, by a single point.
* In the plane the five vertices of a regular pentagon
  (`TauCeti.Examples.TwoDistanceSet.pentagon`) have the two distances `2 sin (π / 5)` and
  `2 sin (2π / 5)`, its side and its diagonal, and `5 ≤ C(4, 2) = 6`.
* In every dimension `n` there is a set of `C(n + 1, 2)` points with the distances `√2` and `2`
  (`TauCeti.Examples.TwoDistanceSet.exists_card_eq_choose_dist_eq_or_eq`), so the largest size
  of a two-distance set lies between `C(n + 1, 2)` and `C(n + 2, 2)`. These are the points of
  `ℝⁿ⁺¹` with two coordinates `1` and the others `0`, which lie in a hyperplane. For `n = 3` they
  are the six vertices of a regular octahedron.
* The two distances may coincide: the `n + 1` vertices of a regular simplex have a single distance.

## References

* J. Matoušek, *Thirty-three Miniatures: Mathematical and Algorithmic Applications of Linear
  Algebra*, Student Mathematical Library 53, AMS (2010), Miniature 15.
-/

public section

open Finset Module
open scoped RealInnerProductSpace

namespace TauCeti.Examples.TwoDistanceSet

/-! ### A point and three points on a line -/

-- A space of dimension `0` has one point, and the bound is `C(2, 2) = 1`.
example : #(univ : Finset (EuclideanSpace ℝ (Fin 0))) =
    (finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 2).choose 2 := by
  simp

-- The points `0, 1, 2` of the line are at distance `1` or `2`, and they attain the bound
-- `C(3, 2) = 3`.
example : (∀ x ∈ ({0, 1, 2} : Finset ℝ), ∀ y ∈ ({0, 1, 2} : Finset ℝ), x ≠ y →
      dist x y = 1 ∨ dist x y = 2) ∧
    #({0, 1, 2} : Finset ℝ) = (finrank ℝ ℝ + 2).choose 2 := by
  constructor
  · norm_num [Real.dist_eq]
  · rw [finrank_self, card_eq_three.mpr ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, rfl⟩]
    rfl

/-! ### The regular pentagon -/

/-- The vertices of a regular pentagon inscribed in the unit circle of the complex plane: the
fifth roots of unity `exp (2πik / 5)`. -/
noncomputable def pentagon : Finset ℂ :=
  univ.map ⟨(ZMod.stdAddChar : AddChar (ZMod 5) ℂ), ZMod.injective_stdAddChar⟩

@[simp]
theorem mem_pentagon {z : ℂ} : z ∈ pentagon ↔ ∃ k : ZMod 5, ZMod.stdAddChar k = z := by
  simp [pentagon]

@[simp]
theorem card_pentagon : #pentagon = 5 := by
  simp [pentagon]

/-- Two distinct vertices of the regular pentagon are at distance `2 sin (π / 5)`, the length of
a side, or `2 sin (2π / 5)`, the length of a diagonal. -/
theorem dist_eq_or_eq_of_mem_pentagon {x y : ℂ} (hx : x ∈ pentagon) (hy : y ∈ pentagon)
    (hxy : x ≠ y) :
    dist x y = 2 * Real.sin (Real.pi / 5) ∨ dist x y = 2 * Real.sin (2 * Real.pi / 5) := by
  obtain ⟨i, rfl⟩ := mem_pentagon.mp hx
  obtain ⟨j, rfl⟩ := mem_pentagon.mp hy
  have key : ∀ i j : ZMod 5, i ≠ j →
      ((i - j).val = 1 ∨ (j - i).val = 1) ∨ ((i - j).val = 2 ∨ (j - i).val = 2) := by decide
  refine (key i j fun h ↦ hxy (h ▸ rfl)).imp (fun h ↦ ?_) fun h ↦ ?_
  · obtain h | h := h
    · simp [ZMod.dist_stdAddChar, h]
    · simp [dist_comm (ZMod.stdAddChar i), ZMod.dist_stdAddChar, h]
  · obtain h | h := h
    · simp [ZMod.dist_stdAddChar, h, mul_comm]
    · simp [dist_comm (ZMod.stdAddChar i), ZMod.dist_stdAddChar, h, mul_comm]

-- The side of the pentagon is shorter than its diagonal, so the two distances differ.
example : 2 * Real.sin (Real.pi / 5) < 2 * Real.sin (2 * Real.pi / 5) := by
  have := Real.pi_pos
  exact mul_lt_mul_of_pos_left
    (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)) two_pos

-- Both distances occur.
example : dist (ZMod.stdAddChar (1 : ZMod 5)) (ZMod.stdAddChar (0 : ZMod 5)) =
      2 * Real.sin (Real.pi / 5) ∧
    dist (ZMod.stdAddChar (2 : ZMod 5)) (ZMod.stdAddChar (0 : ZMod 5)) =
      2 * Real.sin (2 * Real.pi / 5) :=
  ⟨by rw [ZMod.dist_stdAddChar, sub_zero, ZMod.val_one'' (by decide : 5 ≠ 1)]; simp,
    by rw [ZMod.dist_stdAddChar, sub_zero, ZMod.val_ofNat_of_lt (by decide : 2 < 5)]
       simp [mul_comm]⟩

-- Blokhuis's bound applies to the pentagon, and reads `5 ≤ C(4, 2) = 6`.
example : #pentagon ≤ (finrank ℝ ℂ + 2).choose 2 ∧ (finrank ℝ ℂ + 2).choose 2 = 6 :=
  ⟨pentagon.card_le_choose_of_dist_eq_or_eq _ _ fun _ hx _ hy ↦
    dist_eq_or_eq_of_mem_pentagon hx hy, by rw [Complex.finrank_real_complex]; rfl⟩

/-! ### The points with two coordinates `1` and the others `0` -/

section PairPoint

variable {ι : Type*}

/-- The point of `ℝ^ι` whose coordinates are `1` on the finite set `s` and `0` elsewhere. -/
noncomputable def indicatorPoint (s : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((s : Set ι).indicator 1)

@[simp]
theorem indicatorPoint_apply [DecidableEq ι] (s : Finset ι) (i : ι) :
    indicatorPoint s i = if i ∈ s then 1 else 0 := by
  simp [indicatorPoint, Set.indicator_apply]

theorem indicatorPoint_injective : Function.Injective (indicatorPoint (ι := ι)) :=
  fun _ _ h ↦ coe_injective (Set.indicator_one_inj ℝ (WithLp.toLp_injective 2 h))

variable [Fintype ι]

/-- The inner product of two indicator points is the size of the intersection of the sets. -/
@[simp]
theorem inner_indicatorPoint [DecidableEq ι] (s t : Finset ι) :
    ⟪indicatorPoint s, indicatorPoint t⟫ = #(s ∩ t) := by
  rw [indicatorPoint, indicatorPoint, EuclideanSpace.inner_toLp_toLp, star_trivial,
    Matrix.indicator_one_dotProduct_indicator_one, inter_comm]

/-- The squared distance of two indicator points is `#s + #t - 2 #(s ∩ t)`. -/
theorem dist_indicatorPoint_sq [DecidableEq ι] (s t : Finset ι) :
    dist (indicatorPoint s) (indicatorPoint t) ^ 2 = #s + #t - 2 * #(s ∩ t) := by
  rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_indicatorPoint, inter_self]
  ring

variable {s t : Finset ι}

/-- Two points with two coordinates `1` are at distance `2` when the two pairs of coordinates are
disjoint. -/
theorem dist_indicatorPoint_eq_two (hs : #s = 2) (ht : #t = 2) (hst : Disjoint s t) :
    dist (indicatorPoint s) (indicatorPoint t) = 2 := by
  classical
  refine (sq_eq_sq₀ dist_nonneg two_pos.le).mp ?_
  rw [dist_indicatorPoint_sq, hs, ht, disjoint_iff_inter_eq_empty.mp hst]
  norm_num

/-- Two distinct points with two coordinates `1` are at distance `√2` when the two pairs of
coordinates are not disjoint. -/
theorem dist_indicatorPoint_eq_sqrt_two (hs : #s = 2) (ht : #t = 2) (hne : s ≠ t)
    (hst : ¬Disjoint s t) : dist (indicatorPoint s) (indicatorPoint t) = √2 := by
  classical
  have h1 : 0 < #(s ∩ t) := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hst)
  have h2 : #(s ∩ t) < 2 := Set.powersetCard.card_inter_lt_of_ne
    (s := ⟨s, Set.powersetCard.mem_iff.mpr hs⟩) (t := ⟨t, Set.powersetCard.mem_iff.mpr ht⟩)
    fun h ↦ hne (congrArg Subtype.val h)
  have h3 : #(s ∩ t) = 1 := by omega
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp ?_
  rw [dist_indicatorPoint_sq, hs, ht, h3, Real.sq_sqrt two_pos.le]
  norm_num

/-- Two distinct points with two coordinates `1` and the others `0` are at distance `√2` or `2`. -/
theorem dist_indicatorPoint_eq_or_eq (hs : #s = 2) (ht : #t = 2) (hne : s ≠ t) :
    dist (indicatorPoint s) (indicatorPoint t) = √2 ∨
      dist (indicatorPoint s) (indicatorPoint t) = 2 := by
  by_cases hst : Disjoint s t
  · exact .inr (dist_indicatorPoint_eq_two hs ht hst)
  · exact .inl (dist_indicatorPoint_eq_sqrt_two hs ht hne hst)

end PairPoint

/-- **Large two-distance sets.** In `ℝⁿ` there are `C(n + 1, 2)` points at pairwise distances `√2`
and `2`. They are the images of the points of `ℝⁿ⁺¹` with two coordinates `1` and the others `0`,
which lie in the hyperplane `∑ xᵢ = 2`, under an isometry of that hyperplane onto `ℝⁿ`. -/
theorem exists_card_eq_choose_dist_eq_or_eq (n : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin n)), #P = (n + 1).choose 2 ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = √2 ∨ dist x y = 2 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  -- The normal vector `(1, …, 1)`, and the point `c` of the hyperplane that is a multiple of it.
  set v : EuclideanSpace ℝ (Fin (n + 1)) := indicatorPoint univ with hv_def
  have hvv : ⟪v, v⟫ = n + 1 := by
    rw [hv_def, inner_indicatorPoint]
    simp
  have hv : v ≠ 0 := fun h ↦ by
    rw [h, inner_zero_left] at hvv
    exact n.cast_add_one_ne_zero hvv.symm
  set c := (2 / (n + 1) : ℝ) • v
  have hmem (s : powersetCard 2 (univ : Finset (Fin (n + 1)))) :
      indicatorPoint s.val - c ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hvv,
      hv_def, inner_indicatorPoint, univ_inter, (mem_powersetCard.mp s.property).2,
      div_mul_cancel₀ _ n.cast_add_one_ne_zero]
    simp
  let f (s : powersetCard 2 (univ : Finset (Fin (n + 1)))) : EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n hv).repr ⟨_, hmem s⟩
  have hdist (s t) : dist (f s) (f t) = dist (indicatorPoint s.val) (indicatorPoint t.val) := by
    rw [LinearIsometryEquiv.dist_map, Subtype.dist_eq, dist_sub_right]
  have hf : Function.Injective f := fun s t h ↦ Subtype.ext <| indicatorPoint_injective <|
    dist_eq_zero.mp <| by rw [← hdist, h, dist_self]
  refine ⟨univ.map ⟨f, hf⟩, by simp, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨s, -, rfl⟩ := mem_map.mp hx
  obtain ⟨t, -, rfl⟩ := mem_map.mp hy
  simp only [Function.Embedding.coeFn_mk, hdist] at hxy ⊢
  exact dist_indicatorPoint_eq_or_eq (mem_powersetCard.mp s.property).2
    (mem_powersetCard.mp t.property).2 fun h ↦ hxy (congrArg f (Subtype.ext h))

/-! ### The regular octahedron -/

-- For `n = 3` there are six points, and Blokhuis's bound is `C(5, 2) = 10`.
example : (3 + 1).choose 2 = 6 ∧ (3 + 2).choose 2 = 10 := by decide

-- They are the vertices of a regular octahedron with centre `(1/2, 1/2, 1/2, 1/2)`: the vertices
-- are at distance `1` from the centre, the complementary pairs `s` and `sᶜ` give opposite
-- vertices, at distance `2`, and any two other vertices are at distance `√2`.
example (s : Finset (Fin 4)) (hs : #s = 2) :
    dist (indicatorPoint s) ((1 / 2 : ℝ) • indicatorPoint univ) = 1 ∧
      midpoint ℝ (indicatorPoint s) (indicatorPoint sᶜ) = (1 / 2 : ℝ) • indicatorPoint univ ∧
      dist (indicatorPoint s) (indicatorPoint sᶜ) = 2 ∧
      ∀ t : Finset (Fin 4), #t = 2 → t ≠ s → t ≠ sᶜ →
        dist (indicatorPoint s) (indicatorPoint t) = √2 := by
  have hsc : #sᶜ = 2 := by simp [card_compl, hs]
  refine ⟨?_, ?_, dist_indicatorPoint_eq_two hs hsc disjoint_compl_right, fun t ht hts htsc ↦ ?_⟩
  · refine (sq_eq_sq₀ dist_nonneg one_pos.le).mp ?_
    rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [inner_indicatorPoint, inter_self, inter_univ, hs, card_univ, Fintype.card_fin]
    norm_num
  · ext i
    by_cases hi : i ∈ s <;> simp [midpoint_eq_smul_add, hi]
  · refine dist_indicatorPoint_eq_sqrt_two hs ht hts.symm fun hst ↦ htsc ?_
    exact eq_of_subset_of_card_le (subset_compl_comm.mp (subset_compl_iff_disjoint_right.mpr hst))
      (by omega)

/-! ### Equilateral sets -/

-- The two distances may coincide: the `n + 1` vertices of a regular simplex with edge length `r`
-- form a two-distance set with `a = b = r`.
example (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin n)), #P = n + 1 ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = r ∨ dist x y = r := by
  obtain ⟨p, hp⟩ := TauCeti.EuclideanSpace.exists_pairwise_dist_eq n hr.le
  have hinj : Function.Injective p := fun i j h ↦ by
    by_contra hij
    exact hr.ne (by rw [← hp hij, h, dist_self])
  refine ⟨univ.map ⟨p, hinj⟩, by simp, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_map.mp hx
  obtain ⟨j, -, rfl⟩ := mem_map.mp hy
  exact .inl (hp fun h ↦ hxy (congrArg p h))

end TauCeti.Examples.TwoDistanceSet
