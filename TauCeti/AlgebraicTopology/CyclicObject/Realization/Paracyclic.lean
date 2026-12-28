/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Simplex
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.CyclicCategory.Relations
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Desc

/-!
# The action of the real line on the realization of a paracyclic set

A paracyclic set is a functor `X : Λ_∞ᵒᵖ ⥤ Type u`. The geometric realization of its underlying
simplicial set carries an action of the group `ℝ`. This file constructs this action on the point-set
realization and shows that it is continuous and natural in `X`.

A simplex `x` of `X` over `[n]` has a characteristic map `Δⁿ → |X|`. The topological simplex `Δⁿ` is
the subspace `F 0 = 0` of the topological paracyclic simplex `ParacyclicSimplex n`, whose points cut
the real line into intervals. We extend the characteristic map to a map `realize x` on all of
`ParacyclicSimplex n`. Suppose that the interval with index `j` contains the origin
(`ParacyclicSimplex.CutsAt`). Splitting it at the origin gives `n + 2` intervals which subdivide
`[0, 1]`, that is, a point `F.cut j` of `Δⁿ⁺¹`. The morphism `cutHom n j : [n + 1] ⟶ [n]` of `Λ_∞`
glues the two parts back together, and `realize x F` is the point `F.cut j` of the simplex
`X(cutHom n j) x`.

If the origin is an end point of an interval, then there are several choices of `j`, but they give
the same point of `|X|`. The characteristic maps are natural in `Λ_∞`, not only in `Δ`. As `ℝ` acts
on `ParacyclicSimplex n` by maps commuting with the morphisms of `Λ_∞`, it therefore acts on `|X|`,
by `θ +ᵥ realize x F = realize x (θ +ᵥ F)`.

## Main definitions

* `TauCeti.ParacyclicSimplex.cut`, `TauCeti.ParacyclicSimplex.cutHom`: cutting at the origin.
* `TauCeti.ParacyclicCategory.realize`: the characteristic maps on the paracyclic simplices.
* The instance of `AddAction ℝ` on the realization of a paracyclic set, and its continuity.
* `TauCeti.ParacyclicCategory.realizeHomeomorph`: the realization of the paracyclic set
  `Λ_∞(-, [n])` is `ParacyclicSimplex n`.

## Main results

* `TauCeti.ParacyclicCategory.realize_map`: the characteristic maps are natural in `Λ_∞`.
* `TauCeti.ParacyclicCategory.continuous_realize`: they are continuous.
* `TauCeti.ParacyclicCategory.vadd_realize`: they commute with the actions of `ℝ`.
* `TauCeti.ParacyclicCategory.toTop_map_vadd`: morphisms of paracyclic sets realize to equivariant
  maps.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  Appendix B, Construction B.9. There the realization of a paracyclic space is a coend against the
  topological paracyclic simplices. Here the space is the usual realization of the simplicial set,
  and the action is transported along the characteristic maps.
-/

public section

open CategoryTheory Convexity Opposite Simplicial SSet Set

universe u

namespace TauCeti

open ParacyclicCategory

variable {m n : ℕ}

namespace ParacyclicSimplex

/-! ### Cutting at the origin -/

/-- The morphism `[n + 1] ⟶ [n]` of `Λ_∞` with values `j, j + 1, …, j + n + 1` at `0, …, n + 1`. It
splits the interval with index `j` into two. -/
def cutHom (n : ℕ) (j : ℤ) : mk (n + 1) ⟶ mk n :=
  ofFin (n + 1) n (fun k ↦ j + k) (fun _ _ h ↦ by simpa using h) (by simp)

lemma cutHom_apply {j : ℤ} {k : ℕ} (hk : k ≤ n + 1) : cutHom n j k = j + k :=
  ofFin_apply_of_le _ _ _ _ _ k hk

/-- The condition that the interval with index `j` contains the origin. -/
def CutsAt (F : ParacyclicSimplex n) (j : ℤ) : Prop := F j ≤ 0 ∧ 0 ≤ F (j + 1)

lemma exists_cutsAt (F : ParacyclicSimplex n) : ∃ j, F.CutsAt j := by
  have hub (z : ℤ) (hz : F z ≤ 0) : z ≤ 0 + (⌈-F 0⌉ + 1) * ((n : ℤ) + 1) := by
    by_contra! h
    have h₁ := F.monotone_coe h.le
    rw [map_add_mul] at h₁
    have := Int.le_ceil (-F 0)
    push_cast at h₁
    linarith
  have hne : ∃ z, F z ≤ 0 := ⟨0 + ⌊-F 0⌋ * ((n : ℤ) + 1), by
    rw [map_add_mul]
    linarith [Int.floor_le (-F 0)]⟩
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd ⟨_, hub⟩ hne
  exact ⟨j, hj, le_of_not_ge fun h ↦ by linarith [hmax (j + 1) h]⟩

/-- The subdivision of `[0, 1]` cut out by `F`, when the interval with index `j` contains the
origin: its `n + 2` intervals are the right part of this interval, the intervals with indices
`j + 1, …, j + n`, and the left part of the interval with index `j + n + 1`. -/
noncomputable def cut (F : ParacyclicSimplex n) (j : ℤ) (h : F.CutsAt j) :
    StdSimplex ℝ (Fin (n + 2)) :=
  (StdSimplex.equivPrefixSum ℝ (n + 2)).symm ⟨fun k ↦ max 0 (min 1 (F (j + (k : ℕ)))), by
      simpa using (min_le_right _ _).trans h.1, by
      have h₂ : j + ((n + 2 : ℕ) : ℤ) = j + 1 + ((n : ℤ) + 1) := by push_cast; ring
      simp only [Fin.val_last, h₂, map_add_len]
      rw [min_eq_left (by linarith [h.2]), max_eq_right zero_le_one],
    fun i k hik ↦ max_le_max_left _ (min_le_min_left _ (F.monotone_coe (by gcongr; exact hik)))⟩

/-- The prefix sums of `F.cut j` are the values of `F`, cut off at `0` and at `1`. -/
lemma prefixSum_cut {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j) (k : Fin (n + 3)) :
    (F.cut j h).prefixSum k = max 0 (min 1 (F (j + (k : ℕ)))) := by
  rw [cut, StdSimplex.prefixSum_equivPrefixSum_symm]

/-- At `j + 1, …, j + n + 1` the values of `F` lie in `[0, 1]`, and need not be cut off. -/
lemma prefixSum_cut_of_le {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j) {k : ℕ}
    (hk₀ : 0 < k) (hk : k ≤ n + 1) : (F.cut j h).prefixSum ⟨k, by omega⟩ = F (j + k) := by
  have h₁ : F (j + 1) ≤ F (j + k) := F.monotone_coe (by omega)
  have h₂ : F (j + k) ≤ F (j + ((n : ℤ) + 1)) := F.monotone_coe (by omega)
  rw [map_add_len] at h₂
  rw [prefixSum_cut, min_eq_right (by linarith [h.1]), max_eq_right (h.2.trans h₁)]

/-- Gluing the two parts of the interval with index `j` recovers `F` from `F.cut j`. -/
lemma map_cutHom_ofStdSimplex_cut {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j) :
    map (cutHom n j) (ofStdSimplex (F.cut j h)) = F := by
  refine ext_of_le (j + 1) fun k hk ↦ ?_
  have hadj : leftAdjoint (cutHom n j) (j + 1 + k) = (k + 1 : ℕ) := by
    refine le_antisymm ((gc_leftAdjoint _ _ _).2 ?_) ?_
    · rw [cutHom_apply (by omega)]
      push_cast
      omega
    · by_contra! hlt
      have h₁ := (gc_leftAdjoint (cutHom n j) (j + 1 + k) k).1 (by push_cast at hlt; omega)
      rw [cutHom_apply (by omega)] at h₁
      omega
  rw [map_apply, hadj]
  refine (ofStdSimplex_natCast _ ⟨k + 1, by omega⟩).trans ?_
  rw [prefixSum_cut_of_le h k.succ_pos (by omega)]
  congr 1
  push_cast
  ring

/-- A value of `F` at `j, …, j + n + 2` which is a prefix sum of a point of a simplex need not be
cut off. -/
private lemma prefixSum_cut_of_eq {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j)
    {w : StdSimplex ℝ (Fin (n + 1))} {k : Fin (n + 3)} {i : Fin (n + 2)}
    (hi : F (j + (k : ℕ)) = w.prefixSum i) : (F.cut j h).prefixSum k = w.prefixSum i := by
  have h₀ : 0 ≤ w.prefixSum i := by simpa using w.monotone_prefixSum i.zero_le
  have h₁ : w.prefixSum i ≤ 1 := by simpa using w.monotone_prefixSum i.le_last
  rw [prefixSum_cut, hi, min_eq_right h₁, max_eq_right h₀]

/-- If the interval with index `j` starts at the origin, then `F.cut j` is the subdivision of
`[0, 1]` into the intervals with indices `j, …, j + n`, with an interval of length `0` added at the
end. -/
lemma cut_eq_map_last {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j)
    {w : StdSimplex ℝ (Fin (n + 1))} (hw : ofStdSimplex w = map (τZPow n j) F) :
    F.cut j h = w.map (Fin.last (n + 1)).succAbove := by
  refine StdSimplex.prefixSum_injective (funext fun k ↦ ?_)
  rw [StdSimplex.prefixSum_map_succAbove]
  induction k using Fin.lastCases with
  | last => simp
  | cast i =>
    rw [Fin.predAbove_last_castSucc]
    refine prefixSum_cut_of_eq h ?_
    rw [← ofStdSimplex_natCast, hw, map_τZPow_apply, add_comm, Fin.val_castSucc]

/-- If the interval with index `j` ends at the origin, then `F.cut j` is the subdivision of
`[0, 1]` into the intervals with indices `j + 1, …, j + n + 1`, with an interval of length `0` added
at the beginning. -/
lemma cut_eq_map_zero {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j)
    {w : StdSimplex ℝ (Fin (n + 1))} (hw : ofStdSimplex w = map (τZPow n (j + 1)) F) :
    F.cut j h = w.map (0 : Fin (n + 2)).succAbove := by
  refine StdSimplex.prefixSum_injective (funext fun k ↦ ?_)
  rw [StdSimplex.prefixSum_map_succAbove]
  induction k using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Fin.predAbove_zero_succ]
    refine prefixSum_cut_of_eq h ?_
    rw [← ofStdSimplex_natCast, hw, map_τZPow_apply, Fin.val_succ]
    push_cast
    congr 1
    ring

/-- A morphism `f` of `Λ_∞` sends the interval that contains the origin to the interval that
contains the origin. -/
lemma CutsAt.map {F : ParacyclicSimplex m} {j : ℤ} (h : F.CutsAt j) (f : mk m ⟶ mk n) :
    (F.map f).CutsAt (f j) := by
  have gc := gc_leftAdjoint f
  rw [CutsAt, map_apply, map_apply]
  refine ⟨(F.monotone_coe (gc.l_u_le j)).trans h.1, h.2.trans (F.monotone_coe ?_)⟩
  by_contra! hlt
  have := (gc _ _).1 (Int.le_of_lt_add_one hlt)
  omega

/-- If `φ` is the map `k ↦ f (j + k) - f j`, then the subdivision cut out by `F.map f` is the image
of the subdivision cut out by `F` under `φ`. -/
private lemma cut_map {F : ParacyclicSimplex m} {j : ℤ} (h : F.CutsAt j) (f : mk m ⟶ mk n)
    {φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌}
    (hφ : ∀ k : Fin (m + 2), ((φ.toOrderHom k : ℕ) : ℤ) = f (j + k) - f j) :
    (F.map f).cut (f j) (h.map f) = (F.cut j h).map φ := by
  have gc := gc_leftAdjoint f
  have hlast : f (j + ((m : ℤ) + 1)) = f j + ((n : ℤ) + 1) := AddConstMapClass.map_add_const f j
  refine StdSimplex.prefixSum_injective (funext fun k ↦ ?_)
  rcases Nat.eq_zero_or_pos k with hk₀ | hk₀
  · obtain rfl : k = 0 := Fin.ext hk₀
    simp
  rcases (Nat.le_of_lt_succ k.isLt).eq_or_lt with hk | hk
  · obtain rfl : k = Fin.last _ := Fin.ext hk
    exact (StdSimplex.prefixSum_last _).trans (StdSimplex.prefixSum_last _).symm
  -- The left adjoint of `f` sends `f j + k` to `j + k'` with `0 < k' ≤ m + 1`.
  have h₁ : j < leftAdjoint f (f j + (k : ℕ)) := by
    by_contra! hlt
    have := (gc _ _).1 hlt
    omega
  have h₂ : leftAdjoint f (f j + (k : ℕ)) ≤ j + ((m : ℤ) + 1) := (gc _ _).2 (by omega)
  obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h₁.le)
  have h₃ : k' ≤ m + 1 := by omega
  refine (prefixSum_cut_of_le (h.map f) hk₀ (by omega)).trans ?_
  refine Eq.trans ?_ (StdSimplex.prefixSum_map_of_lt_iff (m := m + 2) (g := φ) _ k
    ⟨k', Nat.lt_succ_of_le (h₃.trans (m + 1).le_succ)⟩ fun i ↦ ?_).symm
  · rw [map_apply, prefixSum_cut_of_le h (by omega) h₃, ← hk', add_sub_cancel]
  have h₄ := gc (f j + (k : ℕ)) (j + (i : ℕ))
  have h₅ := hφ i
  -- `φ i` is `φ.toOrderHom i` by definition of the coercion of `φ` to a function.
  change (φ.toOrderHom i : ℕ) < k ↔ (i : ℕ) < k'
  omega

/-- Cutting at the origin is natural in `Λ_∞`: up to the morphisms that split the interval
containing the origin, a morphism of `Λ_∞` acts by a morphism of `Δ`. -/
lemma exists_cut_map {F : ParacyclicSimplex m} {j : ℤ} (h : F.CutsAt j) (f : mk m ⟶ mk n) :
    ∃ φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌, ofSimplex φ ≫ cutHom n (f j) = cutHom m j ≫ f ∧
      (F.map f).cut (f j) (h.map f) = (F.cut j h).map φ := by
  have hlast : f (j + ((m : ℤ) + 1)) = f j + ((n : ℤ) + 1) := AddConstMapClass.map_add_const f j
  have hle (k : Fin (m + 2)) : f j ≤ f (j + k) ∧ f (j + k) ≤ f j + ((n : ℤ) + 1) :=
    ⟨f.monotone_coe (by omega), hlast ▸ f.monotone_coe (by omega)⟩
  let φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkHom
    { toFun k := ⟨(f (j + (k : ℕ)) - f j).toNat, by have := hle k; omega⟩
      monotone' i k hik := by
        have : f (j + (i : ℕ)) ≤ f (j + (k : ℕ)) := f.monotone_coe (by gcongr; exact hik)
        rw [Fin.le_def]
        dsimp only
        omega }
  have hφ (k : Fin (m + 2)) : ((φ.toOrderHom k : ℕ) : ℤ) = f (j + k) - f j :=
    Int.toNat_of_nonneg (sub_nonneg.2 (hle k).1)
  refine ⟨φ, hom_ext_of_le fun r hr ↦ ?_, cut_map h f hφ⟩
  have hr' : r ≤ m + 1 := hr
  rw [ParacyclicCategory.comp_apply, ParacyclicCategory.comp_apply, cutHom_apply hr',
    ofSimplex_apply_of_le φ hr', cutHom_apply (Nat.le_of_lt_succ (φ.toOrderHom _).isLt),
    hφ ⟨r, by omega⟩]
  exact add_sub_cancel _ _

/-- The weights of `F.cut j` depend continuously on `F`. -/
lemma continuous_cut (j : ℤ) :
    Continuous fun F : {F | CutsAt (n := n) F j} ↦ F.val.cut j F.property := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff]
  refine continuous_pi fun k ↦ ?_
  simp only [Function.comp_def, cut, StdSimplex.weights_equivPrefixSum_symm_apply]
  have hc (x : ℤ) : Continuous fun F : {F | CutsAt (n := n) F j} ↦ F.val x :=
    (continuous_apply x).comp continuous_subtypeVal
  exact (continuous_const.max (continuous_const.min (hc _))).sub
    (continuous_const.max (continuous_const.min (hc _)))

lemma isClosed_cutsAt (j : ℤ) : IsClosed {F | CutsAt (n := n) F j} :=
  (isClosed_le (continuous_apply j) continuous_const).inter
    (isClosed_le continuous_const (continuous_apply (j + 1)))

/-- Near a given point, only finitely many intervals contain the origin. -/
lemma locallyFinite_cutsAt :
    LocallyFinite fun j ↦ {F | CutsAt (n := n) F j} := fun F₀ ↦ by
  obtain ⟨N, hN⟩ := exists_nat_gt (abs (F₀ 0))
  refine ⟨{F | abs (F 0) < N}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds hN,
    (Set.finite_Icc (-(N * ((n : ℤ) + 1)) - 1) (N * ((n : ℤ) + 1))).subset ?_⟩
  rintro j ⟨F, ⟨h₁, h₂⟩, hF⟩
  have hlo := map_add_mul F 0 (-N)
  have hhi := map_add_mul F 0 N
  rw [Set.mem_ofPred_eq, abs_lt] at hF
  rw [zero_add] at hlo hhi
  push_cast at hlo hhi
  constructor
  · by_contra! hlt
    linarith [F.monotone_coe (show j + 1 ≤ -N * ((n : ℤ) + 1) by linarith)]
  · by_contra! hlt
    linarith [F.monotone_coe hlt.le]

end ParacyclicSimplex

/-! ### Characteristic maps -/

namespace ParacyclicCategory

open ParacyclicSimplex

variable {X : ParacyclicCategoryᵒᵖ ⥤ Type u}

/-- The point of the realization of a paracyclic set given by a point of the topological simplex.
This is `SSet.toTopObjMk`, for a simplex written as an element of `X.obj (op (mk n))`. -/
private noncomputable def pt (x : X.obj (op (mk n))) (w : StdSimplex ℝ (Fin (n + 1))) :
    |fromSimplex.op ⋙ X| :=
  toTopObjMk (X := fromSimplex.op ⋙ X) x w

private lemma pt_map (φ : ⦋m⦌ ⟶ ⦋n⦌) (x : X.obj (op (mk n))) (w : StdSimplex ℝ (Fin (m + 1))) :
    pt (X.map (ofSimplex φ).op x) w = pt x (w.map φ) := by
  rw [ofSimplex_eq]
  exact toTopObjMk_map (X := fromSimplex.op ⋙ X) φ x w

/-- The point of the realization given by a point `F` of the paracyclic simplex, computed by cutting
at the origin in the interval with index `j`. -/
private noncomputable def cutPt (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) (j : ℤ)
    (h : F.CutsAt j) : |fromSimplex.op ⋙ X| :=
  pt (X.map (cutHom n j).op x) (F.cut j h)

private lemma ofSimplex_δ_apply (i : Fin (n + 2)) {r : ℕ} (hr : r ≤ n) :
    ofSimplex (SimplexCategory.δ i) r = if r < (i : ℕ) then (r : ℤ) else r + 1 := by
  rw [ofSimplex_eq]
  exact fromSimplex_map_δ_apply_natCast i hr

private lemma cutPt_eq_of_apply_eq_zero (x : X.obj (op (mk n))) {F : ParacyclicSimplex n} {j : ℤ}
    (h : F.CutsAt j) {w : StdSimplex ℝ (Fin (n + 1))} (hw : ofStdSimplex w = map (τZPow n j) F) :
    cutPt x F j h = pt (X.map (τZPow n (-j)).op x) w := by
  have hcomp : ofSimplex (SimplexCategory.δ (Fin.last (n + 1))) ≫ cutHom n j = τZPow n (-j) :=
    hom_ext_of_le fun r hr ↦ by
      have hr' : r ≤ n := hr
      rw [ParacyclicCategory.comp_apply, ofSimplex_δ_apply _ hr',
        ite_eq_left (by rw [Fin.val_last]; omega), cutHom_apply (by omega), τZPow_apply]
      ring
  rw [cutPt, cut_eq_map_last h hw, ← hcomp, op_comp, X.map_comp]
  exact (pt_map (SimplexCategory.δ (Fin.last (n + 1))) _ w).symm

private lemma cutPt_eq_of_apply_add_one_eq_zero (x : X.obj (op (mk n))) {F : ParacyclicSimplex n}
    {j : ℤ} (h : F.CutsAt j) {w : StdSimplex ℝ (Fin (n + 1))}
    (hw : ofStdSimplex w = map (τZPow n (j + 1)) F) :
    cutPt x F j h = pt (X.map (τZPow n (-(j + 1))).op x) w := by
  have hcomp : ofSimplex (SimplexCategory.δ (0 : Fin (n + 2))) ≫ cutHom n j = τZPow n (-(j + 1)) :=
    hom_ext_of_le fun r hr ↦ by
      have hr' : r ≤ n := hr
      rw [ParacyclicCategory.comp_apply, ofSimplex_δ_apply _ hr',
        ite_eq_right (by simp), ← Nat.cast_succ, cutHom_apply (by omega), τZPow_apply]
      push_cast
      ring
  rw [cutPt, cut_eq_map_zero h hw, ← hcomp, op_comp, X.map_comp]
  exact (pt_map (SimplexCategory.δ (0 : Fin (n + 2))) _ w).symm

/-- The point does not depend on the interval containing the origin at which one cuts. -/
private lemma cutPt_eq_cutPt (x : X.obj (op (mk n))) {F : ParacyclicSimplex n} {i j : ℤ}
    (hi : F.CutsAt i) (hj : F.CutsAt j) : cutPt x F i hi = cutPt x F j hj := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (le_of_not_ge hij)).symm
  induction j, hij using Int.leInduction with
  | base => rfl
  | succ j hij ih =>
    -- The interval with index `j` ends at the origin, where the interval with index `j + 1` starts.
    have h₀ : F (j + 1) = 0 := le_antisymm hj.1 (hi.2.trans (F.monotone_coe (by omega)))
    have hj' : F.CutsAt j := ⟨(F.monotone_coe (by omega)).trans hj.1, h₀.ge⟩
    obtain ⟨w, hw⟩ := exists_ofStdSimplex_eq (F := map (τZPow n (j + 1)) F) (by simpa using h₀)
    rw [ih hj', cutPt_eq_of_apply_add_one_eq_zero x hj' hw, cutPt_eq_of_apply_eq_zero x hj hw]

/-- The characteristic map of a simplex `x` of a paracyclic set `X`, from the topological paracyclic
simplex to the realization of `X`. -/
noncomputable def realize (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) :
    |fromSimplex.op ⋙ X| :=
  cutPt x F _ F.exists_cutsAt.choose_spec

private lemma realize_eq_cutPt (x : X.obj (op (mk n))) {F : ParacyclicSimplex n} {j : ℤ}
    (h : F.CutsAt j) : realize x F = cutPt x F j h :=
  cutPt_eq_cutPt x _ h

/-- The value of the characteristic map at `F`, computed by cutting at the origin in the interval
with index `j`. -/
lemma realize_eq (x : X.obj (op (mk n))) {F : ParacyclicSimplex n} {j : ℤ} (h : F.CutsAt j) :
    realize x F =
      toTopObjMk (X := fromSimplex.op ⋙ X) (n := n + 1) (X.map (cutHom n j).op x) (F.cut j h) :=
  realize_eq_cutPt x h

/-- On the topological simplex, `realize x` is the characteristic map of the simplicial set. -/
@[simp]
lemma realize_ofStdSimplex (x : X.obj (op (mk n))) (w : StdSimplex ℝ (Fin (n + 1))) :
    realize x (ofStdSimplex w) = toTopObjMk (X := fromSimplex.op ⋙ X) x w := by
  have h : (ofStdSimplex w).CutsAt 0 :=
    ⟨(ofStdSimplex_zero w).le, (ofStdSimplex_zero w).ge.trans (monotone_coe _ (by simp))⟩
  rw [realize_eq_cutPt x h, cutPt_eq_of_apply_eq_zero x h (w := w) (by simp), neg_zero, τZPow_zero,
    op_id, X.map_id]
  -- What is left is the definition of `pt`.
  rfl

/-- **The characteristic maps are natural in the paracyclic category.** -/
@[simp]
lemma realize_map (f : mk m ⟶ mk n) (x : X.obj (op (mk n))) (F : ParacyclicSimplex m) :
    realize (X.map f.op x) F = realize x (F.map f) := by
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  obtain ⟨φ, hφ, hcut⟩ := exists_cut_map hj f
  rw [realize_eq_cutPt _ hj, realize_eq_cutPt x (hj.map f), cutPt, cutPt, hcut, ← pt_map,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← X.map_comp, ← X.map_comp,
    ← op_comp, ← op_comp, hφ]

/-- The characteristic maps are continuous. -/
@[fun_prop]
lemma continuous_realize (x : X.obj (op (mk n))) : Continuous (realize x) := by
  refine locallyFinite_cutsAt.continuous
    (eq_univ_of_forall fun F ↦ mem_iUnion.2 F.exists_cutsAt) isClosed_cutsAt fun j ↦ ?_
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((continuous_toTopObjMk _).comp (continuous_cut j)).congr fun F ↦
    (realize_eq x F.property).symm

/-! ### The action of the real line -/

/-- The action of `ℝ` on the realization of a paracyclic set, as a continuous family of paths. -/
private noncomputable def orbitMap (X : ParacyclicCategoryᵒᵖ ⥤ Type u) :
    C(|fromSimplex.op ⋙ X|, C(ℝ, |fromSimplex.op ⋙ X|)) :=
  toTopDesc
    (fun n x ↦ ContinuousMap.curry
      ⟨fun p : StdSimplex ℝ (Fin (n + 1)) × ℝ ↦
          realize (n := n) (X := X) x (p.2 +ᵥ ofStdSimplex p.1),
        (continuous_realize _).comp
          (continuous_snd.vadd (continuous_ofStdSimplex.comp continuous_fst))⟩)
    fun m n φ x w ↦ ContinuousMap.ext fun θ ↦ by
      have h := realize_map (ofSimplex φ) x (θ +ᵥ ofStdSimplex w)
      rw [map_vadd, map_ofSimplex_ofStdSimplex, ofSimplex_eq] at h
      exact h

private lemma orbitMap_pt (x : X.obj (op (mk n))) (w : StdSimplex ℝ (Fin (n + 1))) (θ : ℝ) :
    orbitMap X (pt x w) θ = realize x (θ +ᵥ ofStdSimplex w) := by
  rw [orbitMap, pt]
  exact DFunLike.congr_fun (toTopDesc_toTopObjMk _ _ (X := fromSimplex.op ⋙ X) x w) θ

private lemma orbitMap_realize (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) (θ : ℝ) :
    orbitMap X (realize x F) θ = realize x (θ +ᵥ F) := by
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  rw [realize_eq_cutPt x hj, cutPt, orbitMap_pt, realize_map, map_vadd,
    map_cutHom_ofStdSimplex_cut]

/-- Every point of the realization is a value of a characteristic map. -/
lemma exists_realize_eq (p : |fromSimplex.op ⋙ X|) :
    ∃ (n : ℕ) (x : X.obj (op (mk n))) (F : ParacyclicSimplex n), realize x F = p := by
  obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk p
  exact ⟨n, x, ofStdSimplex w, realize_ofStdSimplex x w⟩

/-- **The action of the real line on the realization of a paracyclic set.** It is given by the
translations of the topological paracyclic simplices. -/
@[no_expose]
noncomputable instance : AddAction ℝ |fromSimplex.op ⋙ X| where
  vadd θ p := orbitMap X p θ
  zero_vadd p := by
    obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
    exact (orbitMap_realize x F 0).trans (by rw [zero_vadd])
  add_vadd θ η p := by
    obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
    refine (orbitMap_realize x F _).trans (Eq.trans ?_ (congrArg (orbitMap X · θ)
      (orbitMap_realize x F η)).symm)
    rw [orbitMap_realize, add_vadd]

/-- The characteristic maps commute with the actions of `ℝ`. -/
lemma vadd_realize (θ : ℝ) (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) :
    θ +ᵥ realize x F = realize x (θ +ᵥ F) :=
  orbitMap_realize x F θ

instance : ContinuousVAdd ℝ |fromSimplex.op ⋙ X| where
  continuous_vadd := (ContinuousMap.continuous_uncurry_of_continuous (orbitMap X)).comp
    continuous_swap

/-- Translation by `1` is given by the operators `τ_n ^ (n + 1)` on simplices. -/
lemma one_vadd_realize (x : X.obj (op (mk n))) (F : ParacyclicSimplex n) :
    (1 : ℝ) +ᵥ realize x F = realize (X.map (τZPow n ((n : ℤ) + 1)).op x) F := by
  rw [vadd_realize, one_vadd, realize_map]

/-- The realization of a morphism of paracyclic sets commutes with the characteristic maps. -/
@[simp]
lemma toTop_map_realize {Y : ParacyclicCategoryᵒᵖ ⥤ Type u} (f : X ⟶ Y) (x : X.obj (op (mk n)))
    (F : ParacyclicSimplex n) :
    toTop.map (Functor.whiskerLeft fromSimplex.op f) (realize x F) =
      realize (f.app (op (mk n)) x) F := by
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  rw [realize_eq_cutPt x hj, realize_eq_cutPt _ hj, cutPt, cutPt, ← NatTrans.naturality_apply]
  exact toTop_map_toTopObjMk (Functor.whiskerLeft fromSimplex.op f) (n := n + 1) _ _

/-- The realization of a morphism of paracyclic sets commutes with the actions of `ℝ`. -/
lemma toTop_map_vadd {Y : ParacyclicCategoryᵒᵖ ⥤ Type u} (f : X ⟶ Y) (θ : ℝ)
    (p : |fromSimplex.op ⋙ X|) :
    toTop.map (Functor.whiskerLeft fromSimplex.op f) (θ +ᵥ p) =
      θ +ᵥ toTop.map (Functor.whiskerLeft fromSimplex.op f) p := by
  obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
  rw [vadd_realize, toTop_map_realize, toTop_map_realize, vadd_realize]

/-! ### Representable paracyclic sets -/

/-- The map from the realization of `Λ_∞(-, [n])` to the topological paracyclic simplex which sends
the point `F` of the simplex `f : [m] ⟶ [n]` to the image of `F` under `f`. -/
private noncomputable def fromRepresentable (n : ℕ) :
    C(|fromSimplex.op ⋙ yoneda.obj (mk n)|, ParacyclicSimplex n) :=
  toTopDesc
    (fun m (f : mk m ⟶ mk n) ↦
      ⟨fun w ↦ (ofStdSimplex w).map f, (continuous_map f).comp continuous_ofStdSimplex⟩)
    fun l m φ (f : mk m ⟶ mk n) w ↦ by
      have h : (ofStdSimplex w).map (ofSimplex φ ≫ f) = (ofStdSimplex (w.map φ)).map f := by
        rw [map_comp, map_ofSimplex_ofStdSimplex]
      rw [ofSimplex_eq] at h
      exact h

private lemma fromRepresentable_realize (f : mk m ⟶ mk n) (F : ParacyclicSimplex m) :
    fromRepresentable n (realize (X := yoneda.obj (mk n)) f F) = F.map f := by
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  have h : fromRepresentable n (realize (X := yoneda.obj (mk n)) f F) =
      (ofStdSimplex (F.cut j hj)).map (cutHom m j ≫ f) := by
    rw [realize_eq_cutPt _ hj]
    exact toTopDesc_toTopObjMk (X := fromSimplex.op ⋙ yoneda.obj (mk n)) _ _ (n := m + 1)
      (cutHom m j ≫ f) _
  rw [h, map_comp, map_cutHom_ofStdSimplex_cut]

/-- **The realization of the representable paracyclic set `Λ_∞(-, [n])` is the topological
paracyclic simplex**, by the characteristic map of the identity of `[n]`. -/
noncomputable def realizeHomeomorph (n : ℕ) :
    ParacyclicSimplex n ≃ₜ |fromSimplex.op ⋙ yoneda.obj (mk n)| where
  toFun := realize (X := yoneda.obj (mk n)) (𝟙 (mk n))
  invFun := fromRepresentable n
  left_inv F := (fromRepresentable_realize _ F).trans (map_id F)
  right_inv p := by
    obtain ⟨m, f, F, rfl⟩ := exists_realize_eq p
    rw [fromRepresentable_realize]
    refine (realize_map (X := yoneda.obj (mk n)) f (𝟙 (mk n)) F).symm.trans ?_
    exact congrArg (realize · F) (Category.comp_id f)
  continuous_toFun := continuous_realize _
  continuous_invFun := (fromRepresentable n).continuous

@[simp]
lemma realizeHomeomorph_apply (F : ParacyclicSimplex n) :
    realizeHomeomorph n F = realize (X := yoneda.obj (mk n)) (𝟙 (mk n)) F :=
  (rfl)

@[simp]
lemma realizeHomeomorph_symm_realize (f : mk m ⟶ mk n) (F : ParacyclicSimplex m) :
    (realizeHomeomorph n).symm (realize (X := yoneda.obj (mk n)) f F) = F.map f :=
  fromRepresentable_realize f F

/-- The identification of the realization of `Λ_∞(-, [n])` commutes with the actions of `ℝ`. -/
lemma realizeHomeomorph_vadd (θ : ℝ) (F : ParacyclicSimplex n) :
    realizeHomeomorph n (θ +ᵥ F) = θ +ᵥ realizeHomeomorph n F := by
  rw [realizeHomeomorph_apply, realizeHomeomorph_apply, vadd_realize]

end ParacyclicCategory

end TauCeti
