/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Subfield.Defs
public import TauCeti.Combinatorics.Tiling.Rectangle.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.BoxIntegral.Partition.Additive
import TauCeti.Order.Interval.Set.RealGrid

/-!
# Commensurable tiles and Dehn's theorem on squared rectangles

Consider a tiling of the rectangle `[0, W) × [0, H)` by finitely many rectangles of width `a i`
and height `b i`. This file proves that if every ratio `a i / b i` is rational, then so are
`H / W` and all the ratios `a i / W` and `b i / W`, and deduces Dehn's theorem.

* `TauCeti.RectTiling.sum_apply_apply`: a biadditive function of width and height is additive
  over a finite tiling, `∑ i, B (a i) (b i) = B W H`.
* `TauCeti.RectTiling.b_div_W_mem`, `TauCeti.RectTiling.a_div_W_mem` and
  `TauCeti.RectTiling.H_div_W_mem`: if all `a i / b i` lie in a subfield `K` of `ℝ`, then so do
  `b i / W`, `a i / W` and `H / W`.
* `TauCeti.RectTiling.exists_rat_of_forall_exists_rat`: the case `K = ℚ`.
* `TauCeti.exists_squared_tiling_iff`: **Dehn's theorem**. A rectangle with `W, H > 0` can be
  tiled by finitely many squares if and only if `H / W` is rational.

## The argument

Let `f : ℝ → K` be `K`-linear with `f W = 0`. Additivity for `B a b = f a * f b` gives
`∑ i, (a i / b i) * f (b i) ^ 2 = f W * f H = 0`, and all terms are nonnegative, so `f (b i) = 0`
for every `i`. As this holds for every such `f`, each `b i` is a `K`-multiple of `W`. Hence so is
`a i`, and `H / W = ∑ i, (a i / W) * (b i / W)` by the area identity.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340: (2.14), p. 316, for tilings by squares, where
  the theorem is attributed to Dehn, and §10.1, p. 339, for tilings by rectangles. The proof there
  goes through the electrical network of the tiling. The proof here does not use the network, and
  it allows any subfield of `ℝ` in place of `ℚ`.
* B. Blander and D. Lo, *Tilings*, University of Washington REU notes (1997), Theorem 2.2, p. 5,
  for the rationality of `H / W`.
* A. Putman, *Tiling rectangles by squares*, note (2020), Theorem 0.1, p. 1, for Dehn's theorem.
* M. Dehn, *Über Zerlegung von Rechtecken in Rechtecke*, Math. Ann. 57 (1903), 314–332,
  the original source, cited here through Brooks, Smith, Stone and Tutte and through Putman.
* J. Matoušek, *Thirty-three Miniatures*, American Mathematical Society (2010), for the
  use of a `ℚ`-linear function and of `∑ i, f (a i) * f (b i) = f W * f H`.
  There `f` takes the values `1` and `-1` on the two sides. Taking `f W = 0` instead gives the
  sides of the tiles as well.
-/

public section

noncomputable section

open Function Set BoxIntegral

namespace TauCeti

namespace RectTiling

/-! ### Additivity over a tiling -/

/-- The reflection through the origin of the rectangle `[x, x + a) × [y, y + b)`. It is a box,
since boxes are open below and closed above. -/
private def tileBox (x y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Box (Fin 2) where
  lower := ![-(x + a), -(y + b)]
  upper := ![-x, -y]
  lower_lt_upper := by simp [Fin.forall_fin_two, ha, hb]

/-- A point lies in the reflected rectangle exactly when its negative lies in the rectangle. -/
private theorem mem_tileBox {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : Fin 2 → ℝ} :
    p ∈ tileBox x y ha hb ↔ -p 0 ∈ Ico x (x + a) ∧ -p 1 ∈ Ico y (y + b) := by
  simp [tileBox, Box.mem_def, Fin.forall_fin_two, neg_lt, le_neg, and_comm]

/-- On a reflected rectangle, `BoxAdditiveMap.ofBiadditive B` takes the value of `B` at its width
and height. -/
private theorem ofBiadditive_tileBox {M : Type*} [AddCommMonoid M] (B : ℝ →+ ℝ →+ M)
    (x y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    BoxAdditiveMap.ofBiadditive B (tileBox x y ha hb) = B a b := by
  simp [tileBox]

variable {ι : Type*} (D : RectTiling ι)

/-- A biadditive function `B` of width and height is additive over a finite tiling: its values at
the tiles add up to its value at the tiled rectangle. -/
theorem sum_apply_apply {M : Type*} [AddCommMonoid M] [Fintype ι] (B : ℝ →+ ℝ →+ M) :
    ∑ i, B (D.a i) (D.b i) = B D.W D.H := by
  classical
  let J (i : ι) : Box (Fin 2) := tileBox (D.x i) (D.y i) (D.a_pos i) (D.b_pos i)
  have hJ {i j : ι} {p : Fin 2 → ℝ} (hi : p ∈ J i) (hj : p ∈ J j) : i = j :=
    D.eq_of_mem_tile ((mem_tileBox _ _).1 hi).1 ((mem_tileBox _ _).1 hj).1
      ((mem_tileBox _ _).1 hi).2 ((mem_tileBox _ _).1 hj).2
  have hinj : Injective J := fun i j h => hJ (J i).upper_mem (h ▸ (J i).upper_mem)
  let π : Prepartition (tileBox 0 0 D.W_pos D.H_pos) :=
    { boxes := Finset.univ.image J
      le_of_mem' := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
          forall_apply_eq_imp_iff, Box.le_def]
        intro i p hp
        rw [mem_tileBox] at hp ⊢
        simpa using D.tile_subset i (mk_mem_prod hp.1 hp.2)
      pairwiseDisjoint := by
        simp only [Finset.coe_image, Finset.coe_univ, image_univ]
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
        exact disjoint_left.2 fun p hi hj => hij (congrArg J (hJ hi hj)) }
  have hπ : π.IsPartition := by
    intro p hp
    rw [mem_tileBox, zero_add, zero_add] at hp
    obtain ⟨i, hi⟩ := D.exists_mem_tile hp.1 hp.2
    exact ⟨J i, Finset.mem_image_of_mem J (Finset.mem_univ i), (mem_tileBox _ _).2 hi⟩
  simpa only [π, J, Finset.sum_image hinj.injOn, ofBiadditive_tileBox] using
    (BoxAdditiveMap.ofBiadditive B).sum_partition_boxes le_top hπ

/-! ### Commensurable tiles -/

section Subfield

variable [Finite ι] {K : Subfield ℝ}

/-- If all ratios `a i / b i` lie in `K`, a `K`-linear function `ℝ → K` that vanishes at the width
of the rectangle vanishes at the height of every tile. -/
private theorem apply_b_eq_zero (h : ∀ i, D.a i / D.b i ∈ K) (f : ℝ →ₗ[K] K) (hf : f D.W = 0)
    (i : ι) : f (D.b i) = 0 := by
  cases nonempty_fintype ι
  have ha (j : ι) : f (D.a j) = ⟨_, h j⟩ * f (D.b j) := by
    rw [← smul_eq_mul, ← map_smul, Subfield.smul_def, smul_eq_mul,
      div_mul_cancel₀ _ (D.b_pos j).ne']
  have hr (j : ι) : (0 : K) < ⟨_, h j⟩ := div_pos (D.a_pos j) (D.b_pos j)
  have hsum : ∑ j, f (D.a j) * f (D.b j) = 0 := by
    simpa [hf] using D.sum_apply_apply
      ((AddMonoidHom.mul.comp f.toAddMonoidHom).compl₂ f.toAddMonoidHom)
  simp only [ha, mul_assoc] at hsum
  rw [Finset.sum_eq_zero_iff_of_nonneg
    fun j _ => mul_nonneg (hr j).le (mul_self_nonneg _)] at hsum
  simpa [(hr i).ne'] using hsum i (Finset.mem_univ i)

/-- In a finite tiling, if the ratio of width to height of every tile lies in a subfield `K` of
`ℝ`, then so does the ratio of the height of each tile to the width of the rectangle. -/
theorem b_div_W_mem (h : ∀ i, D.a i / D.b i ∈ K) (i : ι) : D.b i / D.W ∈ K := by
  by_contra hi
  have hmem : D.b i ∉ Submodule.span K {D.W} := fun hb => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hb
    rw [← hc, Subfield.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ D.W_pos.ne'] at hi
    exact hi c.property
  obtain ⟨f, hfb, hf⟩ := Submodule.exists_le_ker_of_notMem hmem
  exact hfb (D.apply_b_eq_zero h f (hf (Submodule.mem_span_singleton_self _)) i)

/-- In a finite tiling, if the ratio of width to height of every tile lies in a subfield `K` of
`ℝ`, then so does the ratio of the width of each tile to the width of the rectangle. -/
theorem a_div_W_mem (h : ∀ i, D.a i / D.b i ∈ K) (i : ι) : D.a i / D.W ∈ K := by
  rw [← div_mul_div_cancel₀ (D.b_pos i).ne']
  exact mul_mem (h i) (D.b_div_W_mem h i)

/-- In a finite tiling, if the ratio of width to height of every tile lies in a subfield `K` of
`ℝ`, then so does the ratio of the height of the rectangle to its width. -/
theorem H_div_W_mem (h : ∀ i, D.a i / D.b i ∈ K) : D.H / D.W ∈ K := by
  cases nonempty_fintype ι
  -- The areas of the tiles add up to the area of the rectangle.
  have harea : ∑ i, D.a i * D.b i = D.W * D.H := by
    simpa only [AddMonoidHom.mul_apply] using D.sum_apply_apply AddMonoidHom.mul
  have hsum : ∑ i, D.a i / D.W * (D.b i / D.W) = D.H / D.W := by
    simp only [div_mul_div_comm]
    rw [← Finset.sum_div, harea, mul_div_mul_left _ _ D.W_pos.ne']
  exact hsum ▸ sum_mem fun i _ => mul_mem (D.a_div_W_mem h i) (D.b_div_W_mem h i)

/-- **Commensurable tiles give a commensurable rectangle.** In a finite tiling, if the ratio of
width to height of every tile is rational, then so is the ratio of the height of the rectangle to
its width, and so are the ratios of the sides of every tile to the width of the rectangle. -/
theorem exists_rat_of_forall_exists_rat (h : ∀ i, ∃ q : ℚ, D.a i / D.b i = q) :
    (∃ q : ℚ, D.H / D.W = q) ∧ ∀ i, (∃ q : ℚ, D.a i / D.W = q) ∧ ∃ q : ℚ, D.b i / D.W = q := by
  have hK (r : ℝ) : (∃ q : ℚ, r = q) ↔ r ∈ (Rat.castHom ℝ).fieldRange := by simp [eq_comm]
  simp only [hK] at h ⊢
  exact ⟨D.H_div_W_mem h, fun i => ⟨D.a_div_W_mem h i, D.b_div_W_mem h i⟩⟩

end Subfield

/-! ### Grids -/

/-- For `k, m > 0` and `u, v > 0`, the rectangle `[0, k u) × [0, m v)` has a tiling by `k * m`
rectangles of width `u` and height `v`. -/
theorem exists_grid {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ D : RectTiling (Fin (k * m)), D.W = k * u ∧ D.H = m * v ∧ ∀ i, D.a i = u ∧ D.b i = v := by
  let e : Fin (k * m) ≃ Fin k × Fin m := finProdFinEquiv.symm
  let tile (p : Fin k × Fin m) : Set (ℝ × ℝ) :=
    Ico (p.1 * u) (p.1 * u + u) ×ˢ Ico (p.2 * v) (p.2 * v + v)
  have hcells (w : ℝ) (n : ℕ) :
      Pairwise (Disjoint on fun r : Fin n => Ico (r * w) (r * w + w)) := fun r s hrs => by
    simpa [onFun, Real.gridCell_eq_Ico, add_one_mul] using
      Real.pairwise_disjoint_gridCell w (Nat.cast_injective.ne (Fin.val_injective.ne hrs))
  have hdisj : Pairwise (Disjoint on tile) := fun p q hpq => disjoint_prod.2 <|
    (not_and_or.1 (Prod.ext_iff.not.1 hpq)).imp (fun h => hcells u k h) fun h => hcells v m h
  have hunion : ⋃ i, tile (e i) = Ico 0 (k * u) ×ˢ Ico 0 (m * v) := by
    rw [e.surjective.iUnion_comp tile, iUnion_prod (fun r : Fin k => Ico (r * u) (r * u + u))
      fun s : Fin m => Ico (s * v) (s * v + v), Real.iUnion_Ico_natCast_mul,
      Real.iUnion_Ico_natCast_mul]
  exact ⟨{
    W := k * u
    H := m * v
    x i := (e i).1 * u
    y i := (e i).2 * v
    a _ := u
    b _ := v
    W_pos := by positivity
    H_pos := by positivity
    a_pos _ := hu
    b_pos _ := hv
    pairwise_disjoint := hdisj.comp_of_injective e.injective
    iUnion_eq := hunion }, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The hypothesis of `exists_rat_of_forall_exists_rat` is needed: a rectangle with sides `1` and
`√2`, tiled by itself, has an irrational ratio of height to width. -/
example : ∃ D : RectTiling (Fin 1), ¬ ∃ q : ℚ, D.H / D.W = q := by
  obtain ⟨D, hW, hH, -⟩ := exists_grid one_pos one_pos one_pos (Real.sqrt_pos.2 two_pos)
  refine ⟨D, fun ⟨q, hq⟩ => irrational_sqrt_two ⟨q, ?_⟩⟩
  simpa [hW, hH] using hq.symm

/-- A tiling of the `2 × 2` square by four rectangles, not all squares, whose ratios of width to
height are `3 / 2`, `1 / 4`, `1 / 2` and `1`. -/
example : ∃ D : RectTiling (Fin 4), D.W = 2 ∧ D.H = 2 ∧
    ∀ i, D.a i / D.b i = ![3 / 2, 1 / 4, 1 / 2, 1] i :=
  ⟨{ W := 2
     H := 2
     x := ![0, 3 / 2, 0, 1 / 2]
     y := ![0, 0, 1, 1]
     a := ![3 / 2, 1 / 2, 1 / 2, 1]
     b := ![1, 2, 1, 1]
     W_pos := two_pos
     H_pos := two_pos
     a_pos := by simp [Fin.forall_fin_succ]
     b_pos := by simp [Fin.forall_fin_succ]
     pairwise_disjoint := by
       simp only [Pairwise, onFun, disjoint_left, Prod.forall, mem_prod, mem_Ico,
         Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
       grind
     iUnion_eq := by
       ext ⟨s, t⟩
       simp only [mem_iUnion, Fin.exists_fin_succ, mem_prod, mem_Ico, Matrix.cons_val_zero,
         Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
       grind }, rfl, rfl, by norm_num [Fin.forall_fin_succ]⟩

end RectTiling

/-! ### Dehn's theorem -/

/-- **Dehn's theorem.** For `W > 0` and `H > 0`, the rectangle `[0, W) × [0, H)` can be tiled by
finitely many squares if and only if `H / W` is rational. -/
theorem exists_squared_tiling_iff {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    (∃ (n : ℕ) (D : RectTiling (Fin n)), D.W = W ∧ D.H = H ∧ ∀ i, D.a i = D.b i) ↔
      ∃ q : ℚ, H / W = q := by
  constructor
  · rintro ⟨n, D, rfl, rfl, hD⟩
    exact (D.exists_rat_of_forall_exists_rat fun i =>
      ⟨1, by rw [hD, div_self (D.b_pos i).ne', Rat.cast_one]⟩).1
  · rintro ⟨q, hq⟩
    have hq0 : 0 < q := by exact_mod_cast hq ▸ div_pos hH hW
    lift q to ℚ≥0 using hq0.le
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
    have hHW : H = q.num * (W / q.den) := by
      rw [← mul_comm_div, ← NNRat.cast_def, ← div_eq_iff hW.ne', hq]
      norm_cast
    obtain ⟨D, hDW, hDH, hD⟩ := RectTiling.exists_grid q.den_pos (NNRat.num_pos.2 (mod_cast hq0))
      (div_pos hW (Nat.cast_pos.2 q.den_pos)) (div_pos hW (Nat.cast_pos.2 q.den_pos))
    exact ⟨_, D, hDW.trans (mul_div_cancel₀ _ hden), hDH.trans hHW.symm,
      fun i => (hD i).1.trans (hD i).2.symm⟩

/-- The rectangle of width `33` and height `32` can be tiled by finitely many squares. -/
example : ∃ (n : ℕ) (D : RectTiling (Fin n)), D.W = 33 ∧ D.H = 32 ∧ ∀ i, D.a i = D.b i :=
  (exists_squared_tiling_iff (by norm_num) (by norm_num)).2 ⟨32 / 33, by norm_num⟩

/-- The rectangle of width `1` and height `√2` cannot be tiled by finitely many squares. -/
example : ¬ ∃ (n : ℕ) (D : RectTiling (Fin n)), D.W = 1 ∧ D.H = √2 ∧ ∀ i, D.a i = D.b i := by
  rw [exists_squared_tiling_iff one_pos (Real.sqrt_pos.2 two_pos), div_one]
  exact fun ⟨q, hq⟩ => irrational_sqrt_two ⟨q, hq.symm⟩

end TauCeti
