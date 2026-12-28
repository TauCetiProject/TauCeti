/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Combinatorics.Tiling.Rectangle.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Combinatorics.Tiling.Rectangle.Commensurable
import TauCeti.Topology.Order.Interval.Prod

/-!
# Rectangle tilings by closed tiles

A `TauCeti.RectTiling` partitions a half-open rectangle into half-open tiles. Classically one
tiles a closed rectangle by closed tiles that may share boundary points but have disjoint
interiors. This file shows that for finitely many tiles the two notions agree.

* `TauCeti.RectTiling.pairwise_disjoint_interior_Icc_prod_Icc` and
  `TauCeti.RectTiling.iUnion_Icc_prod_Icc`: closing the tiles of a finite tiling gives closed
  tiles with disjoint interiors whose union is the closed rectangle.
* `TauCeti.RectTiling.ofClosed`: conversely, finitely many closed tiles with disjoint interiors
  whose union is the closed rectangle form a tiling with the same coordinates and sides. Applied
  to the closed tiles of a finite tiling it returns that tiling
  (`TauCeti.RectTiling.ofClosed_eq_self`).

Every theorem on finite rectangle tilings therefore applies to closed tiles. In particular,
`TauCeti.exists_closed_squared_tiling_iff` is Dehn's theorem for closed squares: a closed
rectangle is a union of finitely many closed squares with disjoint interiors if and only if its
sides are commensurable.

Finiteness is needed. The tiles `[1 - 1 / n, 1 - 1 / (n + 1)) × [0, 1)` with `n ≥ 1` partition
`[0, 1) × [0, 1)`, but the closed tiles miss the side `{1} × [0, 1]` of the closed square.

The coordinates of the tiles enter only through `Set.iUnion_Ico_prod_Ico_eq_iff`, which compares
the two unions, and through the endpoint criteria for two intervals to be disjoint.

## References

* A. Putman, *Tiling rectangles by squares*, note (2020), Theorem 0.1, p. 1, for Dehn's theorem.
-/

public section

noncomputable section

open Function Set

namespace TauCeti

namespace RectTiling

variable {ι : Type*}

/-- Two nondegenerate half-open rectangles are disjoint exactly when the closed rectangles with
the same sides have disjoint interiors. -/
private theorem disjoint_interior_Icc_prod_Icc_iff {x x' y y' a a' b b' : ℝ} :
    Disjoint (interior (Icc x (x + a) ×ˢ Icc y (y + b)))
        (interior (Icc x' (x' + a') ×ˢ Icc y' (y' + b'))) ↔
      Disjoint (Ico x (x + a) ×ˢ Ico y (y + b)) (Ico x' (x' + a') ×ˢ Ico y' (y' + b')) := by
  simp only [interior_prod_eq, interior_Icc, disjoint_prod, Ioo_disjoint_Ioo, Ico_disjoint_Ico]

/-! ### Closing the tiles of a tiling -/

/-- Distinct tiles of a tiling, closed on all sides, have disjoint interiors. -/
theorem pairwise_disjoint_interior_Icc_prod_Icc (D : RectTiling ι) :
    Pairwise (Disjoint on fun i =>
      interior (Icc (D.x i) (D.x i + D.a i) ×ˢ Icc (D.y i) (D.y i + D.b i))) :=
  fun _ _ hij => disjoint_interior_Icc_prod_Icc_iff.2 (D.pairwise_disjoint hij)

/-- The tiles of a finite tiling, closed on all sides, cover exactly the closed rectangle. -/
theorem iUnion_Icc_prod_Icc [Finite ι] (D : RectTiling ι) :
    ⋃ i, Icc (D.x i) (D.x i + D.a i) ×ˢ Icc (D.y i) (D.y i + D.b i) =
      Icc 0 D.W ×ˢ Icc 0 D.H :=
  (iUnion_Ico_prod_Ico_eq_iff (fun i => (lt_add_of_pos_right _ (D.a_pos i)).ne)
    (fun i => (lt_add_of_pos_right _ (D.b_pos i)).ne) D.W_pos.ne D.H_pos.ne).1 D.iUnion_eq

/-! ### The tiling given by closed tiles -/

section OfClosed

variable [Finite ι] {W H : ℝ} {x y a b : ι → ℝ} (hW : 0 < W) (hH : 0 < H)
  (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
  (hdisj : Pairwise (Disjoint on fun i =>
    interior (Icc (x i) (x i + a i) ×ˢ Icc (y i) (y i + b i))))
  (hunion : ⋃ i, Icc (x i) (x i + a i) ×ˢ Icc (y i) (y i + b i) = Icc 0 W ×ˢ Icc 0 H)

/-- The tiling given by finitely many closed tiles `[x i, x i + a i] × [y i, y i + b i]` with
disjoint interiors whose union is the closed rectangle `[0, W] × [0, H]`. -/
def ofClosed : RectTiling ι where
  W := W
  H := H
  x := x
  y := y
  a := a
  b := b
  W_pos := hW
  H_pos := hH
  a_pos := ha
  b_pos := hb
  pairwise_disjoint := fun _ _ hij => disjoint_interior_Icc_prod_Icc_iff.1 (hdisj hij)
  iUnion_eq := (iUnion_Ico_prod_Ico_eq_iff (fun i => (lt_add_of_pos_right _ (ha i)).ne)
    (fun i => (lt_add_of_pos_right _ (hb i)).ne) hW.ne hH.ne).2 hunion

/-- The tiled rectangle keeps its width. -/
@[simp] theorem ofClosed_W : (ofClosed hW hH ha hb hdisj hunion).W = W := (rfl)

/-- The tiled rectangle keeps its height. -/
@[simp] theorem ofClosed_H : (ofClosed hW hH ha hb hdisj hunion).H = H := (rfl)

/-- The tiles keep their left coordinates. -/
@[simp] theorem ofClosed_x : (ofClosed hW hH ha hb hdisj hunion).x = x := (rfl)

/-- The tiles keep their bottom coordinates. -/
@[simp] theorem ofClosed_y : (ofClosed hW hH ha hb hdisj hunion).y = y := (rfl)

/-- The tiles keep their widths. -/
@[simp] theorem ofClosed_a : (ofClosed hW hH ha hb hdisj hunion).a = a := (rfl)

/-- The tiles keep their heights. -/
@[simp] theorem ofClosed_b : (ofClosed hW hH ha hb hdisj hunion).b = b := (rfl)

end OfClosed

/-- The tiling given by the closed tiles of a finite tiling is the tiling itself. -/
@[simp] theorem ofClosed_eq_self [Finite ι] (D : RectTiling ι) :
    ofClosed D.W_pos D.H_pos D.a_pos D.b_pos D.pairwise_disjoint_interior_Icc_prod_Icc
      D.iUnion_Icc_prod_Icc = D := (rfl)

end RectTiling

/-! ### Dehn's theorem for closed squares -/

/-- **Dehn's theorem** for closed squares. For `W > 0` and `H > 0`, the closed rectangle
`[0, W] × [0, H]` is a union of finitely many closed squares with disjoint interiors if and only
if `H / W` is rational. The half-open form is `TauCeti.exists_squared_tiling_iff`. -/
theorem exists_closed_squared_tiling_iff {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    (∃ (n : ℕ) (x y a : Fin n → ℝ), (∀ i, 0 < a i) ∧
      Pairwise (Disjoint on fun i =>
        interior (Icc (x i) (x i + a i) ×ˢ Icc (y i) (y i + a i))) ∧
      ⋃ i, Icc (x i) (x i + a i) ×ˢ Icc (y i) (y i + a i) = Icc 0 W ×ˢ Icc 0 H) ↔
      ∃ q : ℚ, H / W = q := by
  rw [← exists_squared_tiling_iff hW hH]
  constructor
  · rintro ⟨n, x, y, a, ha, hdisj, hunion⟩
    exact ⟨n, .ofClosed hW hH ha ha hdisj hunion, by simp⟩
  · rintro ⟨n, D, rfl, rfl, hD⟩
    obtain hab : D.a = D.b := funext hD
    refine ⟨n, D.x, D.y, D.a, D.a_pos, ?_, ?_⟩
    · simpa only [hab] using D.pairwise_disjoint_interior_Icc_prod_Icc
    · simpa only [hab] using D.iUnion_Icc_prod_Icc

/-- The closed rectangle `[0, 1] × [0, √2]` is not a union of finitely many closed squares with
disjoint interiors. -/
example : ¬ ∃ (n : ℕ) (x y a : Fin n → ℝ), (∀ i, 0 < a i) ∧
    Pairwise (Disjoint on fun i =>
      interior (Icc (x i) (x i + a i) ×ˢ Icc (y i) (y i + a i))) ∧
    ⋃ i, Icc (x i) (x i + a i) ×ˢ Icc (y i) (y i + a i) = Icc 0 1 ×ˢ Icc 0 √2 := by
  rw [exists_closed_squared_tiling_iff one_pos (Real.sqrt_pos.2 two_pos), div_one]
  exact fun ⟨q, hq⟩ => irrational_sqrt_two ⟨q, hq.symm⟩

end TauCeti
