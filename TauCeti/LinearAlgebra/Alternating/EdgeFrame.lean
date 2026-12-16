/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Algebra.Module.BigOperators
import TauCeti.LinearAlgebra.Alternating.RowOperation

/-!
# Alternating maps on the edge frames of a simplex and its faces

The evaluation on a vector from an affine combination to its opposite face, followed by
that face's edge frame, is the evaluation on the full edge frame times the omitted
barycentric coordinate and the sign of the face in the simplicial boundary.

Adapted from `Mei/LinearAlgebra/Alternating/EdgeFrame.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright: Mei contributors.
-/

public section

open Set Submodule

namespace AlternatingMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {n : ℕ}

/-- Prepending the displacement from vertex `l` to the first vertex opposite it to that
face's edge frame gives the full edge-frame evaluation times `(-1)^l`. -/
theorem map_vecCons_sub_succAbove_zero (f : M [⋀^Fin (n + 1)]→ₗ[R] N)
    (v : Fin (n + 2) → M) (l : Fin (n + 2)) :
    f (Matrix.vecCons (v (l.succAbove 0) - v l)
        fun i : Fin n => v (l.succAbove i.succ) - v (l.succAbove 0)) =
      ((-1) ^ (l : ℕ) : R) • f fun j : Fin (n + 1) => v j.succ - v 0 := by
  cases l using Fin.cases with
  | zero =>
    simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.val_zero, pow_zero, one_smul]
    let w : Fin (n + 1) → M := fun i => v i.succ - v 0
    refine f.map_eq_of_forall_eq_add_smul (w := w) (Fin.cons 0 fun _ => -1) 0 (by simp) ?_
    intro i
    cases i using Fin.cases <;> simp [w]
  | succ j =>
    have hframe : (fun i : Fin n => v (j.succ.succAbove i.succ) - v (j.succ.succAbove 0)) =
        j.removeNth (fun i => v i.succ - v 0) := by
      ext i
      simp [Fin.removeNth]
    rw [hframe, Fin.succ_succAbove_zero, ← neg_sub, ← neg_one_smul R (v j.succ - v 0),
      map_vecCons_smul, ← f.neg_one_pow_smul_map_insertNth j]
    have he := Fin.insertNth_self_removeNth j (fun i => v i.succ - v 0)
    beta_reduce at he
    simp only [he, Fin.val_succ, pow_succ, mul_comm ((-1 : R) ^ (j : ℕ)), mul_smul,
      neg_one_smul, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- On the edge frame of face `l`, prepending the vector from an affine combination to a
point of the face evaluates to `(-1)^l` times the omitted weight times the full evaluation. -/
theorem map_vecCons_sub_sum_smul_succAbove (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (v : Fin (n + 2) → M)
    (l : Fin (n + 2)) {b : Fin (n + 2) → R} (hb : ∑ j, b j = 1) {y : M}
    (hy : y ∈ affineSpan R (range (v ∘ l.succAbove))) :
    f (Matrix.vecCons (y - ∑ j, b j • v j)
        fun i : Fin n => v (l.succAbove i.succ) - v (l.succAbove 0)) =
      ((-1) ^ (l : ℕ) * b l) • f fun j : Fin (n + 1) => v j.succ - v 0 := by
  set r := l.succAbove 0
  set e : Fin n → M := fun i => v (l.succAbove i.succ) - v r
  let L : M →ₗ[R] N :=
    { toFun := fun x => f (Matrix.vecCons x e)
      map_add' := fun x y => f.map_vecCons_add e x y
      map_smul' := fun c x => f.map_vecCons_smul e c x }
  have hzero : span R (range e) ≤ L.ker := by
    refine span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact f.map_eq_zero_of_eq _ (by simp) (Fin.succ_ne_zero j).symm
  have hedge (m : Fin (n + 1)) : v (l.succAbove m) - v r ∈ span R (range e) := by
    cases m using Fin.cases with
    | zero => simp [r]
    | succ j => exact subset_span ⟨j, rfl⟩
  have hyS : y - v r ∈ span R (range e) := by
    have hm := AffineSubspace.vsub_mem_direction hy
      (mem_affineSpan R (mem_range_self (0 : Fin (n + 1))))
    rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right R _ 0] at hm
    exact span_le.mpr (range_subset_iff.mpr hedge) hm
  have hdecomp : y - ∑ j, b j • v j =
      b l • (v r - v l) + ((y - v r) - ∑ m, b (l.succAbove m) • (v (l.succAbove m) - v r)) := by
    have hv : ∑ j, b j • v j = ∑ j, b j • (v j - v r) + v r := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hb, one_smul,
        sub_add_cancel]
    rw [hv, Fin.sum_univ_succAbove _ l]
    simp only [smul_sub]
    abel
  have htan : (y - v r) - ∑ m, b (l.succAbove m) • (v (l.succAbove m) - v r) ∈ L.ker :=
    hzero (sub_mem hyS (sum_mem fun m _ => smul_mem _ _ (hedge m)))
  have hvanish : f (Matrix.vecCons _ e) = 0 := LinearMap.mem_ker.mp htan
  rw [hdecomp, map_vecCons_add, hvanish, add_zero, map_vecCons_smul,
    map_vecCons_sub_succAbove_zero, smul_smul, mul_comm]

end AlternatingMap
