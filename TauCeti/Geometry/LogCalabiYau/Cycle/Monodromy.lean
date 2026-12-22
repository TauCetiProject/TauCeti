/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.NumberTheory.Modular.Transvection

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Basic

/-!
# Monodromy of a cycle of self-intersection numbers

Let `D = D_1 + ⋯ + D_n` be a cycle of rational curves with self-intersection numbers
`d_i = D_i^2`, indexed by `ZMod n`. Developing the integral affine structure of the cone complex
`Σ(D)` once around the origin multiplies, at each ray, by the `SL(2, ℤ)` matrix
`stepMatrix d_i = [[0, -1], [1, -d_i]]` (Gross–Hacking–Keel, Mirror symmetry I, (1.1)), with the
effective weight `d_0 - 2` for a single nodal curve (`affineWeight`). The product of the first
`r` steps is `devMatrix d r`, and the product once around the cycle is the monodromy
`monodromy d`. This file studies these products as functions of the sequence `d` alone:

* `devProduct` is the step product in any monoid, shared by the matrix and lifted developing
  maps. The rotation and final-corner identities use inverses in a group.
* rotating the cycle conjugates the monodromy (`monodromy_rotate`, `isConj_monodromy_rotate`);
* an interior blow-up, which lowers one `d_k` by `1`, multiplies the monodromy by a conjugate of
  the shear `[[1, 0], [-1, 1]]` (`monodromy_update_sub_one`);
* the cycle of a toric surface, whose rays satisfy `u_{i-1} + u_{i+1} = -d_i u_i`, has trivial
  monodromy (`monodromy_eq_one_of_toric`, Gross–Hacking–Keel, Example 1.7);
* a corner blow-up, which inserts a `(-1)`-curve between `D_k` and `D_{k+1}` and lowers `d_k`
  and `d_{k+1}` by `1` (`cornerBlowup`), preserves the monodromy up to conjugacy
  (`isConj_monodromy_cornerBlowup`), and so does a chain of corner blow-ups
  (`CornerBlowupChain.isConj_monodromy`);
* a nonempty cycle with trivial monodromy has at least three components
  (`three_le_of_monodromy_eq_one`), so corner blow-ups of a cycle of length at most two cannot
  give trivial monodromy (`CornerBlowupChain.monodromy_ne_one_of_le_two`).

The checks include trivial monodromy for `ℙ²`, the Hirzebruch surfaces `F_N` and the double
`ℙ²` cycle of length six, a nontrivial shear from an interior blow-up of a boundary line in
`ℙ²`, invariance for corner blow-ups of `ℙ²`, and the obstruction for `(ℙ², nodal cubic)`.

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, (1.1), Lemma 1.6, and Example 1.7.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

open TauCeti.ModularGroup (tPrime symplecticTransvection mul_symplecticTransvection_mul_inv)

section Matrices

/-- The developing step `[[0, -1], [1, -k]] ∈ SL(2, ℤ)` across a ray of self-intersection `k`:
the inverse of the chart transition matrix `[[-k, 1], [-1, 0]]`. -/
def stepMatrix (k : ℤ) : SL(2, ℤ) := .mk !![0, -1; 1, -k] (by simp [det_fin_two_of])

/-- Effective affine weight at index `i`: `d i` for `n ≠ 1`, and `d i - 2` for a one-component
nodal rational curve (`n = 1`). -/
def affineWeight {n : ℕ} (d : ZMod n → ℤ) (i : ZMod n) : ℤ :=
  if n = 1 then d i - 2 else d i

@[simp] theorem affineWeight_of_ne_one {n : ℕ} (hn : n ≠ 1) (d : ZMod n → ℤ) (i : ZMod n) :
    affineWeight d i = d i := by simp [affineWeight, hn]
@[simp] theorem affineWeight_one (d : ZMod 1 → ℤ) (i : ZMod 1) :
    affineWeight d i = d i - 2 := by simp [affineWeight]

@[simp] theorem coe_stepMatrix (k : ℤ) :
    (stepMatrix k : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -k] := (rfl)

@[simp↓] theorem stepMatrix_mulVec_e2 (k : ℤ) :
    (stepMatrix k : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] = ![-1, -k] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp↓] theorem stepMatrix_mulVec_e1 (k : ℤ) :
    (stepMatrix k : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![0, 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The effective weight at each index is monotone in the self-intersection sequence. -/
theorem affineWeight_mono {n : ℕ} {d₁ d₂ : ZMod n → ℤ} {i : ZMod n} (h : d₁ i ≤ d₂ i) :
    affineWeight d₁ i ≤ affineWeight d₂ i := by
  by_cases hn : n = 1
  · simpa only [affineWeight, hn, ite_true] using sub_le_sub_right h 2
  · simpa only [affineWeight_of_ne_one hn] using h

/-- Strictly increasing a self-intersection number strictly increases its effective weight. -/
theorem affineWeight_lt_of_lt {n : ℕ} {d₁ d₂ : ZMod n → ℤ} {i : ZMod n} (h : d₁ i < d₂ i) :
    affineWeight d₁ i < affineWeight d₂ i := by
  by_cases hn : n = 1
  · simpa only [affineWeight, hn, ite_true] using sub_lt_sub_right h 2
  · simpa only [affineWeight_of_ne_one hn] using h

/-- Corner blow-up factorisation for `stepMatrix`: splitting `(a, b)` into `(a - 1, -1, b - 1)`
preserves the developing product. -/
theorem stepMatrix_sub_one_mul_stepMatrix_neg_one_mul_stepMatrix_sub_one (a b : ℤ) :
    stepMatrix (a - 1) * stepMatrix (-1) * stepMatrix (b - 1) = stepMatrix a * stepMatrix b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Lowering `k` by `1` multiplies `stepMatrix k` on the left by the transvection along `(0, 1)`. -/
theorem stepMatrix_sub_one (k : ℤ) :
    stepMatrix (k - 1) = symplecticTransvection ![0, 1] * stepMatrix k := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

/-- Corner blow-up of a self-nodal curve (`n = 1`): blowing up the node replaces `a - 2` by
`(a - 4, -1)`, whose developing product is conjugate to `stepMatrix (a - 2)`. -/
theorem tPrime_mul_stepMatrix_sub_four_mul_stepMatrix_neg_one_mul_inv (a : ℤ) :
    tPrime * (stepMatrix (a - 4) * stepMatrix (-1)) * tPrime⁻¹ = stepMatrix (a - 2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two_of] <;> ring

end Matrices

section Developing

/-- `devProduct step d r` multiplies the factors `step (affineWeight d m)` for `m < r`
from left to right in increasing order of `m`. -/
def devProduct {M : Type*} [Monoid M] (step : ℤ → M) {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) : M :=
  ((List.range r).map (fun m : ℕ ↦ step (affineWeight d m))).prod

@[simp] theorem devProduct_zero {M : Type*} [Monoid M] (step : ℤ → M)
    {n : ℕ} (d : ZMod n → ℤ) : devProduct step d 0 = 1 := (rfl)

@[simp] theorem devProduct_succ {M : Type*} [Monoid M] (step : ℤ → M)
    {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) :
    devProduct step d (r + 1) = devProduct step d r * step (affineWeight d r) :=
  List.prod_range_succ _ r

/-- The developing matrix at step `r : ℕ`, equal to `∏_{m < r} stepMatrix (affineWeight d m)`. -/
def devMatrix {n : ℕ} (d : ZMod n → ℤ) : ℕ → SL(2, ℤ) :=
  devProduct stepMatrix d

/-- The developing matrix is the step product for `stepMatrix`. -/
theorem devMatrix_eq_devProduct {n : ℕ} (d : ZMod n → ℤ) :
    devMatrix d = devProduct stepMatrix d := (rfl)

@[simp] theorem devMatrix_zero {n : ℕ} (d : ZMod n → ℤ) : devMatrix d 0 = 1 := (rfl)
@[simp] theorem devMatrix_succ {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) :
    devMatrix d (r + 1) = devMatrix d r * stepMatrix (affineWeight d r) :=
  devProduct_succ stepMatrix d r

/-- The monodromy around the cycle of length `n`. -/
def monodromy {n : ℕ} (d : ZMod n → ℤ) : SL(2, ℤ) := devMatrix d n
/-- Unfolding lemma for `monodromy`. -/
theorem monodromy_def {n : ℕ} (d : ZMod n → ℤ) : monodromy d = devMatrix d n := (rfl)

/-- Reindexing the cycle by `i ↦ i + a` shifts the effective weights. -/
theorem affineWeight_shift {n : ℕ} (d : ZMod n → ℤ) (a m : ZMod n) :
    affineWeight (fun i ↦ d (i + a)) m = affineWeight d (a + m) := by
  simp only [affineWeight, add_comm m a]

/-- Multiplicativity of `devProduct step` under addition of step counts. -/
theorem devProduct_add {M : Type*} [Monoid M] (step : ℤ → M)
    {n : ℕ} (d : ZMod n → ℤ) (a b : ℕ) :
    devProduct step d (a + b) =
      devProduct step d a * devProduct step (fun i => d (i + (a : ZMod n))) b := by
  simp only [devProduct, List.range_add, List.map_append, List.prod_append, List.map_map,
    Function.comp_def, Nat.cast_add, affineWeight_shift]

/-- Congruence of `devProduct step` on initial segments where `affineWeight` agrees. -/
theorem devProduct_congr {M : Type*} [Monoid M] (step : ℤ → M)
    {n₁ n₂ : ℕ} {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} (r : ℕ)
    (h : ∀ m < r, affineWeight d₁ m = affineWeight d₂ m) :
    devProduct step d₁ r = devProduct step d₂ r := by
  unfold devProduct
  exact congrArg List.prod (List.map_congr_left fun m hm ↦
    congrArg step (h m (List.mem_range.mp hm)))

/-- Rotating the cycle by one step conjugates the full product `devProduct step d n`
by `step (affineWeight d 0)`. -/
theorem devProduct_rotate {M : Type*} [Group M] (step : ℤ → M) {n : ℕ} (d : ZMod n → ℤ) :
    devProduct step (fun i => d (i + 1)) n =
      (step (affineWeight d 0))⁻¹ * devProduct step d n * step (affineWeight d 0) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have h1 : devProduct step d n = step (affineWeight d 0) *
        devProduct step (fun i => d (i + 1)) (n - 1) := by
      rw [congrArg (devProduct step d) (by omega : n = 1 + (n - 1)), devProduct_add,
        devProduct_succ, devProduct_zero, one_mul]; simp
    have h2 : devProduct step (fun i => d (i + 1)) n =
        devProduct step (fun i => d (i + 1)) (n - 1) * step (affineWeight d 0) := by
      rw [congrArg (devProduct step (fun i => d (i + 1))) (Nat.sub_add_cancel hn).symm,
        devProduct_succ]; congr 2
      by_cases hn1 : n = 1
      · subst hn1; simp [Subsingleton.elim (1 : ZMod 1) 0]
      · simp [affineWeight_of_ne_one hn1, ZMod.natCast_sub_one_add_one hn]
    rw [h1, h2]; simp only [inv_mul_cancel_left]

/-- Multiplicativity of `devMatrix` under addition of step counts. -/
theorem devMatrix_add {n : ℕ} (d : ZMod n → ℤ) (a b : ℕ) :
    devMatrix d (a + b) = devMatrix d a * devMatrix (fun i => d (i + (a : ZMod n))) b := by
  simpa only [devMatrix_eq_devProduct] using devProduct_add stepMatrix d a b

/-- Congruence of `devMatrix` on initial segments where `affineWeight` agrees. -/
theorem devMatrix_congr {n₁ n₂ : ℕ} {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} (r : ℕ)
    (h : ∀ m < r, affineWeight d₁ m = affineWeight d₂ m) : devMatrix d₁ r = devMatrix d₂ r := by
  simpa only [devMatrix_eq_devProduct] using devProduct_congr stepMatrix r h

/-- Rotating the cycle by one step conjugates the monodromy by `stepMatrix (affineWeight d 0)`. -/
theorem monodromy_rotate {n : ℕ} (d : ZMod n → ℤ) :
    monodromy (fun i => d (i + 1)) =
      (stepMatrix (affineWeight d 0))⁻¹ * monodromy d * stepMatrix (affineWeight d 0) := by
  simpa only [monodromy_def, devMatrix_eq_devProduct] using devProduct_rotate stepMatrix d

/-- Rotating a cycle preserves `monodromy` up to conjugacy in `SL(2, ℤ)`. -/
theorem isConj_monodromy_rotate {n : ℕ} (d : ZMod n → ℤ) :
    IsConj (monodromy d) (monodromy (fun i => d (i + 1))) :=
  isConj_iff.mpr ⟨(stepMatrix (affineWeight d 0))⁻¹, by rw [monodromy_rotate, inv_inv]⟩

/-- Lowering `d k` by `1` (an interior blow-up) multiplies `monodromy d` on the left by a
transvection along the image of `(0, 1)` under the developing matrix at `k`. -/
theorem monodromy_update_sub_one {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) :
    monodromy (Function.update d (k : ZMod n) (d k - 1)) =
      symplecticTransvection ((devMatrix d k.val : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1]) *
        monodromy d := by
  let d' := Function.update d (k : ZMod n) (d k - 1)
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hwt {m : ℕ} (hm : m < n) (hmk : m ≠ k.val) : affineWeight d' m = affineWeight d m := by
    by_cases hn1 : n = 1
    · omega
    · have hne : (m : ZMod n) ≠ k := by
        simpa using (CharP.natCast_injOn_Iio (ZMod n) n).ne hm k.isLt hmk
      simp only [affineWeight_of_ne_one hn1, d', Function.update_of_ne hne]
  have hleft : devMatrix d' k.val = devMatrix d k.val :=
    devMatrix_congr k.val fun m hm => hwt (by omega) (by omega)
  have hright : devMatrix (fun i => d' (i + ((k.val + 1 : ℕ) : ZMod n))) (n - (k.val + 1)) =
      devMatrix (fun i => d (i + ((k.val + 1 : ℕ) : ZMod n))) (n - (k.val + 1)) :=
    devMatrix_congr _ fun m hm => by
      rw [affineWeight_shift, affineWeight_shift, ← Nat.cast_add]; exact hwt (by omega) (by omega)
  have hwk : affineWeight d' k.val = affineWeight d k.val - 1 := by
    by_cases hn1 : n = 1
    · subst hn1; simp [d']; ring
    · simp [affineWeight_of_ne_one hn1, d']
  have hsplit (f : ZMod n → ℤ) : monodromy f =
      devMatrix f k.val * stepMatrix (affineWeight f k.val) *
        devMatrix (fun i => f (i + ((k.val + 1 : ℕ) : ZMod n))) (n - (k.val + 1)) := by
    rw [monodromy, congrArg (devMatrix f) (by omega : n = k.val + 1 + (n - (k.val + 1))),
      devMatrix_add, devMatrix_succ, mul_assoc]
  rw [hsplit d', hleft, hright, hwk, stepMatrix_sub_one, hsplit d,
    ← mul_symplecticTransvection_mul_inv]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- A nonempty cycle with trivial monodromy has at least three components. -/
theorem three_le_of_monodromy_eq_one {n : ℕ} (hn : 1 ≤ n) {d : ZMod n → ℤ}
    (hd : monodromy d = 1) : 3 ≤ n := by
  by_contra hlt
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · have h := congrArg (fun M : SL(2, ℤ) ↦ M 0 0) hd
    simp [monodromy_def, devMatrix_succ, devMatrix_zero] at h
  · have h := congrArg (fun M : SL(2, ℤ) ↦ M 0 0) hd
    simp [monodromy_def, devMatrix_succ, devMatrix_zero, Matrix.mul_apply, Fin.sum_univ_two] at h

end Developing

section ToricMonodromy

/-- For a cyclic family of integral vectors `u` in which consecutive vectors form a basis of
determinant `1`, the matrix of `SL(2, ℤ)` with columns `u (i - 1)` and `u i`. -/
def toricFrameMatrix {n : ℕ} (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1) (i : ZMod n) : SL(2, ℤ) :=
  .mk !![u (i - 1) 0, u i 0; u (i - 1) 1, u i 1] (by
    simpa [det_fin_two_of, sub_add_cancel, mul_comm (u i 0)] using hdet (i - 1))

@[simp] theorem coe_toricFrameMatrix {n : ℕ} (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1) (i : ZMod n) :
    (toricFrameMatrix u hdet i : Matrix (Fin 2) (Fin 2) ℤ) =
      !![u (i - 1) 0, u i 0; u (i - 1) 1, u i 1] := (rfl)

/-- If `u (i - 1) + u (i + 1) = -d_i u i`, one developing step `stepMatrix d_i` moves the frame
`(u (i - 1), u i)` to the frame `(u i, u (i + 1))`. -/
theorem toricFrameMatrix_mul_stepMatrix {n : ℕ} (d : ZMod n → ℤ) (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1) {i : ZMod n}
    (hwall : u (i - 1) + u (i + 1) = (-d i) • u i) :
    toricFrameMatrix u hdet i * stepMatrix (d i) = toricFrameMatrix u hdet (i + 1) := by
  have hw (t : Fin 2) : u (i + 1) t = -u (i - 1) t - d i * u i t := by
    have ht := congrFun hwall t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht; linarith
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [toricFrameMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_sub_cancel_right, hw] <;>
    ring

/-- A cycle of self-intersection numbers `d` coming from a cyclic family of integral vectors `u`
with consecutive determinants `1` and `u (i - 1) + u (i + 1) = -d_i u i`, as the rays of a
smooth complete toric surface do, has trivial monodromy (Gross–Hacking–Keel, Example 1.7). -/
theorem monodromy_eq_one_of_toric {n : ℕ} (d : ZMod n → ℤ)
    (u : ZMod n → Fin 2 → ℤ)
    (hdet : ∀ i, u i 0 * u (i + 1) 1 - u i 1 * u (i + 1) 0 = 1)
    (hwall : ∀ i, u (i - 1) + u (i + 1) = (-d i) • u i) :
    monodromy d = 1 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this; simp [monodromy, devMatrix]
  · -- A single vector cannot form a basis of determinant `1` with itself.
    exfalso; have h0 := hdet 0; rw [Subsingleton.elim (0 + 1 : ZMod 1) 0] at h0
    linarith [mul_comm (u 0 0) (u 0 1)]
  · have hdev (r : ℕ) :
        toricFrameMatrix u hdet 0 * devMatrix d r = toricFrameMatrix u hdet r := by
      induction r with
      | zero => simp [devMatrix]
      | succ r ih =>
        rw [devMatrix_succ, ← mul_assoc, ih, affineWeight_of_ne_one (by omega),
          toricFrameMatrix_mul_stepMatrix d u hdet (hwall _), Nat.cast_succ]
    have hn0 := hdev n
    simp only [ZMod.natCast_self] at hn0
    exact mul_left_cancel (a := toricFrameMatrix u hdet 0) (by simpa [monodromy] using hn0)

end ToricMonodromy

section CornerBlowup

/-- Index map from the subdivided cycle `ZMod (n + 1)` to `ZMod n`, collapsing the new ray
`k + 1` onto `k`. -/
def cornerShiftDown {n : ℕ} (k : Fin n) (j : ZMod (n + 1)) : ZMod n :=
  if j.val ≤ k.val then (j.val : ZMod n) else ((j.val - 1 : ℕ) : ZMod n)

/-- The representative of `cornerShiftDown k j`. -/
theorem cornerShiftDown_val {n : ℕ} (k : Fin n) (j : ZMod (n + 1)) :
    (cornerShiftDown k j).val = if j.val ≤ k.val then j.val else j.val - 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have hj := ZMod.val_lt j
  dsimp only [cornerShiftDown]
  split_ifs <;> exact ZMod.val_natCast_of_lt (by omega)

/-- `cornerShiftDown k` is the identity on the indices up to `k`. -/
theorem cornerShiftDown_of_le {n : ℕ} (k : Fin n) {j : ZMod (n + 1)} (hj : j.val ≤ k.val) :
    cornerShiftDown k j = (j.val : ZMod n) := ite_eq_left hj

/-- `cornerShiftDown k` lowers the indices beyond `k` by one. -/
theorem cornerShiftDown_of_gt {n : ℕ} (k : Fin n) {j : ZMod (n + 1)} (hj : k.val < j.val) :
    cornerShiftDown k j = ((j.val - 1 : ℕ) : ZMod n) := ite_eq_right (by omega)

/-- The self-intersection sequence obtained by blowing up the node between components `k` and
`k + 1` in a cycle of length `n ≥ 1`. For an irreducible nodal curve (`n = 1`), the strict
transform has self-intersection `d 0 - 4` and the exceptional curve has `-1`. -/
def cornerBlowup {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) (j : ZMod (n + 1)) : ℤ :=
  if n = 1 then
    if j.val = 1 then -1 else d 0 - 4
  else if j.val = k.val + 1 then -1
  else
    let base := d (cornerShiftDown k j)
    if j = (k.val : ZMod (n + 1)) ∨ j = (k.val : ZMod (n + 1)) + 2 then base - 1 else base

@[simp] theorem cornerBlowup_one_zero (d : ZMod 1 → ℤ) (k : Fin 1) :
    cornerBlowup d k 0 = d 0 - 4 := by simp [cornerBlowup]
@[simp] theorem cornerBlowup_one_one (d : ZMod 1 → ℤ) (k : Fin 1) :
    cornerBlowup d k 1 = -1 := by simp [cornerBlowup, ZMod.val_one]

/-- Away from the exceptional curve `k + 1` and its two neighbours, `cornerBlowup d k` is `d`
read through `cornerShiftDown k`. -/
theorem cornerBlowup_of_ne {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) {j : ZMod (n + 1)}
    (hj : j.val ≠ k.val + 1) (h1 : j ≠ (k.val : ZMod (n + 1)))
    (h2 : j ≠ (k.val : ZMod (n + 1)) + 2) :
    cornerBlowup d k j = d (cornerShiftDown k j) := by
  simp [cornerBlowup, show n ≠ 1 by omega, hj, h1, h2]

private lemma cornerBlowup_of_mem {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    {j : ZMod (n + 1)} (hj : j.val ≠ k.val + 1)
    (h : j = (k.val : ZMod (n + 1)) ∨ j = (k.val : ZMod (n + 1)) + 2) :
    cornerBlowup d k j = d (cornerShiftDown k j) - 1 := by
  simp [cornerBlowup, show n ≠ 1 by omega, hj, h]

/-- The strict transform of `D_k` has self-intersection `d_k - 1`. -/
@[simp]
theorem cornerBlowup_apply_self {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) :
    cornerBlowup d k (k.val : ZMod (n + 1)) = d (k.val : ZMod n) - 1 := by
  have h0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
  rw [cornerBlowup_of_mem hn d k (by omega) (Or.inl rfl), cornerShiftDown_of_le k h0.le, h0]

/-- The exceptional curve `k + 1` of a corner blow-up has self-intersection `-1`. -/
theorem cornerBlowup_of_val_eq_add_one {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    {j : ZMod (n + 1)} (hj : j.val = k.val + 1) : cornerBlowup d k j = -1 := by
  simp [cornerBlowup, show n ≠ 1 by omega, hj]

/-- The exceptional curve of a corner blow-up has self-intersection `-1`. -/
@[simp]
theorem cornerBlowup_apply_add_one {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) :
    cornerBlowup d k ((k.val : ZMod (n + 1)) + 1) = -1 :=
  cornerBlowup_of_val_eq_add_one hn d k (by
    rw [ZMod.val_add_one_of_lt (by rw [ZMod.val_natCast_of_lt (by omega)]; omega),
      ZMod.val_natCast_of_lt (by omega)])

private lemma cornerBlowup_last_add_two_eq_zero {n : ℕ} {k : Fin n} (hk : k.val = n - 1) :
    (k.val : ZMod (n + 1)) + 2 = 0 := by
  have h : k.val + 2 = n + 1 := by omega
  have hz := (congrArg (fun m : ℕ => (m : ZMod (n + 1))) h).trans (ZMod.natCast_self (n + 1))
  push_cast at hz
  exact hz

/-- The strict transform of `D_{k+1}` has self-intersection `d_{k+1} - 1`. -/
@[simp]
theorem cornerBlowup_apply_add_two {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n) :
    cornerBlowup d k ((k.val : ZMod (n + 1)) + 2) = d ((k.val : ZMod n) + 1) - 1 := by
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk | hk
  · have h2 : ((k.val : ZMod (n + 1)) + 2).val = k.val + 2 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (ZMod.val_natCast_of_lt (n := n + 1) (a := k.val + 2) (by omega))
    rw [cornerBlowup_of_mem hn d k (by omega) (Or.inr rfl), cornerShiftDown_of_gt k (by omega), h2,
      show k.val + 2 - 1 = k.val + 1 by omega, Nat.cast_succ]
  · have heq := cornerBlowup_last_add_two_eq_zero hk
    have hk0 : (k.val : ZMod n) + 1 = 0 := by
      rw [hk, ZMod.natCast_sub_one_add_one k.pos]
    rw [cornerBlowup_of_mem hn d k (by rw [heq, ZMod.val_zero]; omega) (Or.inr rfl), heq, hk0,
      cornerShiftDown_of_le k (by rw [ZMod.val_zero]; omega), ZMod.val_zero, Nat.cast_zero]

/-- `cornerBlowup_of_ne` at a cast index `m < n + 1`, with the side conditions on `m` stated in
`ℕ`. The strict transform of `D_{k+1}` sits at `(k + 2) % (n + 1)`, which is `0` at the last
corner. -/
private lemma cornerBlowup_natCast_of_ne {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    {m : ℕ} (hm : m < n + 1) (h₀ : m ≠ k.val) (h₁ : m ≠ k.val + 1)
    (h₂ : m ≠ (k.val + 2) % (n + 1)) :
    cornerBlowup d k m = d (cornerShiftDown k m) := by
  have hinj := CharP.natCast_injOn_Iio (ZMod (n + 1)) (n + 1)
  have h := hinj.ne hm (Nat.mod_lt _ (by omega)) h₂
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_two] at h
  exact cornerBlowup_of_ne hn d k (by rwa [ZMod.val_natCast_of_lt hm])
    (hinj.ne hm (show k.val < n + 1 by omega) h₀) h

/-- Before the blown-up corner, `cornerBlowup d k` agrees with `d`. -/
theorem cornerBlowup_natCast_of_lt {n : ℕ} (d : ZMod n → ℤ) {k : Fin n} (hk : k.val + 1 < n)
    {m : ℕ} (hm : m < k.val) : cornerBlowup d k m = d m := by
  have hval : (m : ZMod (n + 1)).val = m := ZMod.val_natCast_of_lt (by omega)
  rw [cornerBlowup_natCast_of_ne (by omega) d k (by omega) (by omega) (by omega)
    (by rw [Nat.mod_eq_of_lt (show k.val + 2 < n + 1 by omega)]; omega),
    cornerShiftDown_of_le k (by omega), hval]

/-- After the blown-up corner, `cornerBlowup d k` is `d` shifted by one index. -/
theorem cornerBlowup_natCast_of_gt {n : ℕ} (d : ZMod n → ℤ) {k : Fin n}
    {m : ℕ} (hm₁ : k.val + 2 < m) (hm₂ : m < n + 1) :
    cornerBlowup d k m = d ((m - 1 : ℕ) : ZMod n) := by
  have hval : (m : ZMod (n + 1)).val = m := ZMod.val_natCast_of_lt hm₂
  rw [cornerBlowup_natCast_of_ne (by omega) d k hm₂ (by omega) (by omega)
    (by rw [Nat.mod_eq_of_lt (show k.val + 2 < n + 1 by omega)]; omega),
    cornerShiftDown_of_gt k (by omega), hval]

/-- Corner blow-up at a non-final index `k` preserves the step product. -/
theorem devProduct_cornerBlowup_of_lt {M : Type*} [Monoid M] (step : ℤ → M)
    (hstep : ∀ a b, step (a - 1) * step (-1) * step (b - 1) = step a * step b)
    {n : ℕ} (d : ZMod n → ℤ) {k : Fin n}
    (hk : k.val + 1 < n) : devProduct step (cornerBlowup d k) (n + 1) = devProduct step d n := by
  have hn : 2 ≤ n := by omega
  have hwt (f : ZMod n → ℤ) (i : ZMod n) : affineWeight f i = f i :=
    affineWeight_of_ne_one (by omega) f i
  have hwt' (j : ZMod (n + 1)) : affineWeight (cornerBlowup d k) j = cornerBlowup d k j :=
    affineWeight_of_ne_one (by omega) _ j
  have hleft : devProduct step (cornerBlowup d k) k.val = devProduct step d k.val :=
    devProduct_congr step k.val fun m hm => by
      rw [hwt', hwt]; exact cornerBlowup_natCast_of_lt d hk hm
  have htail :
      devProduct step (fun j => cornerBlowup d k (j + ((k.val + 3 : ℕ) : ZMod (n + 1))))
          (n - (k.val + 2)) =
        devProduct step (fun i => d (i + ((k.val + 2 : ℕ) : ZMod n))) (n - (k.val + 2)) := by
    refine devProduct_congr step (n - (k.val + 2)) fun m hm => ?_
    rw [affineWeight_shift, affineWeight_shift, hwt', hwt]
    have hsub : k.val + 3 + m - 1 = k.val + 2 + m := by omega
    simpa [Nat.cast_add, hsub] using
      cornerBlowup_natCast_of_gt d (m := k.val + 3 + m) (by omega) (by omega)
  have hk1 : ((k.val + 1 : ℕ) : ZMod n) = (k.val : ZMod n) + 1 := by norm_cast
  have hk2 : ((k.val + 2 : ℕ) : ZMod (n + 1)) = (k.val : ZMod (n + 1)) + 2 := by norm_cast
  calc devProduct step (cornerBlowup d k) (n + 1)
      = devProduct step (cornerBlowup d k) (k.val + 3 + (n - (k.val + 2))) :=
        congrArg (devProduct step (cornerBlowup d k)) (by omega)
    _ = devProduct step d k.val * (step (d k.val - 1) * step (-1) *
          step (d ((k.val : ZMod n) + 1) - 1)) *
          devProduct step (fun i => d (i + ((k.val + 2 : ℕ) : ZMod n))) (n - (k.val + 2)) := by
        rw [devProduct_add, htail, show k.val + 3 = (k.val + 2) + 1 by omega, devProduct_succ,
          show k.val + 2 = (k.val + 1) + 1 by omega, devProduct_succ, devProduct_succ, hleft]
        simp only [hwt', Nat.cast_add, Nat.cast_one, cornerBlowup_apply_self hn,
          cornerBlowup_apply_add_one hn, hk2, cornerBlowup_apply_add_two hn, mul_assoc]
    _ = devProduct step d k.val * (step (d k.val) * step (d ((k.val : ZMod n) + 1))) *
          devProduct step (fun i => d (i + ((k.val + 2 : ℕ) : ZMod n))) (n - (k.val + 2)) := by
        rw [hstep]
    _ = devProduct step d n := by
        rw [congrArg (devProduct step d) (by omega : n = k.val + 2 + (n - (k.val + 2))),
          devProduct_add, show k.val + 2 = (k.val + 1) + 1 by omega,
          devProduct_succ, devProduct_succ]
        simp only [hwt, mul_assoc, hk1]

/-- Corner blow-up at a non-final index `k` preserves `monodromy` literally. -/
theorem monodromy_cornerBlowup_of_lt {n : ℕ} (d : ZMod n → ℤ) {k : Fin n}
    (hk : k.val + 1 < n) : monodromy (cornerBlowup d k) = monodromy d := by
  simpa only [monodromy_def, devMatrix_eq_devProduct] using
    devProduct_cornerBlowup_of_lt stepMatrix
      stepMatrix_sub_one_mul_stepMatrix_neg_one_mul_stepMatrix_sub_one d hk

private lemma cornerBlowup_add_one_last_lt {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    (hk : k.val = n - 1) {j : ZMod (n + 1)} (hlt : j.val < n - 2) :
    cornerBlowup d k (j + 1) = cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j := by
  have hval : ((j.val + 1 : ℕ) : ZMod (n + 1)).val = j.val + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  rw [← ZMod.natCast_zmod_val j, ← Nat.cast_add_one,
    cornerBlowup_natCast_of_ne hn d k (by omega) (by omega) (by omega)
      (by rw [hk, show n - 1 + 2 = n + 1 by omega, Nat.mod_self]; omega),
    cornerShiftDown_of_le k (by omega), hval,
    cornerBlowup_natCast_of_lt (fun i => d (i + 1)) (k := ⟨n - 2, by omega⟩) (by dsimp; omega)
      (m := j.val) (by dsimp; omega), Nat.cast_add_one]

/-- Rotating a cycle with a blow-up at the final corner moves the blow-up to the
penultimate corner of the rotated cycle, with the same one-step rotation on the blown-up cycle. -/
theorem cornerBlowup_rotate_of_last {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    (hk : k.val = n - 1) (j : ZMod (n + 1)) :
    cornerBlowup d k (j + 1) = cornerBlowup (fun i => d (i + 1)) ⟨n - 2, by omega⟩ j := by
  have : NeZero n := ⟨by omega⟩
  have hj : j.val < n + 1 := ZMod.val_lt j
  have hk_eq := cornerBlowup_last_add_two_eq_zero hk
  have hn10 := ZMod.natCast_sub_one_add_one k.pos
  by_cases hjn : j.val = n
  · -- `j` is the last index of the subdivided cycle: both sides are `d 0 - 1`.
    have hj0 : j + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val j, hjn, ← Nat.cast_succ, ZMod.natCast_self]
    have hj_eq : j = ((n - 2 : ℕ) : ZMod (n + 1)) + 2 := by
      have h : j.val = n - 2 + 2 := hjn.trans (Nat.sub_add_cancel hn).symm
      have hc := congrArg (fun m : ℕ => (m : ZMod (n + 1))) h
      push_cast at hc
      rwa [ZMod.natCast_zmod_val] at hc
    rw [hj0, cornerBlowup_of_mem hn d k (by rw [ZMod.val_zero]; omega) (Or.inr hk_eq.symm),
      cornerShiftDown_of_le k (by rw [ZMod.val_zero]; omega),
      cornerBlowup_of_mem hn _ ⟨n - 2, by omega⟩ (by dsimp; omega) (Or.inr hj_eq),
      cornerShiftDown_of_gt _ (by dsimp; omega)]
    simp only [ZMod.val_zero, Nat.cast_zero, hjn, hn10]
  have hj1 : (j + 1).val = j.val + 1 := ZMod.val_add_one_of_lt (by omega)
  by_cases hjm1 : j.val = n - 1
  · -- `j + 1` is the exceptional curve on the left and `j` is the one on the right.
    rw [cornerBlowup_of_val_eq_add_one hn d k (by omega),
      cornerBlowup_of_val_eq_add_one hn _ _ (by dsimp; omega)]
  by_cases hjm2 : j.val = n - 2
  · -- `j + 1` is the strict transform of `D_{n-1}`: both sides are `d (n - 1) - 1`.
    have hj_eq : j = ((n - 2 : ℕ) : ZMod (n + 1)) := by
      simpa [hjm2] using (ZMod.natCast_zmod_val j).symm
    have hj1_eq : j + 1 = (k.val : ZMod (n + 1)) := by
      rw [hj_eq, hk, ← Nat.cast_succ]; congr 1; omega
    have hcast : ((n - 2 : ℕ) : ZMod n) + 1 = ((n - 1 : ℕ) : ZMod n) := by
      rw [← Nat.cast_succ]; congr 1; omega
    rw [cornerBlowup_of_mem hn d k (by omega) (Or.inl hj1_eq),
      cornerShiftDown_of_le k (by omega),
      cornerBlowup_of_mem hn _ ⟨n - 2, by omega⟩ (by dsimp; omega) (Or.inl hj_eq),
      cornerShiftDown_of_le _ (by dsimp; omega)]
    simp only [hj1, hjm2, hcast, show n - 2 + 1 = n - 1 by omega]
  exact cornerBlowup_add_one_last_lt hn d k hk (by omega)

/-- Corner blow-up of a self-nodal curve (`n = 1`) conjugates the monodromy by
`TauCeti.ModularGroup.tPrime`, the shear `[[1, 0], [1, 1]]`. -/
theorem tPrime_mul_monodromy_cornerBlowup_mul_inv_of_zmodOne (d : ZMod 1 → ℤ) (k : Fin 1) :
    tPrime * monodromy (cornerBlowup d k) * tPrime⁻¹ = monodromy d := by
  simp only [monodromy_def, devMatrix_succ, devMatrix_zero, one_mul, affineWeight_of_ne_one
    (by decide : (2 : ℕ) ≠ 1), affineWeight_one, cornerBlowup_one_zero, cornerBlowup_one_one,
    Nat.cast_zero, Nat.cast_one]
  exact tPrime_mul_stepMatrix_sub_four_mul_stepMatrix_neg_one_mul_inv (d 0)

/-- The factor `step (affineWeight d 0) * (step (affineWeight (cornerBlowup d k) 0))⁻¹`
compares the two starting rays and conjugates the full product in
`devProduct_cornerBlowup_of_last`. -/
def cornerConjugator {M : Type*} [Group M] (step : ℤ → M)
    {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) : M :=
  step (affineWeight d 0) * (step (affineWeight (cornerBlowup d k) 0))⁻¹

theorem cornerConjugator_def {M : Type*} [Group M] (step : ℤ → M)
    {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) :
    cornerConjugator step d k =
      step (affineWeight d 0) * (step (affineWeight (cornerBlowup d k) 0))⁻¹ := (rfl)

/-- Blowing up the last corner conjugates the product by the change of starting ray. -/
theorem devProduct_cornerBlowup_of_last {M : Type*} [Group M] (step : ℤ → M)
    (hstep : ∀ a b, step (a - 1) * step (-1) * step (b - 1) = step a * step b)
    {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) {k : Fin n} (hk : k.val + 1 = n) :
    devProduct step (cornerBlowup d k) (n + 1) =
      (cornerConjugator step d k)⁻¹ * devProduct step d n * cornerConjugator step d k := by
  unfold cornerConjugator
  have hrot := devProduct_rotate step (cornerBlowup d k)
  rw [funext (cornerBlowup_rotate_of_last hn d k (by omega)),
    devProduct_cornerBlowup_of_lt step hstep _ (by dsimp; omega), devProduct_rotate] at hrot
  rw [_root_.mul_inv_rev, inv_inv]
  calc
    _ = step (affineWeight (cornerBlowup d k) 0) *
        ((step (affineWeight (cornerBlowup d k) 0))⁻¹ *
          devProduct step (cornerBlowup d k) (n + 1) *
          step (affineWeight (cornerBlowup d k) 0)) *
        (step (affineWeight (cornerBlowup d k) 0))⁻¹ := by group
    _ = _ := by rw [← hrot]; simp only [mul_assoc]

/-- Corner blow-up preserves the monodromy up to conjugacy in `SL(2, ℤ)` for every `n ≥ 1`. -/
theorem isConj_monodromy_cornerBlowup {n : ℕ} (d : ZMod n → ℤ) (k : Fin n) :
    IsConj (monodromy (cornerBlowup d k)) (monodromy d) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact absurd k.pos (by omega)
  · exact isConj_iff.mpr ⟨tPrime, tPrime_mul_monodromy_cornerBlowup_mul_inv_of_zmodOne d k⟩
  · by_cases hk : k.val + 1 < n
    · rw [monodromy_cornerBlowup_of_lt d hk]
    · have h := devProduct_cornerBlowup_of_last stepMatrix
        stepMatrix_sub_one_mul_stepMatrix_neg_one_mul_stepMatrix_sub_one hn2 d
        (k := k) (by omega)
      refine (isConj_iff.mpr ⟨(cornerConjugator stepMatrix d k)⁻¹, ?_⟩).symm
      rw [inv_inv, monodromy_def, monodromy_def, devMatrix_eq_devProduct, devMatrix_eq_devProduct]
      exact h.symm

/-- A finite sequence of corner blow-ups starting from the cycle `(n, d)` and ending at the cycle
`(n', d')`. -/
inductive CornerBlowupChain : ∀ {n : ℕ}, (ZMod n → ℤ) → ∀ {n' : ℕ}, (ZMod n' → ℤ) → Type
  | refl {n : ℕ} (d : ZMod n → ℤ) : CornerBlowupChain d d
  | step {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ} :
      CornerBlowupChain d d' → (k : Fin n') → CornerBlowupChain d (cornerBlowup d' k)

namespace CornerBlowupChain

/-- A chain of corner blow-ups never shortens the cycle. -/
theorem le_length {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') : n ≤ n' := by
  induction c with
  | refl => exact le_rfl
  | step _ _ ih => omega

/-- Concatenation of two chains of corner blow-ups. -/
def trans {n₁ : ℕ} {d₁ : ZMod n₁ → ℤ} {n₂ : ℕ} {d₂ : ZMod n₂ → ℤ} {n₃ : ℕ} {d₃ : ZMod n₃ → ℤ}
    (c₁ : CornerBlowupChain d₁ d₂) (c₂ : CornerBlowupChain d₂ d₃) : CornerBlowupChain d₁ d₃ :=
  match c₂ with
  | .refl _ => c₁
  | .step c₂' k => .step (trans c₁ c₂') k

@[simp] theorem trans_refl {n₁ : ℕ} {d₁ : ZMod n₁ → ℤ} {n₂ : ℕ} {d₂ : ZMod n₂ → ℤ}
    (c : CornerBlowupChain d₁ d₂) : c.trans (.refl d₂) = c := (rfl)

@[simp] theorem trans_step {n₁ : ℕ} {d₁ : ZMod n₁ → ℤ} {n₂ : ℕ} {d₂ : ZMod n₂ → ℤ} {n₃ : ℕ}
    {d₃ : ZMod n₃ → ℤ} (c₁ : CornerBlowupChain d₁ d₂) (c₂ : CornerBlowupChain d₂ d₃)
    (k : Fin n₃) : c₁.trans (c₂.step k) = (c₁.trans c₂).step k := (rfl)

/-- A chain of corner blow-ups preserves the monodromy up to conjugacy in `SL(2, ℤ)`. -/
theorem isConj_monodromy {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') : IsConj (monodromy d') (monodromy d) := by
  induction c with
  | refl => exact IsConj.refl _
  | step _ k ih => exact (isConj_monodromy_cornerBlowup _ k).trans ih

/-- Every cycle with at least one component has a chain of corner blow-ups to a cycle with at
least three components: blow up corners until there are three. -/
theorem exists_three_le {n : ℕ} (hn : 1 ≤ n) (d : ZMod n → ℤ) :
    ∃ (n' : ℕ) (d' : ZMod n' → ℤ), 3 ≤ n' ∧ Nonempty (CornerBlowupChain d d') := by
  match n, hn, d with
  | 1, _, d => exact ⟨3, _, le_rfl, ⟨.step (.step (.refl d) 0) 0⟩⟩
  | 2, _, d => exact ⟨3, _, le_rfl, ⟨.step (.refl d) 0⟩⟩
  | n + 3, _, d => exact ⟨n + 3, d, by omega, ⟨.refl d⟩⟩

/-- No chain of corner blow-ups of a cycle of length `1` or `2` has trivial monodromy. -/
theorem monodromy_ne_one_of_le_two {n n' : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2)
    {d : ZMod n → ℤ} {d' : ZMod n' → ℤ} (c : CornerBlowupChain d d') : monodromy d' ≠ 1 :=
  fun hd' ↦ by
    have hd : monodromy d = 1 := isConj_one_right.mp (hd' ▸ c.isConj_monodromy)
    have := three_le_of_monodromy_eq_one hn1 hd; omega

end CornerBlowupChain

end CornerBlowup

section Checks

/-- Primitive ray generators of the fan of `ℙ²`, in counterclockwise order, indexed through
`ZMod.finEquiv`. -/
def projectivePlaneRays : ZMod 3 → Fin 2 → ℤ :=
  ![![1, 0], ![0, 1], ![-1, -1]] ∘ (ZMod.finEquiv 3).symm

/-- Consecutive rays of the fan of `ℙ²` form a basis of determinant `1`. -/
theorem projectivePlaneRays_det (i : ZMod 3) :
    projectivePlaneRays i 0 * projectivePlaneRays (i + 1) 1 -
      projectivePlaneRays i 1 * projectivePlaneRays (i + 1) 0 = 1 := by
  fin_cases i <;> decide

/-- The rays of the fan of `ℙ²` satisfy `u_{i-1} + u_{i+1} = -u_i`: every boundary line of `ℙ²`
has self-intersection `1`. -/
theorem projectivePlaneRays_wall (i : ZMod 3) :
    projectivePlaneRays (i - 1) + projectivePlaneRays (i + 1) =
      (-1 : ℤ) • projectivePlaneRays i := by
  fin_cases i <;> decide

/-- The triangle of lines in `ℙ²` has trivial monodromy, by `monodromy_eq_one_of_toric` applied to
the fan of `ℙ²`. -/
theorem monodromy_projectivePlane : monodromy (fun _ : ZMod 3 => (1 : ℤ)) = 1 :=
  monodromy_eq_one_of_toric _ projectivePlaneRays projectivePlaneRays_det projectivePlaneRays_wall

/-- Primitive ray generators of the fan of the Hirzebruch surface `F_N`, in counterclockwise
order, indexed through `ZMod.finEquiv`. -/
def hirzebruchRays (N : ℤ) : ZMod 4 → Fin 2 → ℤ :=
  ![![0, 1], ![-1, N], ![0, -1], ![1, 0]] ∘ (ZMod.finEquiv 4).symm

/-- Consecutive rays of the fan of `F_N` form a basis of determinant `1`. -/
theorem hirzebruchRays_det (N : ℤ) (i : ZMod 4) :
    hirzebruchRays N i 0 * hirzebruchRays N (i + 1) 1 -
      hirzebruchRays N i 1 * hirzebruchRays N (i + 1) 0 = 1 := by
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv 4).surjective i
  simp only [hirzebruchRays, Function.comp_apply, ← map_one (ZMod.finEquiv 4), ← map_add,
    RingEquiv.symm_apply_apply]
  fin_cases i <;> simp

/-- The rays of the fan of `F_N` satisfy `u_{i-1} + u_{i+1} = -d_i u_i` for the self-intersection
numbers `d = (-N, 0, N, 0)` of the boundary of `F_N`. -/
theorem hirzebruchRays_wall (N : ℤ) (i : ZMod 4) :
    hirzebruchRays N (i - 1) + hirzebruchRays N (i + 1) =
      -(![-N, 0, N, 0] ∘ (ZMod.finEquiv 4).symm) i • hirzebruchRays N i := by
  obtain ⟨i, rfl⟩ := (ZMod.finEquiv 4).surjective i
  simp only [hirzebruchRays, Function.comp_apply, ← map_one (ZMod.finEquiv 4), ← map_add,
    ← map_sub, RingEquiv.symm_apply_apply]
  fin_cases i <;> simp

/-- The Hirzebruch surface `F_N` has trivial monodromy for every `N`, by
`monodromy_eq_one_of_toric` applied to its fan. -/
theorem monodromy_hirzebruch (N : ℤ) :
    monodromy (![-N, 0, N, 0] ∘ (ZMod.finEquiv 4).symm) = 1 :=
  monodromy_eq_one_of_toric _ (hirzebruchRays N) (hirzebruchRays_det N) (hirzebruchRays_wall N)

/-- Blowing up `ℙ²` at an interior point of a boundary line gives the self-intersection numbers
`(0, 1, 1)`, whose monodromy is the shear `[[1, 0], [-1, 1]]`. -/
theorem monodromy_projectivePlane_interiorBlowup :
    monodromy (![0, 1, 1] ∘ (ZMod.finEquiv 3).symm) = symplecticTransvection ![0, 1] := by
  let k : Fin 3 := 0
  have h : ![0, 1, 1] ∘ (ZMod.finEquiv 3).symm =
      Function.update (fun _ : ZMod 3 => (1 : ℤ)) (k.val : ZMod 3) (1 - 1) := by
    funext i
    fin_cases i <;> decide
  rw [h, monodromy_update_sub_one (fun _ => 1) k, monodromy_projectivePlane]
  simp [k]

/-- Blowing up `ℙ²` at an interior point of a boundary line gives nontrivial monodromy. -/
theorem monodromy_projectivePlane_interiorBlowup_ne_one :
    monodromy (![0, 1, 1] ∘ (ZMod.finEquiv 3).symm) ≠ 1 := by
  rw [monodromy_projectivePlane_interiorBlowup]
  intro h
  simpa using congrArg (fun M : SL(2, ℤ) => M 1 0) h

/-- A corner blow-up of the triangle of lines in `ℙ²` still has trivial monodromy. -/
theorem monodromy_cornerBlowup_projectivePlane :
    monodromy (cornerBlowup (fun _ : ZMod 3 => (1 : ℤ)) 0) = 1 := by
  rw [monodromy_cornerBlowup_of_lt _ (by decide), monodromy_projectivePlane]

/-- For `(ℙ², nodal cubic)` (`n = 1`, `d = (9)`), the monodromy is `stepMatrix 7`, and three
corner blow-ups give the cycles `(5, -1)`, `(4, -1, -2)` and `(3, -1, -3, -1)`, whose monodromy is
conjugate to `stepMatrix 7`. -/
theorem monodromy_nodalCubic :
    let d₀ : ZMod 1 → ℤ := fun _ => 9
    let d₁ := cornerBlowup d₀ 0
    let d₂ := cornerBlowup d₁ 0
    let d₃ := cornerBlowup d₂ 2
    monodromy d₀ = stepMatrix 7 ∧
      d₁ = ![5, -1] ∘ (ZMod.finEquiv 2).symm ∧
      d₂ = ![4, -1, -2] ∘ (ZMod.finEquiv 3).symm ∧
      d₃ = ![3, -1, -3, -1] ∘ (ZMod.finEquiv 4).symm ∧
      IsConj (monodromy d₃) (monodromy d₀) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [monodromy_def, devMatrix_succ, devMatrix_zero, one_mul, affineWeight_one]; norm_num
  · funext j
    fin_cases j <;> decide
  · funext j
    fin_cases j <;> decide
  · funext j
    fin_cases j <;> decide
  · exact (((CornerBlowupChain.refl _).step 0).step 0 |>.step 2).isConj_monodromy

/-- The double cycle `(1, 1, 1, 1, 1, 1)` has trivial monodromy. -/
theorem monodromy_const_one_six : monodromy (fun _ : ZMod 6 ↦ (1 : ℤ)) = 1 := by
  have h3 : devMatrix (fun _ : ZMod 6 ↦ (1 : ℤ)) 3 = 1 :=
    (devMatrix_congr (d₂ := fun _ : ZMod 3 ↦ (1 : ℤ)) 3 fun _ _ ↦ by simp).trans
      ((monodromy_def (fun _ : ZMod 3 ↦ (1 : ℤ))).symm.trans monodromy_projectivePlane)
  rw [monodromy_def, show (6 : ℕ) = 3 + 3 by rfl, devMatrix_add, h3, one_mul]

/-- No chain of corner blow-ups of `(ℙ², nodal cubic)` has trivial monodromy. -/
theorem monodromy_ne_one_of_cornerBlowupChain_nodalCubic {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain (fun _ : ZMod 1 ↦ (9 : ℤ)) d') : monodromy d' ≠ 1 :=
  c.monodromy_ne_one_of_le_two le_rfl (by decide)

end Checks

end TauCeti.LogCalabiYau
