/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree.WeightShift
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import TauCeti.Algebra.Order.UpperLower
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.Order.SuccPred.Int
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Matrices raising a degree and recovery of ordered unipotent coordinates

Give the index set `η` of a square matrix an integer degree `deg : η → ℤ`. A matrix `X`
*raises the degree by at least `d`*, `Matrix.RaisesDegree deg d X`, when every nonzero entry
`X r s` has `deg s + d ≤ deg r`. These conditions form a multiplicative filtration of the matrix
ring: degrees add under multiplication. The condition is the case `S = Set.Ici d` of
`Matrix.HasWeightShift deg S X`, by `Matrix.raisesDegree_iff_hasWeightShift`, and its closure
properties come from there.

The main result is a uniqueness theorem for ordered products of one-parameter families of the
shape `x i t = 1 + t • X i + (higher-degree terms)`, the shape of a root subgroup of a Chevalley
group written in a weight basis. Suppose the basis indices carry weights `wt : η → G`, that each
`X i` shifts weights by exactly `α i`, that the weights `α i` occurring in a list `l` are distinct
and of positive degree for an additive `degree : G →+ ℤ`, and that `c • X i = 0` forces `c = 0`.
Then the ordered product `∏_{i ∈ l} x i (u i)` determines every parameter `u i`
(`TauCeti.Matrix.list_prod_map_inj_of_raisesDegree`). The proof compares the two products modulo the
matrices raising the degree by more than the smallest degree at which the parameters differ;
at that degree the product is the sum of its linear terms `u i • X i`, which are independent
because they shift weights differently. No commutator formula is used.

## Main declarations

* `Matrix.RaisesDegree`: the degree-raising condition, with its closure properties.
* `Matrix.RaisesDegree.mul`: degrees add under multiplication.
* `Matrix.RaisesDegree.inv`: the inverse of a matrix raising the degree by at least `0` raises it
  by at least `0`.
* `Matrix.RaisesDegree.isNilpotent`, `Matrix.RaisesDegree.trace_eq_zero`: a matrix raising the
  degree by a positive amount is nilpotent and has trace zero.
* `Matrix.RaisesDegree.isUnit_one_add_of_sub_one`: adding the identity to a matrix that differs
  from the identity by a strictly degree-raising matrix gives a unit when `2` is a unit.
* `Matrix.RaisesDegree.inv_sub_one`,
  `Matrix.RaisesDegree.commutator_sub_one`, and `Matrix.RaisesDegree.mul_sub_add_sub_one`:
  inverse, commutator, and first-order product laws for matrices congruent to `1`.
* `Matrix.RaisesDegree.transpose`, `Matrix.RaisesDegree.conjTranspose`: the transposes raise the
  opposite degree `-deg`.
* `Matrix.RaisesDegree.kronecker`, `Matrix.RaisesDegree.kronecker_sub_one`: the Kronecker product
  `X ⊗ Y` for the degree `(i, j) ↦ deg i + deg' j`.
* `Matrix.blockUnitriangular_iff_raisesDegree_sub_one`: equivalence between block
  unitriangularity and `RaisesDegree (fun i ↦ -μ i) 1 (M - 1)`.
* `Matrix.RaisesDegree.eq_zero_of_lt`: a matrix raising the degree by more than
  `2 * ∑ i, |deg i|` is zero.
* `Matrix.exists_conjTranspose_mul_mul_one_add_mul_eq`: if `a + star a = 1` and `T` raises the
  degree by at least `1` with `Tᴴ * B = B * T`, some `n` with `n - 1` raising the degree by at
  least `1` has `nᴴ * (B * (1 + T)) * n = B`.
* `Matrix.RaisesDegree.of_shift`: a matrix shifting weights by `a` raises their degree by
  `degree a`.
* `Matrix.RaisesDegree.submatrix`: the condition is preserved under reindexing.
* `TauCeti.Matrix.raisesDegree_list_prod_sub`: the leading-degree congruence for an ordered product.
* `TauCeti.Matrix.parameters_mem_of_list_prod_mem`: integral recovery inside a subalgebra.
* `TauCeti.Matrix.list_prod_map_inj_of_raisesDegree`: an ordered product of graded unipotent
  families determines its parameters.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 17.
* R. W. Carter, *Simple Groups of Lie Type*, Theorem 5.3.3.
-/

public section

namespace Matrix

variable {η A : Type*} {deg : η → ℤ} {d d' : ℤ}

section Zero

variable [Zero A] {X : Matrix η η A}

/-- A square matrix **raises the degree `deg` by at least `d`** when each of its nonzero entries
`X r s` satisfies `deg s + d ≤ deg r`. -/
def RaisesDegree (deg : η → ℤ) (d : ℤ) (X : Matrix η η A) : Prop :=
  ∀ r s, X r s ≠ 0 → deg s + d ≤ deg r

/-- Unfolding `Matrix.RaisesDegree` into its entrywise condition. -/
theorem raisesDegree_iff : RaisesDegree deg d X ↔ ∀ r s, X r s ≠ 0 → deg s + d ≤ deg r :=
  Iff.rfl

/-- Raising the degree by at least `d` is shifting it into `Set.Ici d`. -/
theorem raisesDegree_iff_hasWeightShift :
    RaisesDegree deg d X ↔ HasWeightShift deg (Set.Ici d) X := by
  simp only [raisesDegree_iff, hasWeightShift_iff, Set.mem_Ici, le_sub_iff_add_le']

alias ⟨RaisesDegree.hasWeightShift, HasWeightShift.raisesDegree⟩ := raisesDegree_iff_hasWeightShift

/-- The entries of a degree-raising matrix vanish where the degree does not rise enough. -/
theorem RaisesDegree.apply_eq_zero (hX : RaisesDegree deg d X) {r s : η}
    (hrs : deg r < deg s + d) : X r s = 0 :=
  not_not.mp fun hne ↦ (hX r s hne).not_gt hrs

/-- Vanishing at column-minus-row grade gaps smaller than `d` implies that the matrix
raises the negated grading by at least `d`. -/
theorem raisesDegree_neg_of_apply_eq_zero {μ : η → ℤ}
    (hX : ∀ r s, μ s - μ r < d → X r s = 0) :
    RaisesDegree (fun i ↦ -μ i) d X := by
  rw [raisesDegree_iff]
  exact fun r s hrs ↦ le_of_not_gt fun h ↦ hrs (hX r s (by omega))

variable (deg d) in
/-- The zero matrix raises every degree by any amount. -/
@[simp] theorem raisesDegree_zero : RaisesDegree deg d (0 : Matrix η η A) :=
  (hasWeightShift_zero _ _).raisesDegree

variable (deg) in
/-- The identity matrix raises the degree by any nonpositive amount. -/
theorem raisesDegree_one [One A] [DecidableEq η] (hd : d ≤ 0) :
    RaisesDegree deg d (1 : Matrix η η A) :=
  (hasWeightShift_one deg (Set.mem_Ici.2 hd)).raisesDegree

/-- Raising the degree by at least `d` implies raising it by at least any `d' ≤ d`. -/
theorem RaisesDegree.mono (hX : RaisesDegree deg d X) (hd : d' ≤ d) : RaisesDegree deg d' X :=
  (hX.hasWeightShift.mono (Set.Ici_subset_Ici.2 hd)).raisesDegree

/-- A matrix shifting weights `wt : η → G` by exactly `a` raises the degree `degree ∘ wt` by
`degree a`. -/
theorem RaisesDegree.of_shift {G : Type*} [AddCommGroup G] {wt : η → G} (degree : G →+ ℤ)
    {a : G} (hX : ∀ r s, X r s ≠ 0 → wt r = wt s + a) :
    RaisesDegree (degree ∘ wt) (degree a) X := by
  intro r s h
  simp [hX r s h]

/-- Reindexing preserves the degree condition: if `X` raises `deg` by at least `d`, then
`X.submatrix f f` raises `deg ∘ f` by at least `d`. -/
theorem RaisesDegree.submatrix (hX : RaisesDegree deg d X) {η' : Type*} (f : η' → η) :
    RaisesDegree (deg ∘ f) d (X.submatrix f f) :=
  fun r s hrs ↦ hX (f r) (f s) hrs

end Zero

/-- Matrices raising the degree by at least `d` are closed under addition. -/
theorem RaisesDegree.add [AddZeroClass A] {X Y : Matrix η η A} (hX : RaisesDegree deg d X)
    (hY : RaisesDegree deg d Y) : RaisesDegree deg d (X + Y) :=
  (hX.hasWeightShift.add hY.hasWeightShift).raisesDegree

/-- Matrices raising the degree by at least `d` are closed under negation. -/
theorem RaisesDegree.neg [NegZeroClass A] {X : Matrix η η A} (hX : RaisesDegree deg d X) :
    RaisesDegree deg d (-X) :=
  hX.hasWeightShift.neg.raisesDegree

/-- Matrices raising the degree by at least `d` are closed under subtraction. -/
theorem RaisesDegree.sub [SubNegZeroMonoid A] {X Y : Matrix η η A} (hX : RaisesDegree deg d X)
    (hY : RaisesDegree deg d Y) : RaisesDegree deg d (X - Y) :=
  (hX.hasWeightShift.sub hY.hasWeightShift).raisesDegree

/-- If `X` raises the degree `deg` by at least `d`, then its transpose `Xᵀ` raises the opposite
degree `-deg` by at least `d`. -/
theorem RaisesDegree.transpose [Zero A] {X : Matrix η η A} (hX : RaisesDegree deg d X) :
    RaisesDegree (-deg) d Xᵀ := by
  intro r s h
  have := hX s r h
  simp only [Pi.neg_apply]
  omega

/-- If `X` raises the degree `deg` by at least `d`, then its conjugate transpose `Xᴴ` raises the
opposite degree `-deg` by at least `d`. -/
theorem RaisesDegree.conjTranspose [AddMonoid A] [StarAddMonoid A] {X : Matrix η η A}
    (hX : RaisesDegree deg d X) : RaisesDegree (-deg) d Xᴴ := by
  intro r s h
  have := hX s r fun h0 ↦ h (by simp [h0])
  simp only [Pi.neg_apply]
  omega

/-- A matrix differing from the identity by a matrix that raises the degree by at least `0`
raises the degree by at least `0` itself. -/
theorem RaisesDegree.of_sub_one [AddGroupWithOne A] [DecidableEq η] {Y : Matrix η η A}
    (hY : RaisesDegree deg 0 (Y - 1)) : RaisesDegree deg 0 Y :=
  (hY.hasWeightShift.of_sub_one Set.self_mem_Ici).raisesDegree

/-- If `X` differs from the identity by a matrix that raises the degree by at least `d`, the entries
of `X` where the degree does not rise enough are those of the identity. -/
theorem RaisesDegree.apply_eq_one_apply_of_sub_one [AddGroupWithOne A] [DecidableEq η]
    {X : Matrix η η A} (hX : RaisesDegree deg d (X - 1)) {r s : η} (hrs : deg r < deg s + d) :
    X r s = (1 : Matrix η η A) r s :=
  sub_eq_zero.1 (hX.apply_eq_zero hrs)

/-- Matrices raising the degree by at least `d` are closed under scalar multiplication. -/
theorem RaisesDegree.smul {B : Type*} [Zero A] [SMulZeroClass B A] {X : Matrix η η A}
    (hX : RaisesDegree deg d X) (c : B) : RaisesDegree deg d (c • X) :=
  (hX.hasWeightShift.smul c).raisesDegree

/-- Matrices raising the degree by at least `d` are closed under finite sums. -/
theorem RaisesDegree.sum [AddCommMonoid A] {ι : Type*} {s : Finset ι} {X : ι → Matrix η η A}
    (hX : ∀ i ∈ s, RaisesDegree deg d (X i)) : RaisesDegree deg d (∑ i ∈ s, X i) :=
  (HasWeightShift.sum fun i hi ↦ (hX i hi).hasWeightShift).raisesDegree

/-- **Degrees add under multiplication.** -/
theorem RaisesDegree.mul [NonUnitalNonAssocSemiring A] [Fintype η] {X Y : Matrix η η A}
    (hX : RaisesDegree deg d X) (hY : RaisesDegree deg d' Y) :
    RaisesDegree deg (d + d') (X * Y) :=
  ((hX.hasWeightShift.mul hY.hasWeightShift).mono (Set.Ici_add_Ici_subset d d')).raisesDegree

/-- Raising the degree by at least `max d d'` is raising it by at least `d` and by at least
`d'`. -/
theorem raisesDegree_max_iff [Zero A] {X : Matrix η η A} :
    RaisesDegree deg (max d d') X ↔ RaisesDegree deg d X ∧ RaisesDegree deg d' X := by
  simp only [raisesDegree_iff, ← forall_and]
  refine forall₃_congr fun r s _ ↦ ?_
  omega

/-- Matrices differing from the identity by a matrix raising the degree by at least `d ≥ 0` are
closed under multiplication. -/
theorem RaisesDegree.mul_sub_one [Ring A] [Fintype η] [DecidableEq η] {X Y : Matrix η η A}
    (hX : RaisesDegree deg d (X - 1)) (hY : RaisesDegree deg d (Y - 1)) (hd : 0 ≤ d) :
    RaisesDegree deg d (X * Y - 1) :=
  (hX.hasWeightShift.mul_sub_one hY.hasWeightShift
    ((IsUpperSet.Ici d).add_subset_of_subset_Ici (Set.Ici_subset_Ici.2 hd))).raisesDegree

/-- A matrix raises the degree by at least `0` exactly when it is block triangular for the
blocks of equal degree, ordered by decreasing degree. -/
theorem raisesDegree_zero_iff_blockTriangular [Zero A] {X : Matrix η η A} :
    RaisesDegree deg 0 X ↔ X.BlockTriangular (OrderDual.toDual ∘ deg) := by
  rw [raisesDegree_iff_hasWeightShift, hasWeightShift_Ici_zero_iff_blockTriangular]

/-- The inverse of a matrix raising the degree by at least `0` raises it by at least `0`. -/
theorem RaisesDegree.inv [CommRing A] [Fintype η] [DecidableEq η] {X : Matrix η η A}
    (hX : RaisesDegree deg 0 X) : RaisesDegree deg 0 X⁻¹ := by
  rw [raisesDegree_zero_iff_blockTriangular] at hX ⊢
  by_cases h : IsUnit X.det
  · have := X.invertibleOfIsUnitDet h
    exact blockTriangular_inv_of_blockTriangular hX
  · rw [nonsing_inv_apply_not_isUnit X h]
    exact BlockTriangular.zero

/-- Adding a strictly degree-raising matrix to a scalar matrix does not change its determinant. -/
theorem RaisesDegree.det_smul_one_add [CommRing A] [Fintype η] [DecidableEq η]
    {X : Matrix η η A} (hX : RaisesDegree deg d X) (hd : 0 < d) (a : A) :
    (a • (1 : Matrix η η A) + X).det = a ^ Fintype.card η := by
  have hscalar : RaisesDegree deg 0 (a • (1 : Matrix η η A)) :=
    (raisesDegree_one deg le_rfl).smul a
  calc
    _ = (a • (1 : Matrix η η A)).det := by
      rw [(raisesDegree_zero_iff_blockTriangular.mp (hscalar.add (hX.mono hd.le))).det,
        (raisesDegree_zero_iff_blockTriangular.mp hscalar).det]
      refine Finset.prod_congr rfl fun _ _ ↦ congrArg det ?_
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hij := OrderDual.toDual_inj.mp (hi.trans hj.symm)
      simp only [toBlock_apply, Matrix.add_apply,
        hX.apply_eq_zero (r := i) (s := j) (by omega), add_zero]
    _ = _ := by simp

/-- A matrix that raises the degree by a positive amount is nilpotent. -/
theorem RaisesDegree.isNilpotent [Semiring A] [Fintype η] [DecidableEq η] {X : Matrix η η A}
    (hX : RaisesDegree deg d X) (hd : 0 < d) : IsNilpotent X :=
  hX.hasWeightShift.isNilpotent (Set.Ici_subset_Ioi.2 hd)

/-- A matrix whose difference from the identity strictly raises the degree has determinant one. -/
theorem RaisesDegree.det_eq_one_of_sub_one [CommRing A] [Fintype η] [DecidableEq η]
    {X : Matrix η η A} (hX : RaisesDegree deg d (X - 1)) (hd : 0 < d) : X.det = 1 := by
  simpa only [one_smul, add_sub_cancel, one_pow] using hX.det_smul_one_add hd 1

/-- If `X - 1` strictly raises the degree and `2` is a unit, then `1 + X` is a unit. -/
theorem RaisesDegree.isUnit_one_add_of_sub_one [Ring A] [Fintype η] [DecidableEq η]
    {X : Matrix η η A} (hX : RaisesDegree deg d (X - 1)) (hd : 0 < d)
    (h2 : IsUnit (2 : Matrix η η A)) : IsUnit (1 + X) := by
  have h := (hX.isNilpotent hd).isUnit_add_left_of_commute h2 (Commute.ofNat_right _ 2)
  rwa [← one_add_one_eq_two, add_assoc, add_sub_cancel] at h

/-- A matrix raising the degree by more than `2 * ∑ i, |deg i|` vanishes: no pair of indices
is that far apart in degree. -/
theorem RaisesDegree.eq_zero_of_lt [Zero A] [Fintype η] {X : Matrix η η A}
    (hd : 2 * ∑ i, |deg i| < d) (hX : RaisesDegree deg d X) : X = 0 := by
  ext r s
  by_contra h
  have h₁ := Finset.single_le_sum (f := fun i ↦ |deg i|) (fun i _ ↦ abs_nonneg _)
    (Finset.mem_univ r)
  have h₂ := Finset.single_le_sum (f := fun i ↦ |deg i|) (fun i _ ↦ abs_nonneg _)
    (Finset.mem_univ s)
  have := hX r s h
  have := le_abs_self (deg r)
  have := neg_abs_le (deg s)
  omega

/-- **Removing a self-adjoint error of positive degree.** Let `a + star a = 1` and let `T` raise
the degree by at least `1` and be self-adjoint for `B`: `Tᴴ * B = B * T`. Then some `n` with
`n - 1` raising the degree by at least `1` carries `B * (1 + T)` to `B`. This iterative removal
of the error follows a suggestion of the Tau Ceti contributor `witeg4`. -/
theorem exists_conjTranspose_mul_mul_one_add_mul_eq [CommRing A] [StarRing A] [Fintype η]
    [DecidableEq η] {a : A} (ha : a + star a = 1) {B T : Matrix η η A}
    (hT : RaisesDegree deg 1 T) (hTB : Tᴴ * B = B * T) :
    ∃ n, RaisesDegree deg 1 (n - 1) ∧ nᴴ * (B * (1 + T)) * n = B := by
  -- changing basis by `1 - a • T` turns the error `T` into
  -- `(a * star a - 1) • T ^ 2 + (a * star a) • T ^ 3`, of larger degree
  suffices ∀ k : ℕ, ∀ d, 1 ≤ d → 2 * ∑ i, |deg i| < d + k → ∀ T : Matrix η η A,
      RaisesDegree deg d T → Tᴴ * B = B * T →
      ∃ n, RaisesDegree deg 1 (n - 1) ∧ nᴴ * (B * (1 + T)) * n = B from
    this (2 * ∑ i, |deg i|).toNat 1 le_rfl (by omega) T hT hTB
  intro k
  induction k with
  | zero =>
    exact fun d _ hk T hT _ ↦ ⟨1, by simp, by simp [hT.eq_zero_of_lt (by simpa using hk)]⟩
  | succ k ih =>
    intro d hd hk T hT hTB
    have hs : star (a * star a) = a * star a := by rw [star_mul, star_star, mul_comm]
    obtain ⟨n, hn, hnB⟩ := ih (d + 1) (by omega) (by push_cast at hk; omega)
      ((a * star a - 1) • (T * T) + (a * star a) • (T * T * T))
      ((((hT.mul hT).smul _).add ((((hT.mul hT).mul hT).smul _).mono (by omega))).mono
        (by omega))
      (by simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, star_sub, hs,
        star_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, hTB]
          simp only [← Matrix.mul_assoc, hTB])
    refine ⟨(1 - a • T) * n, (sub_sub_cancel_left 1 (a • T) ▸ ((hT.smul a).neg.mono
      (by omega))).mul_sub_one hn zero_le_one, ?_⟩
    have h₁ : (1 - a • T)ᴴ * B = B * (1 - star a • T) := by
      simp [Matrix.sub_mul, Matrix.mul_sub, hTB]
    have h₂ : (1 - a • T)ᴴ * (B * (1 + T)) * (1 - a • T) =
        B * (1 + ((a * star a - 1) • (T * T) + (a * star a) • (T * T * T))) := by
      rw [← Matrix.mul_assoc, h₁, Matrix.mul_assoc, Matrix.mul_assoc]
      congr 1
      simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm]
      rw [← sub_eq_iff_eq_add'.2 ha.symm]
      module
    calc ((1 - a • T) * n)ᴴ * (B * (1 + T)) * ((1 - a • T) * n)
        _ = nᴴ * ((1 - a • T)ᴴ * (B * (1 + T)) * (1 - a • T)) * n := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = B := by rw [h₂, hnB]

/-- A matrix raising the degree by a positive amount has trace zero: its diagonal entries
vanish. -/
theorem RaisesDegree.trace_eq_zero [AddCommMonoid A] [Fintype η] {X : Matrix η η A}
    (hX : RaisesDegree deg d X) (hd : 0 < d) : X.trace = 0 :=
  Finset.sum_eq_zero fun i _ ↦ hX.apply_eq_zero (r := i) (s := i) (by omega)

/-- If `X - 1` raises the degree by at least `d ≥ 0`, so does `X⁻¹ - 1`. -/
theorem RaisesDegree.inv_sub_one [CommRing A] [Fintype η] [DecidableEq η]
    {X : Matrix η η A} (hX : RaisesDegree deg d (X - 1)) (hd : 0 ≤ d) :
    RaisesDegree deg d (X⁻¹ - 1) := by
  rcases hd.eq_or_lt with rfl | hd'
  · exact hX.of_sub_one.inv.sub (raisesDegree_one deg le_rfl)
  have hunit : IsUnit X := X.isUnit_iff_isUnit_det.mpr (hX.det_eq_one_of_sub_one hd' ▸ isUnit_one)
  obtain ⟨u, rfl⟩ := hunit
  rw [← coe_units_inv]
  exact (hX.hasWeightShift.units_inv_sub_one
    ((IsUpperSet.Ici d).add_subset_of_subset_Ici (Set.Ici_subset_Ici.2 hd'.le))
    hd'.not_ge).raisesDegree

/-- If `X - 1` raises the degree `deg` by at least `d`, then `Xᵀ - 1` raises the opposite degree
`-deg` by at least `d`. -/
theorem RaisesDegree.transpose_sub_one [AddGroupWithOne A] [DecidableEq η] {X : Matrix η η A}
    (hX : RaisesDegree deg d (X - 1)) : RaisesDegree (-deg) d (Xᵀ - 1) := by
  simpa only [transpose_sub, transpose_one] using hX.transpose

open scoped Kronecker in
/-- If `X` raises `deg` by at least `d` and `Y` raises `deg'` by at least `d'`, then the Kronecker
product `X ⊗ Y` raises the degree `(i, j) ↦ deg i + deg' j` by at least `d + d'`. -/
theorem RaisesDegree.kronecker {κ : Type*} [MulZeroClass A] {deg' : κ → ℤ} {X : Matrix η η A}
    {Y : Matrix κ κ A} (hX : RaisesDegree deg d X) (hY : RaisesDegree deg' d' Y) :
    RaisesDegree (fun r : η × κ ↦ deg r.1 + deg' r.2) (d + d') (X ⊗ₖ Y) := by
  refine raisesDegree_iff.2 fun r s h ↦ ?_
  rw [kroneckerMap_apply] at h
  have h₁ := raisesDegree_iff.1 hX r.1 s.1 (left_ne_zero_of_mul h)
  have h₂ := raisesDegree_iff.1 hY r.2 s.2 (right_ne_zero_of_mul h)
  linarith

open scoped Kronecker in
/-- If `X - 1` and `Y - 1` raise the degrees `deg` and `deg'` by at least `d ≥ 0`, then `X ⊗ Y - 1`
raises the degree `(i, j) ↦ deg i + deg' j` by at least `d`. -/
theorem RaisesDegree.kronecker_sub_one {κ : Type*} [NonAssocRing A] [DecidableEq η]
    [DecidableEq κ] {deg' : κ → ℤ} {X : Matrix η η A} {Y : Matrix κ κ A}
    (hX : RaisesDegree deg d (X - 1)) (hY : RaisesDegree deg' d (Y - 1)) (hd : 0 ≤ d) :
    RaisesDegree (fun r : η × κ ↦ deg r.1 + deg' r.2) d (X ⊗ₖ Y - 1) := by
  have hX' : X ⊗ₖ Y = (X - 1) ⊗ₖ Y + 1 ⊗ₖ Y := by rw [← add_kronecker, sub_add_cancel]
  have hY' : (1 : Matrix η η A) ⊗ₖ Y = 1 ⊗ₖ (Y - 1) + 1 := by
    rw [← one_kronecker_one, ← kronecker_add, sub_add_cancel]
  rw [hX', hY', ← add_assoc, add_sub_cancel_right]
  have h₁ := hX.kronecker (hY.mono hd).of_sub_one
  have h₂ := (raisesDegree_one deg le_rfl).kronecker hY
  rw [add_zero] at h₁
  rw [zero_add] at h₂
  exact h₁.add h₂

/-- If `X - 1` raises the degree by `d > 0` and `Y - 1` by `d' > 0`, then their group commutator
`X * Y * X⁻¹ * Y⁻¹` differs from `1` by a matrix raising the degree by `d + d'`. -/
theorem RaisesDegree.commutator_sub_one [CommRing A] [Fintype η] [DecidableEq η]
    {X Y : Matrix η η A} (hX : RaisesDegree deg d (X - 1)) (hd : 0 < d)
    (hY : RaisesDegree deg d' (Y - 1)) (hd' : 0 < d') :
    RaisesDegree deg (d + d') (X * Y * X⁻¹ * Y⁻¹ - 1) := by
  obtain ⟨u, rfl⟩ := X.isUnit_iff_isUnit_det.mpr (hX.det_eq_one_of_sub_one hd ▸ isUnit_one)
  obtain ⟨v, rfl⟩ := Y.isUnit_iff_isUnit_det.mpr (hY.det_eq_one_of_sub_one hd' ▸ isUnit_one)
  have hu := (hX.inv_sub_one hd.le).hasWeightShift
  have hv := (hY.inv_sub_one hd'.le).hasWeightShift
  rw [← coe_units_inv] at hu hv
  have h := hX.hasWeightShift.commutator_sub_one hY.hasWeightShift
    ((IsUpperSet.Ici d).add_subset_of_subset_Ici (Set.Ici_subset_Ici.2 hd.le))
    ((IsUpperSet.Ici d').add_subset_of_subset_Ici (Set.Ici_subset_Ici.2 hd'.le)) hu hv
  simpa only [commutatorElement_def, Units.val_mul, coe_units_inv] using
    (h.mono (Set.Ici_add_Ici_subset d d')).raisesDegree

/-- The first-order error of a product `(X * Y - 1) - ((X - 1) + (Y - 1))` raises the degree by
the sum of the degrees of `X - 1` and `Y - 1`. -/
theorem RaisesDegree.mul_sub_add_sub_one [Ring A] [Fintype η] [DecidableEq η]
    {X Y : Matrix η η A} (hX : RaisesDegree deg d (X - 1)) (hY : RaisesDegree deg d' (Y - 1)) :
    RaisesDegree deg (d + d') ((X * Y - 1) - ((X - 1) + (Y - 1))) := by
  have heq : (X * Y - 1) - ((X - 1) + (Y - 1)) = (X - 1) * (Y - 1) := by noncomm_ring
  rw [heq]
  exact hX.mul hY

/-- A matrix is block upper unitriangular for `μ` precisely when `M - 1` raises `-μ` by at least
`1`. -/
theorem blockUnitriangular_iff_raisesDegree_sub_one [AddGroupWithOne A] [DecidableEq η]
    {μ : η → ℤ} {M : Matrix η η A} :
    M.BlockUnitriangular μ ↔ RaisesDegree (fun i ↦ -μ i) 1 (M - 1) := by
  have h : Set.Ici (1 : ℤ) = Set.Ioi 0 := by
    simpa using Set.Ici_add_one_eq_Ioi (0 : ℤ)
  rw [raisesDegree_iff_hasWeightShift, h, hasWeightShift_Ioi_zero_sub_one_iff_blockUnitriangular]
  simp only [blockUnitriangular_iff_forall_le, Function.comp_apply, OrderDual.toDual_le_toDual,
    neg_le_neg_iff]

end Matrix

namespace TauCeti.Matrix

open _root_.Matrix

variable {η A : Type*}

/-! ## Uniqueness of ordered products -/

section OrderedProduct

variable [Fintype η] [DecidableEq η] [Ring A]
variable {ι G : Type*} [AddCommGroup G]
variable {wt : η → G} {degree : G →+ ℤ} {α : ι → G}
variable {x : ι → A → Matrix η η A} {X : ι → Matrix η η A}

variable {l : List ι}
variable (hpos : ∀ i ∈ l, 0 < degree (α i))
variable (hX : ∀ i ∈ l, RaisesDegree (degree ∘ wt) (degree (α i)) (X i))
variable (hx : ∀ i ∈ l, ∀ t, RaisesDegree (degree ∘ wt) (degree (α i) + 1) (x i t - 1 - t • X i))
include hX hx

omit [Fintype η] in
/-- Each factor differs from the identity by a matrix raising the degree by `degree (α i)`. -/
private theorem raisesDegree_sub_one {i : ι} (hi : i ∈ l) (t : A) :
    RaisesDegree (degree ∘ wt) (degree (α i)) (x i t - 1) := by
  have h : x i t - 1 = (x i t - 1 - t • X i) + t • X i := by abel
  rw [h]
  exact ((hx i hi t).mono (by omega)).add ((hX i hi).smul t)

include hpos

/-- An ordered product of the factors differs from the identity by a strictly degree-raising
matrix. -/
private theorem raisesDegree_list_prod_sub_one (u : ι → A) :
    RaisesDegree (degree ∘ wt) 1 ((l.map fun i ↦ x i (u i)).prod - 1) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hj := raisesDegree_sub_one hX hx List.mem_cons_self (u j)
    have hjpos := hpos j List.mem_cons_self
    simp only [List.mem_cons, forall_eq_or_imp] at hpos hX hx
    have hP := ih hpos.2 hX.2 hx.2
    have hP0 : RaisesDegree (degree ∘ wt) 0 ((l.map fun i ↦ x i (u i)).prod) :=
      (hP.mono zero_le_one).of_sub_one
    rw [List.map_cons, List.prod_cons]
    have h : x j (u j) * (l.map fun i ↦ x i (u i)).prod - 1 =
        (x j (u j) - 1) * (l.map fun i ↦ x i (u i)).prod +
          ((l.map fun i ↦ x i (u i)).prod - 1) := by noncomm_ring
    rw [h]
    exact ((hj.mul hP0).mono (by omega)).add hP

omit [Fintype η] [DecidableEq η] hpos hx in
/-- The linear terms of degree `n` raise the degree by `n`. -/
private theorem raisesDegree_sum_linear (n : ℤ) (u : ι → A) :
    RaisesDegree (degree ∘ wt) n
      (((l.filter fun i ↦ degree (α i) = n).map fun i ↦ u i • X i).sum) := by
  induction l with
  | nil => exact raisesDegree_zero _ _
  | cons j l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hX
    rw [List.filter_cons]
    split_ifs with hj
    · rw [List.map_cons, List.sum_cons]
      have hXj := hX.1.smul (u j)
      rw [decide_eq_true_iff.mp hj] at hXj
      exact hXj.add (ih hX.2)
    · exact ih hX.2

/-- **The key congruence.** Modulo matrices raising the degree by more than `n`, an ordered product
is the ordered product of its factors of degree less than `n`, plus the linear terms of its factors
of degree exactly `n`. -/
theorem raisesDegree_list_prod_sub (n : ℤ) (u : ι → A) :
    RaisesDegree (degree ∘ wt) (n + 1)
      ((l.map fun i ↦ x i (u i)).prod -
        ((l.filter fun i ↦ degree (α i) < n).map fun i ↦ x i (u i)).prod -
        ((l.filter fun i ↦ degree (α i) = n).map fun i ↦ u i • X i).sum) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hj := raisesDegree_sub_one hX hx List.mem_cons_self (u j)
    have hjpos := hpos j List.mem_cons_self
    have hxj := hx j List.mem_cons_self
    simp only [List.mem_cons, forall_eq_or_imp] at hpos hX hx
    have hP := raisesDegree_list_prod_sub_one hpos.2 hX.2 hx.2 u
    have hS := raisesDegree_sum_linear (l := l) hX.2 n u
    have ih := ih hpos.2 hX.2 hx.2
    set P := (l.map fun i ↦ x i (u i)).prod
    set Q := ((l.filter fun i ↦ degree (α i) < n).map fun i ↦ x i (u i)).prod
    set S := ((l.filter fun i ↦ degree (α i) = n).map fun i ↦ u i • X i).sum
    simp only [List.map_cons, List.prod_cons, List.filter_cons]
    by_cases hlt : degree (α j) < n
    · -- A factor of low degree multiplies both products and commutes past the linear terms.
      have hne : ¬degree (α j) = n := hlt.ne
      simp only [hlt, hne, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.prod_cons]
      have h : x j (u j) * P - x j (u j) * Q - S =
          x j (u j) * (P - Q - S) + (x j (u j) - 1) * S := by noncomm_ring
      have hxj0 : RaisesDegree (degree ∘ wt) 0 (x j (u j)) := (hj.mono hjpos.le).of_sub_one
      have hxP := hxj0.mul ih
      rw [zero_add] at hxP
      rw [h]
      exact hxP.add ((hj.mul hS).mono (by omega))
    · -- A factor of degree at least `n` contributes only its linear term, if any.
      have hjP := (hj.mul hP).mono (d' := n + 1) (by omega)
      by_cases heq : degree (α j) = n
      · simp only [heq, lt_self_iff_false, decide_true, decide_false, ↓reduceIte,
          Bool.false_eq_true, List.map_cons, List.sum_cons]
        have h' : x j (u j) * P - Q - (u j • X j + S) =
            (P - Q - S) + (x j (u j) - 1) * (P - 1) + (x j (u j) - 1 - u j • X j) := by
          noncomm_ring
        rw [h']
        exact (ih.add hjP).add (by simpa [heq] using hxj (u j))
      · simp only [hlt, heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h : x j (u j) * P - Q - S =
            (P - Q - S) + (x j (u j) - 1) * (P - 1) + (x j (u j) - 1) := by noncomm_ring
        rw [h]
        exact (ih.add hjP).add (hj.mono (by omega))

omit hX in
/-- On the exact weight shift of a root, subtracting the factors of smaller degree from
an ordered product leaves just that root's linear term. -/
theorem list_prod_sub_filter_degree_lt_apply_of_shift {i : ι} (hi : i ∈ l) (hl : (l.map α).Nodup)
    (hshift : ∀ j ∈ l, ∀ r s, X j r s ≠ 0 → wt r = wt s + α j)
    (u : ι → A) {r s : η} (hrs : wt r = wt s + α i) :
    ((l.map fun j ↦ x j (u j)).prod -
      ((l.filter fun j ↦ degree (α j) < degree (α i)).map fun j ↦ x j (u j)).prod) r s =
        u i * X i r s := by
  classical
  have hdeg : ∀ j ∈ l, RaisesDegree (degree ∘ wt) (degree (α j)) (X j) :=
    fun j hj ↦ .of_shift degree (hshift j hj)
  have hz := (raisesDegree_list_prod_sub hpos hdeg hx (degree (α i)) u).apply_eq_zero
    (r := r) (s := s) (by simp [hrs])
  have hnd := (hl.of_map α).filter (fun j ↦ decide (degree (α j) = degree (α i)))
  rw [← List.sum_toFinset _ hnd, Matrix.sub_apply, Matrix.sum_apply, Finset.sum_eq_single i] at hz
  · exact sub_eq_zero.mp hz
  · intro j hj hji
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at hj
    have hzero : X j r s = 0 := by
      by_contra hne
      have heq : α j = α i := add_left_cancel ((hshift j hj.1 r s hne).symm.trans hrs)
      exact hji (List.inj_on_of_nodup_map hl hj.1 hi heq)
    simp [hzero]
  · simp [hi]

end OrderedProduct

section CoordinateRecovery

variable [Fintype η] [DecidableEq η] [Ring A]
variable {ι G : Type*} [AddCommGroup G]

/-- Integral linear detection of each root operator recovers the parameters of an ordered
graded unipotent product inside any subalgebra containing its matrix entries. Each factor
must have its entries in that subalgebra whenever its parameter does. -/
theorem parameters_mem_of_list_prod_mem (wt : η → G) (degree : G →+ ℤ) (α : ι → G)
    (x : ι → A → Matrix η η A) (X : ι → Matrix η η A) {l : List ι}
    (hl : (l.map α).Nodup) (hpos : ∀ i ∈ l, 0 < degree (α i))
    (hshift : ∀ i ∈ l, ∀ r s, X i r s ≠ 0 → wt r = wt s + α i)
    (hx : ∀ i ∈ l, ∀ a, RaisesDegree (degree ∘ wt) (degree (α i) + 1)
      (x i a - 1 - a • X i))
    (hdetect : ∀ i ∈ l, ∃ c : η → η → ℤ, ∑ s, ∑ r, c r s • X i r s = 1)
    (S : Subalgebra ℤ A)
    (hfactor : ∀ i ∈ l, ∀ a ∈ S, ∀ r s, x i a r s ∈ S)
    (u : ι → A) (hprod : ∀ r s, (l.map fun i ↦ x i (u i)).prod r s ∈ S) :
    ∀ i ∈ l, u i ∈ S := by
  classical
  suffices ∀ n : ℕ, ∀ i ∈ l, (degree (α i)).toNat = n → u i ∈ S by
    exact fun i hi ↦ this _ i hi rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi hni
    let q := ((l.filter fun j ↦ degree (α j) < degree (α i)).map fun j ↦ x j (u j)).prod
    have hq : q ∈ S.matrix := by
      apply S.matrix.list_prod_mem
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      simp only [List.mem_filter, decide_eq_true_iff] at hj
      have hjpos := hpos j hj.1
      have hipos := hpos i hi
      exact hfactor j hj.1 _ (ih _ (by omega) j hj.1 rfl)
    have hentry (r s : η) :
        u i * X i r s = if wt r = wt s + α i then
          ((l.map fun j ↦ x j (u j)).prod - q) r s else 0 := by
      split_ifs with hrs
      · exact (list_prod_sub_filter_degree_lt_apply_of_shift hpos hx hi hl hshift u hrs).symm
      · have hz : X i r s = 0 := not_not.mp fun h ↦ hrs (hshift i hi r s h)
        simp [hz]
    have hmem (r s : η) : u i * X i r s ∈ S := by
      rw [hentry]
      split_ifs
      · exact S.sub_mem (hprod r s) (hq r s)
      · exact S.zero_mem
    obtain ⟨c, hc⟩ := hdetect i hi
    have heq : (∑ s, ∑ r, c r s • (u i * X i r s)) = u i := by
      simp_rw [← mul_smul_comm, ← Finset.mul_sum]
      rw [hc, mul_one]
    rw [← heq]
    exact S.sum_mem fun s _ ↦ S.sum_mem fun r _ ↦ S.zsmul_mem (hmem r s) _

end CoordinateRecovery

variable [Fintype η] [DecidableEq η] [Ring A]
variable {ι G : Type*} [AddCommGroup G]

/-- **An ordered product of graded unipotent families determines its parameters.**

Let the basis indices carry weights `wt : η → G`, let `X i` shift weights by exactly `α i`, and
let `x i t` agree with `1 + t • X i` up to a matrix raising the degree by more than
`degree (α i)`. If the weights `α i` along the list `l` are distinct and of positive degree, and
`c • X i = 0` only for `c = 0`, then two ordered products `∏_{i ∈ l} x i (u i)` agree exactly when
the parameters agree along `l`. -/
theorem list_prod_map_inj_of_raisesDegree (wt : η → G) (degree : G →+ ℤ) (α : ι → G)
    (x : ι → A → Matrix η η A) (X : ι → Matrix η η A) {l : List ι}
    (hl : (l.map α).Nodup) (hpos : ∀ i ∈ l, 0 < degree (α i))
    (hX : ∀ i ∈ l, ∀ r s, X i r s ≠ 0 → wt r = wt s + α i)
    (hx : ∀ i ∈ l, ∀ t, RaisesDegree (degree ∘ wt) (degree (α i) + 1) (x i t - 1 - t • X i))
    (hfaith : ∀ i ∈ l, ∀ c : A, c • X i = 0 → c = 0) {u v : ι → A} :
    (l.map fun i ↦ x i (u i)).prod = (l.map fun i ↦ x i (v i)).prod ↔ ∀ i ∈ l, u i = v i := by
  classical
  refine ⟨fun huv ↦ ?_, fun h ↦ congrArg List.prod (List.map_congr_left fun i hi ↦ by rw [h i hi])⟩
  have hdeg : ∀ i ∈ l, RaisesDegree (degree ∘ wt) (degree (α i)) (X i) :=
    fun i hi ↦ .of_shift degree (hX i hi)
  by_contra hne
  simp only [not_forall, exists_prop] at hne
  -- Choose a parameter that differs, of least degree among those that differ.
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image ({i ∈ l.toFinset | u i ≠ v i})
    (fun i ↦ degree (α i)) (by
      obtain ⟨i, hi, huvi⟩ := hne
      exact ⟨i, by simpa [hi] using huvi⟩)
  simp only [Finset.mem_filter, List.mem_toFinset] at hi hmin
  set n := degree (α i)
  -- The factors of degree less than `n` have equal parameters.
  have hQ : ((l.filter fun j ↦ degree (α j) < n).map fun j ↦ x j (u j)).prod =
      ((l.filter fun j ↦ degree (α j) < n).map fun j ↦ x j (v j)).prod := by
    refine congrArg List.prod (List.map_congr_left fun j hj ↦ ?_)
    rw [List.mem_filter, decide_eq_true_iff] at hj
    by_contra hxj
    exact (hmin j ⟨hj.1, fun h ↦ hxj (by rw [h])⟩).not_gt hj.2
  -- Hence the linear terms of degree `n` agree modulo higher degree.
  have hS := (raisesDegree_list_prod_sub hpos hdeg hx n v).sub
    (raisesDegree_list_prod_sub hpos hdeg hx n u)
  have hnd : (l.filter fun j ↦ degree (α j) = n).Nodup := (hl.of_map α).filter _
  rw [huv, hQ, sub_sub_sub_cancel_left, ← List.sum_toFinset _ hnd, ← List.sum_toFinset _ hnd,
    ← Finset.sum_sub_distrib] at hS
  -- The linear terms shift weights differently, so the term at `i` vanishes on its own.
  refine hi.2 (sub_eq_zero.mp (hfaith i hi.1 _ (ext fun r s ↦ ?_)))
  by_cases hXrs : X i r s = 0
  · simp [hXrs]
  have hwt := hX i hi.1 r s hXrs
  have hzero := hS.apply_eq_zero (r := r) (s := s) (by simp [hwt, n])
  rw [_root_.Matrix.sum_apply, Finset.sum_eq_single i] at hzero
  · simpa [sub_mul] using hzero
  · intro j hj hji
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at hj
    by_contra hjrs
    have hαj : α j = α i := by
      have := hX j hj.1 r s fun h0 ↦ hjrs (by simp [h0])
      rw [hwt] at this
      exact (add_left_cancel this).symm
    exact hji (List.inj_on_of_nodup_map hl hj.1 hi.1 hαj)
  · intro hi'
    simp [hi.1, n] at hi'

end TauCeti.Matrix
