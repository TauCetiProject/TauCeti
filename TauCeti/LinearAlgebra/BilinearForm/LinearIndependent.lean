/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.Data.ZMod.FinEquiv

/-!
# Linear independence from the Gram matrix of a bilinear form

A finite family `c` of vectors is linearly independent as soon as its Gram matrix
`G x y = B (c x) (c y)` with respect to a bilinear form `B` is nonsingular: the rows of `G` are
the images of the `c x` under the linear map `m ↦ (y ↦ B m (c y))`, and the rows of a nonsingular
matrix are linearly independent (`Matrix.Nonsingular.linearIndependent_row`). Over a commutative
ring a matrix is nonsingular exactly when its determinant is a non-zero-divisor
(`Matrix.nonsingular_iff_det_mem_nonZeroDivisors`), which gives the determinant criteria below.

## Main results

* `LinearMap.BilinForm.linearIndependent_of_nonsingular`: over a commutative semiring with
  cancellative addition, a family whose Gram matrix is nonsingular is linearly independent.
* `LinearMap.BilinForm.linearIndependent_of_det_mem_nonZeroDivisors`: over a commutative ring, a
  family whose Gram matrix has non-zero-divisor determinant is linearly independent.
* `LinearMap.BilinForm.linearIndependent_of_det_ne_zero`: over a commutative ring without zero
  divisors, a family whose Gram matrix has nonzero determinant is linearly independent.
* `LinearMap.BilinForm.linearIndependent_of_isUnit_det`: a family whose Gram matrix is a
  non-zero-divisor times a matrix of unit determinant is linearly independent.
* `LinearMap.BilinForm.linearIndependent_of_apply_eq_J`: a family whose Gram matrix is the
  standard symplectic matrix `Matrix.J` is linearly independent.
* `LinearMap.BilinForm.finrank_span_pair_eq_two`: a pair of vectors `q, p` with `B q q ≠ 0`,
  `B p p ≠ 0` and `B q p = 0` for a bilinear form over a field spans a plane.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Matrix

variable {R M ι : Type*} [AddCommMonoid M] [Fintype ι] [DecidableEq ι]

section CommSemiring

variable [CommSemiring R] [IsCancelAdd R] [Module R M]

/-- A family whose Gram matrix with respect to a bilinear form is nonsingular is linearly
independent. -/
theorem linearIndependent_of_nonsingular (B : BilinForm R M) {c : ι → M}
    (h : (Matrix.of fun x y => B (c x) (c y)).Nonsingular) : LinearIndependent R c :=
  -- The map `m ↦ (y ↦ B m (c y))` sends `c x` to row `x` of the Gram matrix, by definition.
  .of_comp (LinearMap.pi fun y => B.flip (c y)) h.linearIndependent_row

end CommSemiring

section CommRing

variable [CommRing R] [Module R M]

/-- A family whose Gram matrix with respect to a bilinear form has non-zero-divisor determinant is
linearly independent. -/
theorem linearIndependent_of_det_mem_nonZeroDivisors (B : BilinForm R M) {v : ι → M}
    {G : Matrix ι ι R} (hG : ∀ i j, B (v i) (v j) = G i j) (hd : G.det ∈ nonZeroDivisors R) :
    LinearIndependent R v := by
  refine B.linearIndependent_of_nonsingular <| nonsingular_iff_det_mem_nonZeroDivisors.mpr ?_
  have hmat : (Matrix.of fun i j => B (v i) (v j)) = G := by ext i j; simp [hG]
  rwa [hmat]

/-- A family whose Gram matrix with respect to a bilinear form has nonzero determinant is
linearly independent. -/
theorem linearIndependent_of_det_ne_zero [NoZeroDivisors R] (B : BilinForm R M) {c : ι → M}
    (h : (Matrix.of fun x y => B (c x) (c y)).det ≠ 0) : LinearIndependent R c :=
  B.linearIndependent_of_det_mem_nonZeroDivisors (fun _ _ => by simp)
    (mem_nonZeroDivisors_of_ne_zero h)

/-- If the Gram matrix of a finite family `v` is `a` times a matrix of unit determinant, with `a` a
non-zero-divisor, then `v` is linearly independent. -/
theorem linearIndependent_of_isUnit_det {B : BilinForm R M} {a : R} {v : ι → M}
    {G : Matrix ι ι R} (ha : a ∈ nonZeroDivisors R) (hG : ∀ i j, B (v i) (v j) = a * G i j)
    (hdet : IsUnit G.det) : LinearIndependent R v :=
  B.linearIndependent_of_det_mem_nonZeroDivisors (G := a • G) (fun i j => by simp [hG]) <| by
    rw [det_smul]; exact mul_mem (pow_mem ha _) hdet.mem_nonZeroDivisors

/-- A family `d` indexed by `l ⊕ l` whose Gram matrix with respect to a bilinear form is the
standard symplectic matrix `Matrix.J`, of unit determinant, is linearly independent. -/
theorem linearIndependent_of_apply_eq_J {l : Type*} [Finite l] [DecidableEq l]
    (B : BilinForm R M) {d : l ⊕ l → M} (h : ∀ x y, B (d x) (d y) = J l R x y) :
    LinearIndependent R d := by
  have := Fintype.ofFinite l
  exact linearIndependent_of_isUnit_det (nonZeroDivisors R).one_mem
    (fun x y => by rw [one_mul, h]) (isUnit_det_J l R)

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V} {q p : V}

/-- A pair `(q, p)` with `B q q ≠ 0`, `B p p ≠ 0` and `B q p = 0` for a bilinear form `B`, for
instance a pair orthonormal for `B`, spans a two-dimensional subspace. -/
theorem finrank_span_pair_eq_two (hqq : B q q ≠ 0) (hqp : B q p = 0) (hpp : B p p ≠ 0) :
    Module.finrank K (Submodule.span K {q, p}) = 2 := by
  have hli : LinearIndependent K ![q, p] := by
    refine LinearIndependent.pair_iff.2 fun s u h ↦ ?_
    have hs : s = 0 := by simpa [hqq, hqp] using congrArg (B q) h
    subst hs
    exact ⟨rfl, by simpa [hpp] using congrArg (B p) h⟩
  rw [← Matrix.range_cons_cons_empty q p ![], finrank_span_eq_card hli, Fintype.card_fin]

end Field

end LinearMap.BilinForm

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M]

/-- The Gram matrix is the negative cycle matrix, counting both adjacent edges with
multiplicity even for cycles of length one or two. -/
def IsNegTwoCycle {R : Type*} [CommRing R] [Module R M] (B : LinearMap.BilinForm R M)
    {n : ℕ} [NeZero n] (D : ZMod n → M) : Prop :=
  ∀ i j : ZMod n, B (D i) (D j) =
    -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
      (if j = i - 1 then 1 else 0)

theorem isNegTwoCycle_iff {R : Type*} [CommRing R] [Module R M] (B : LinearMap.BilinForm R M)
    {n : ℕ} [NeZero n] (D : ZMod n → M) : B.IsNegTwoCycle D ↔
  ∀ i j : ZMod n, B (D i) (D j) =
    -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
      (if j = i - 1 then 1 else 0) := Iff.rfl

/-- The quadratic form of a cycle with `D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]`
is `-∑ i, (c i - c (i + 1)) ^ 2`. -/
theorem apply_sum_cycle_eq_neg_sum_sq {R : Type*} [CommRing R] [Module R M]
    (B : LinearMap.BilinForm R M) {n : ℕ} [NeZero n]
    {D : ZMod n → M}
    (hD : B.IsNegTwoCycle D)
    (c : ZMod n → R) :
    B (∑ i, c i • D i) (∑ i, c i • D i) =
      -∑ i : ZMod n, (c i - c (i + 1)) ^ 2 := by
  classical
  unfold IsNegTwoCycle at hD
  have hB : B (∑ i, c i • D i) (∑ j, c j • D j) =
      ∑ i : ZMod n, (-2 * c i ^ 2 + c i * c (i + 1) + c i * c (i - 1)) := by
    rw [map_sum B, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul B, LinearMap.smul_apply, smul_eq_mul, map_sum]
    simp only [map_smul, smul_eq_mul, hD, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hshift : ∑ i : ZMod n, c i * c (i - 1) = ∑ i : ZMod n, c (i + 1) * c i := by
    simpa [add_sub_cancel_right] using
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i : ZMod n ↦ c i * c (i - 1)).symm
  have hsq : ∑ i : ZMod n, c (i + 1) ^ 2 = ∑ i : ZMod n, c i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun i : ZMod n ↦ c i ^ 2
  have hcomm : ∑ i : ZMod n, c (i + 1) * c i = ∑ i : ZMod n, c i * c (i + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [hB, Finset.sum_add_distrib, sub_sq, Finset.sum_sub_distrib, hshift, hcomm, hsq,
    ← Finset.mul_sum, mul_assoc]; ring

/-- A combination of the cycle vectors of square zero has constant coefficients. -/
theorem eq_at_zero_and_sum_of_cycle_sq_eq_zero {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [Module R M] (B : LinearMap.BilinForm R M)
    {n : ℕ} [NeZero n]
    {D : ZMod n → M}
    (hD : B.IsNegTwoCycle D)
    (c : ZMod n → R) (hc : B (∑ i, c i • D i) (∑ i, c i • D i) = 0) :
    (∀ i, c i = c 0) ∧ ∑ i, c i • D i = c 0 • ∑ i, D i := by
  have hq := B.apply_sum_cycle_eq_neg_sum_sq hD c
  rw [hc, eq_comm, neg_eq_zero] at hq
  have hall := ZMod.eq_at_zero_of_sum_cycle_sq_eq_zero hq
  refine ⟨hall, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hall i]

/-- A cycle of vectors with `D_i · D_j = -2 [i = j] + [j = i + 1] + [j = i - 1]` whose sum has
injective scalar multiplication is linearly independent over `R`. -/
theorem linearIndependent_of_cycle {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [Module R M] (B : LinearMap.BilinForm R M)
    {n : ℕ} [NeZero n]
    {D : ZMod n → M}
    (hD : B.IsNegTwoCycle D)
    (hsum : Function.Injective (fun k : R ↦ k • ∑ i : ZMod n, D i)) :
    LinearIndependent R D := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  obtain ⟨hall, hline⟩ := B.eq_at_zero_and_sum_of_cycle_sq_eq_zero hD c (by rw [hc, map_zero])
  have hsmul := hline.symm.trans hc
  intro i
  rw [hall i, hsum (hsmul.trans (zero_smul _ _).symm)]

end LinearMap.BilinForm
