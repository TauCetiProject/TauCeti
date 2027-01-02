/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.TensorProduct.Vanishing

/-!
# Annihilators of elements in kernels of maps of tensor products

Let `D` be a nontrivial algebra over a commutative ring `R`, and let `N` be an `R`-module. If an
element of `D ⊗[R] N` is annihilated by a regular element of `D`, then it is also annihilated by an
element of `R` with nonzero image in `D`. More generally, let `P → Q` be an injective linear map of
`R`-modules with `Q` nontrivial. Then every element in the kernel of `N ⊗[R] P → N ⊗[R] Q` is
annihilated by an element of `R` that does not annihilate `Q`.

The first statement is used to contract minimal primes of a tensor product `A ⊗[R] B` of algebras to
`A` without assuming flatness.

## Main results

* `TensorProduct.exists_notMem_annihilator_and_smul_eq_zero_of_lTensor_eq_zero`: the statement for
  an injective linear map to a nontrivial module.
* `TensorProduct.exists_algebraMap_ne_zero_and_smul_eq_zero_of_smul_eq_zero`: the statement for a
  regular element of a nontrivial algebra.
-/

public section

open scoped TensorProduct

namespace TensorProduct

/-- Let `φ : P → Q` be an injective linear map of modules over a commutative ring `R`, with `Q`
nontrivial. If an element of `N ⊗[R] P` becomes zero in `N ⊗[R] Q`, then it is annihilated by an
element of `R` that does not annihilate `Q`. -/
theorem exists_notMem_annihilator_and_smul_eq_zero_of_lTensor_eq_zero {R N P Q : Type*}
    [CommRing R] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] [AddCommMonoid Q]
    [Module R Q] [Nontrivial Q] {φ : P →ₗ[R] Q} (hφ : Function.Injective φ) {x : N ⊗[R] P}
    (hx : φ.lTensor N x = 0) : ∃ r ∉ Module.annihilator R Q, r • x = 0 := by
  -- Since `R` is a ring, the additive monoids `N`, `P` and `Q` are groups.
  let := Module.addCommMonoidToAddCommGroup R (M := N)
  let := Module.addCommMonoidToAddCommGroup R (M := P)
  let := Module.addCommMonoidToAddCommGroup R (M := Q)
  -- Write `x = ∑ i, n i ⊗ₜ u i` with `φ (u i) = ∑ j, a i j • y j` and `∑ i, a i j • n i = 0`.
  obtain ⟨m, n, u, rfl, k, a, y, hy, ha⟩ :=
    TauCeti.lTensor_eq_zero_iff_exists_vanishesTrivially.mp hx
  simp only [Function.comp_apply] at hy
  -- Choose a minor of `a` of maximal size among those that do not annihilate `Q`.
  let A : Matrix (Fin m) (Fin k) R := .of a
  obtain ⟨l, hl, hmax⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun l ↦ ∀ (e : Fin l → Fin m) (f : Fin l → Fin k),
      (A.submatrix e f).det ∈ Module.annihilator R Q)
    (fun h ↦ not_subsingleton Q <| Module.annihilator_eq_top_iff.mp <|
      (Ideal.eq_top_iff_one _).mpr <| by simpa using h Fin.elim0 Fin.elim0)
    ⟨m + 1, fun e f ↦ by
      obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt e (by simp)
      rw [Matrix.det_submatrix_eq_zero_of_apply_eq A f hij he]
      exact zero_mem _⟩
  push Not at hl
  obtain ⟨e, f, hδ⟩ := hl
  let M := A.submatrix e f
  let v (q : Fin l) : P := ∑ s, M.adjugate q s • u (e s)
  -- The minors with one more row and column annihilate `Q`. This is Cramer's rule for the `u i`.
  have hu (i : Fin m) : M.det • u i = ∑ q, a i (f q) • v q := by
    have h (j : Fin k) : (M.det * a i j) • y j =
        (∑ q, a i (f q) * ∑ s, M.adjugate q s * a (e s) j) • y j := by
      have h := Module.mem_annihilator.mp (hmax (Fin.snoc e i) (Fin.snoc f j)) (y j)
      rw [Matrix.det_submatrix_snoc_snoc, sub_smul, sub_eq_zero] at h
      simpa only [A, M, Matrix.of_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
    have hv (q : Fin l) : φ (v q) = ∑ j, (∑ s, M.adjugate q s * a (e s) j) • y j := by
      simp only [v, map_sum, map_smul, hy, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    apply hφ
    calc φ (M.det • u i) = ∑ j, (M.det * a i j) • y j := by
          simp only [map_smul, hy, Finset.smul_sum, smul_smul]
      _ = ∑ j, ∑ q, (a i (f q) * ∑ s, M.adjugate q s * a (e s) j) • y j := by
          simp only [h, Finset.sum_smul]
      _ = ∑ q, ∑ j, (a i (f q) * ∑ s, M.adjugate q s * a (e s) j) • y j := Finset.sum_comm
      _ = φ (∑ q, a i (f q) • v q) := by
          simp only [map_sum, map_smul, hv, Finset.smul_sum, smul_smul]
  refine ⟨M.det, hδ, ?_⟩
  simp only [Finset.smul_sum, ← tmul_smul]
  -- By `hu` and `ha`, the columns `f q` of `a` are relations that make the sum vanish trivially.
  exact sum_tmul_eq_zero_of_vanishesTrivially R
    ⟨l, fun i q ↦ a i (f q), v, hu, fun q ↦ ha (f q)⟩

/-- Let `D` be a nontrivial algebra over a commutative ring `R`, and let `N` be an `R`-module. If an
element `d` of `D` that is regular on `D` by left multiplication annihilates an element `x` of
`D ⊗[R] N`, then so does an element of `R` whose image in `D` is nonzero. Neither `D` nor `N` needs
to be flat over `R`. -/
theorem exists_algebraMap_ne_zero_and_smul_eq_zero_of_smul_eq_zero {R D N : Type*}
    [CommRing R] [Semiring D] [Algebra R D] [Nontrivial D] [AddCommMonoid N] [Module R N]
    {d : D} (hd : IsSMulRegular D d) {x : D ⊗[R] N} (hx : d • x = 0) :
    ∃ r : R, algebraMap R D r ≠ 0 ∧ r • x = 0 := by
  -- `IsSMulRegular D d` is by definition the injectivity of `(d • ·)`.
  have hinj : Function.Injective (Algebra.lsmul R R D d) := by
    rw [Algebra.lsmul_coe]
    exact hd
  obtain ⟨r, hr, hrx⟩ := exists_notMem_annihilator_and_smul_eq_zero_of_lTensor_eq_zero hinj
    (x := TensorProduct.comm R D N x)
    (by rw [LinearMap.lTensor_comm, ← AlgebraTensorModule.smul_eq_lsmul_rTensor, hx, map_zero])
  refine ⟨r, fun h0 ↦ hr ?_, ?_⟩
  · rw [← Module.comap_annihilator (R := D), Ideal.mem_comap, h0]
    exact zero_mem _
  · rwa [← map_smul, LinearEquiv.map_eq_zero_iff] at hrx

end TensorProduct
