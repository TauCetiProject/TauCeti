/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.LinearAlgebra.End.CompositionRange
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LinearAlgebra.End.Basic

/-!
# Cyclic norms of endomorphisms

For an endomorphism `f` satisfying `f ^ n = 1` with `n` invertible, the kernel of the
cyclic norm `∑ j < n, f ^ j` is the image of `1 - f`, and the latter splits off from
the fixed submodule. For a commuting family the simultaneous norm kernels are thus
exactly the image of the product of the differences.

This is the cyclic averaging argument used to identify ramified vectors in
`New.Data.ramifiedSourceForms_eq_range` in lsernau/grh-lean, revision `72fead1`,
`grh/src/New/UpperBound/Size/ShortColumns.lean`.

The quotient of the module by the image of `1 - f` is the module of coinvariants of `f`. On it the
norm is multiplication by `n`, for every `n`. If the module is torsion free, `f ^ n = 1` and `n ≠
0`, the norm of `x` vanishes exactly when the class of `x` in the coinvariants is a torsion class
(`Module.End.sum_pow_apply_eq_zero_iff_isOfFinAddOrder_mk`). No invertibility of `n` is needed.

If `f ^ n` only scales a vector `x`, by `c`, then the sum of the first `n * q` iterates of `x` is
`1 + c + ⋯ + c ^ (q - 1)` times the sum of the first `n` (`Module.End.sum_range_mul_pow_apply`).
-/

public section

open LinearMap

namespace Module.End

section PartialNorm

/-- If `f ^ n` scales `x` by `c`, then the sum of the first `n * q` iterates of `x` is the sum of
the first `n` iterates, scaled by `1 + c + ⋯ + c ^ (q - 1)`. -/
theorem sum_range_mul_pow_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {f : End R M} {c : R} {x : M} {n : ℕ} (h : (f ^ n) x = c • x) (q : ℕ) :
    ∑ i ∈ Finset.range (n * q), (f ^ i) x =
      (∑ j ∈ Finset.range q, c ^ j) • ∑ i ∈ Finset.range n, (f ^ i) x := by
  rw [Finset.sum_range_mul_eq_sum_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm, pow_add, mul_apply_eq_comp, pow_mul, pow_apply_of_eq_smul h, map_smul]

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] (f : End R M) {n : ℕ}

/-- The difference `1 - f` maps `x + f x + ⋯ + f ^ (n - 1) x` to `x - f ^ n x`. -/
theorem one_sub_apply_sum_pow_apply (n : ℕ) (x : M) :
    (1 - f) (∑ i ∈ Finset.range n, (f ^ i) x) = x - (f ^ n) x := by
  simpa only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.sub_apply, one_apply_eq_self] using
    LinearMap.congr_fun (mul_neg_geom_sum f n) x

/-- The difference `1 - f` maps the sum of the partial norms `x + f x + ⋯ + f ^ (i - 1) x` for
`i < n` to `n • x - (x + f x + ⋯ + f ^ (n - 1) x)`. -/
theorem one_sub_apply_sum_sum_pow_apply (n : ℕ) (x : M) :
    (1 - f) (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, (f ^ j) x) =
      n • x - ∑ i ∈ Finset.range n, (f ^ i) x := by
  simp only [map_sum (1 - f) (fun i ↦ ∑ j ∈ Finset.range i, (f ^ j) x), one_sub_apply_sum_pow_apply,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]

/-- If `f ^ n = 1`, then the cyclic norm vanishes on the image of `1 - f`. -/
theorem sum_pow_apply_one_sub_apply_of_pow_eq_one (hf : f ^ n = 1) (x : M) :
    ∑ i ∈ Finset.range n, (f ^ i) ((1 - f) x) = 0 := by
  have h := LinearMap.congr_fun (geom_sum_mul_neg f n) x
  rw [hf, sub_self] at h
  simpa only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.zero_apply] using h

end PartialNorm

section Coinvariants

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) {n : ℕ}

/-- The powers of `f` act trivially on the coinvariants `M ⧸ range (1 - f)`. -/
@[simp]
theorem mk_range_one_sub_pow_apply (i : ℕ) (x : M) :
    (Submodule.Quotient.mk ((f ^ i) x) : M ⧸ range (1 - f)) = Submodule.Quotient.mk x :=
  ((Submodule.Quotient.eq _).2 (mem_range.2 ⟨_, f.one_sub_apply_sum_pow_apply i x⟩)).symm

/-- The endomorphism `f` acts trivially on the coinvariants `M ⧸ range (1 - f)`. -/
@[simp]
theorem mk_range_one_sub_apply (x : M) :
    (Submodule.Quotient.mk (f x) : M ⧸ range (1 - f)) = Submodule.Quotient.mk x := by
  have h := f.mk_range_one_sub_pow_apply 1 x
  rwa [pow_one] at h

/-- In the coinvariants `M ⧸ range (1 - f)`, the class of `x + f x + ⋯ + f ^ (n - 1) x` is `n`
times the class of `x`. -/
@[simp]
theorem mk_range_one_sub_sum_pow_apply (n : ℕ) (x : M) :
    (Submodule.Quotient.mk (∑ i ∈ Finset.range n, (f ^ i) x) : M ⧸ range (1 - f)) =
      n • Submodule.Quotient.mk x := by
  rw [← Submodule.mkQ_apply, map_sum]
  simp only [Submodule.mkQ_apply, mk_range_one_sub_pow_apply, Finset.sum_const, Finset.card_range]

/-- **Torsion classes of the coinvariants.** Let `M` be torsion free and `f ^ n = 1` with `n ≠ 0`.
Then `x + f x + ⋯ + f ^ (n - 1) x = 0` exactly when the class of `x` in `M ⧸ range (1 - f)` has
finite additive order. -/
theorem sum_pow_apply_eq_zero_iff_isOfFinAddOrder_mk [IsAddTorsionFree M] (hn : n ≠ 0)
    (hf : f ^ n = 1) (x : M) :
    ∑ i ∈ Finset.range n, (f ^ i) x = 0 ↔
      IsOfFinAddOrder (Submodule.Quotient.mk x : M ⧸ range (1 - f)) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · intro h
    refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
    rw [← mk_range_one_sub_sum_pow_apply, h, Submodule.Quotient.mk_zero]
  · rintro ⟨k, hk, h⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨y, hy⟩ := mem_range.1 h
    have h0 := f.sum_pow_apply_one_sub_apply_of_pow_eq_one hf y
    simp_rw [hy, map_nsmul] at h0
    rw [← Finset.smul_sum] at h0
    exact (nsmul_eq_zero_iff_right hk.ne').1 h0

end Coinvariants

/-- When `f ^ n = 1` and `n` is invertible in the coefficient ring, the image of
`1 - f` is the kernel of the cyclic norm `1 + f + ⋯ + f ^ (n - 1)`. -/
theorem range_one_sub_eq_ker_geom_sum {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (f : End R M) {n : ℕ} (hn : IsUnit (n : R)) (hf : f ^ n = 1) :
    range (1 - f) = ker (∑ j ∈ Finset.range n, f ^ j) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact mem_ker.mpr (by
      simpa only [LinearMap.sum_apply] using f.sum_pow_apply_one_sub_apply_of_pow_eq_one hf y)
  · intro x hx
    have hsum : ∑ j ∈ Finset.range n, (x - (f ^ j) x) ∈ range (1 - f) := by
      apply Submodule.sum_mem
      intro j _
      exact mem_range.mpr ⟨_, f.one_sub_apply_sum_pow_apply j x⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← LinearMap.sum_apply, mem_ker.mp hx, sub_zero, ← Nat.cast_smul_eq_nsmul R] at hsum
    exact ((range (1 - f)).smul_mem_iff_of_isUnit hn).mp hsum

/-- The fixed submodule of an endomorphism of invertible period is complementary to
the image of its difference from the identity. -/
theorem isCompl_ker_range_one_sub_of_pow_eq_one {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (f : End R M) {n : ℕ} (hn : IsUnit (n : R)) (hf : f ^ n = 1) :
    IsCompl (ker (1 - f)) (range (1 - f)) := by
  let N : End R M := ∑ j ∈ Finset.range n, f ^ j
  have hr : range (1 - f) = ker N := f.range_one_sub_eq_ker_geom_sum hn hf
  have hfixed (x : M) (hx : x ∈ ker (1 - f)) : N x = (n : R) • x := by
    have hfx : f x = x := (sub_eq_zero.mp (by simpa using mem_ker.mp hx)).symm
    have hpow (j : ℕ) : (f ^ j) x = x := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hfx]
    simp [N, LinearMap.sum_apply, hpow, Nat.cast_smul_eq_nsmul]
  refine ⟨disjoint_iff_inf_le.mpr (fun x hx ↦ ?_), codisjoint_iff_le_sup.mpr ?_⟩
  · obtain ⟨hx, hx'⟩ := Submodule.mem_inf.mp hx
    rw [hr, mem_ker, hfixed x hx] at hx'
    exact ((⊥ : Submodule R M).smul_mem_iff_of_isUnit hn).mp (by simpa using hx')
  · intro x _
    obtain ⟨u, hu⟩ := hn
    let y : M := (↑u⁻¹ : R) • N x
    have hNy : N x ∈ ker (1 - f) := by
      have h := f.one_sub_apply_sum_pow_apply n x
      rwa [hf, one_apply_eq_self, sub_self, ← LinearMap.sum_apply, ← mem_ker] at h
    have hy : y ∈ ker (1 - f) := (ker (1 - f)).smul_mem _ hNy
    have hy' : x - y ∈ range (1 - f) := by
      rw [hr, mem_ker, map_sub, hfixed y hy, sub_eq_zero]
      simp [y, ← hu, smul_smul]
    exact Submodule.mem_sup.mpr ⟨y, hy, x - y, hy', add_sub_cancel _ _⟩

end Module.End

namespace List

/-- For a finite family of commuting endomorphisms of invertible periods, the image of the
product of `1 - f i` consists exactly of the vectors with zero cyclic norm for every factor. -/
theorem range_map_prod_one_sub_eq_iInf_ker_geom_sum {R M ι : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (s : List ι) (f : ι → Module.End R M) (n : ι → ℕ)
    (hcomm : s.Pairwise fun i j ↦ Commute (f i) (f j))
    (hn : ∀ i ∈ s, IsUnit (n i : R)) (hf : ∀ i ∈ s, f i ^ n i = 1) :
    (s.map fun i ↦ 1 - f i).prod.range = ⨅ i ∈ s, ker (∑ j ∈ Finset.range (n i), f i ^ j) := by
  rw [s.range_map_prod_eq_iInf_range _
    (hcomm.imp fun {i j} h ↦ (Commute.one_right (1 - f i)).sub_right
      ((Commute.one_left (f j)).sub_left h))
    (fun i hi ↦ (f i).isCompl_ker_range_one_sub_of_pow_eq_one (hn i hi) (hf i hi))]
  exact iInf_congr fun i ↦ iInf_congr fun hi ↦
    (f i).range_one_sub_eq_ker_geom_sum (hn i hi) (hf i hi)

end List
