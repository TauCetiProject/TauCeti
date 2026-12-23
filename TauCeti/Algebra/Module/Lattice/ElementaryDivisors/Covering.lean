/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors.Chain
public import TauCeti.Algebra.Module.Lattice.LengthIndex
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Data.Fintype.Fiber

/-!
# Steps of length one between lattices

Let `R` be a discrete valuation ring with maximal ideal `𝔪` and fraction field `K`, and let `L` and
`M` be full lattices in a `K`-vector space `V`. This file reads the relation `M ⋖ L`, that is,
`M ≤ L` with `L / M` of length one, off the elementary divisors of `(L, M)`, and determines the
chains `M ⋖ N ⋖ L` of two such steps.

The elementary divisors are nonnegative exactly when `M ≤ L`, they are at most `1` exactly when
`𝔪 L ≤ M`, and their sum is the index `Submodule.lengthIndex L M`. Hence `M ⋖ L` holds exactly
when `(L, M)` is bounded by the vector `(1, 0, …, 0)`, and the pairs bounded by `(2, 0, …, 0)` are
those with `M ≤ L` of index `2`. For these bounds the chains of
`Submodule.IsTypeLE.exists_between` are the lattices `N` with `M ⋖ N ⋖ L`. They depend on more
than `M` and `L`:

* if `𝔪 L` is not contained in `M`, so that `L / M` is cyclic, then `N = M + 𝔪 L` is the only
  possibility;
* if `V` is a plane and `M = 𝔪 L`, then the possible `N` are the lines of the residue plane
  `L / 𝔪 L`, so they form a projective line over the residue field `κ`. This is
  `Submodule.covByCovByEquivProjectivization` in `TauCeti.RingTheory.LocalRing.CovBy`. It applies
  because the residue plane, in the form `κ ⊗[R] L`, has dimension `2` by
  `Submodule.IsFullLattice.finrank_residueField_tensorProduct`.

For a plane these are the two cases: the elementary divisors are `0, 2` in the first and `1, 1` in
the second. So the map sending a chain of two steps of length one to its end points is onto the
pairs of index `2`, but it is not injective. The first case is
`Submodule.existsUnique_covBy_covBy`, for submodules of an arbitrary module over a local ring; this
file states it in terms of elementary divisors.

## Main results

* `Submodule.forall_latticeElementaryDivisors_nonneg_iff`,
  `Submodule.forall_latticeElementaryDivisors_le_one_iff`: the inclusions `M ≤ L` and `𝔪 L ≤ M` in
  terms of elementary divisors.
* `Submodule.latticeElementaryDivisors_eq_replicate_one_iff`: all elementary divisors are `1`
  exactly when `M = 𝔪 L`.
* `Submodule.lengthIndex_eq_sum_latticeElementaryDivisors`: the index is the sum of the elementary
  divisors.
* `Submodule.isTypeLE_single_iff`, `Submodule.isTypeLE_single_one_iff_covBy`: the bounds
  `(n, 0, …, 0)` and `(1, 0, …, 0)`.
* `Submodule.existsUnique_covBy_covBy_of_latticeElementaryDivisors_eq`: existence and uniqueness of
  the intermediate lattice in the cyclic case.

## References

* P. Scholze, J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics Studies
  207 (2020), Lecture 20, Definition 20.4.2 and Proposition 20.4.5, for convolution of Schubert
  varieties at a common leg, whose fibres for `GL₂` are described by these chains.
-/

public section

open IsLocalRing Module TauCeti
open scoped Pointwise

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} [L.IsFullLattice K] [M.IsFullLattice K]

/-! ### Inclusions and elementary divisors -/

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- For a member `b i` of a basis of a full lattice `L` and a uniformizer `t`, the vector
`t ^ k • b i` lies in `L` exactly when `0 ≤ k`. -/
private theorem zpow_smul_basis_mem_iff {ι : Type*} {t : R} (ht : Irreducible t)
    (b : Basis ι R L) (i : ι) {k : ℤ} :
    algebraMap R K t ^ k • (b i : V) ∈ L ↔ 0 ≤ k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ ?_⟩
  · have hr := b.extendOfIsFullLattice_repr_coe K ⟨_, h⟩ i
    have hb : (b.extendOfIsFullLattice K).repr (b i) i = 1 := by
      rw [b.extendOfIsFullLattice_repr_coe K]
      simp
    rw [map_smul, smul_apply, hb, smul_eq_mul, mul_one] at hr
    by_contra! hk
    -- Then `t ^ (-k)` is a unit of `R`.
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    have ht₀ : algebraMap R K t ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
    refine ht.not_isUnit ((isUnit_pow_iff (n := m) (by omega)).1 (.of_mul_eq_one
      (b.repr ⟨_, h⟩ i) (IsFractionRing.injective R K ?_)))
    rw [map_mul, ← hr]
    simp [ht₀]
  · lift k to ℕ using hk
    rw [zpow_natCast, ← map_pow, algebraMap_smul]
    exact L.smul_mem _ (b i).property

/-- All elementary divisors of `(L, M)` are at least `n` exactly when `M` is contained in
`t ^ n L`, for a uniformizer `t` viewed as a unit `π` of `K`. -/
theorem forall_le_latticeElementaryDivisors_iff {t : R} (ht : Irreducible t) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K t) {n : ℤ} :
    (∀ a ∈ L.latticeElementaryDivisors K M, n ≤ a) ↔ M ≤ π ^ n • L := by
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  have hc (i) : (c i : V) ∈ π ^ n • L ↔ n ≤ a i := by
    have h : (π ^ n)⁻¹ • (c i : V) = algebraMap R K t ^ (a i - n) • (b i : V) := by
      rw [hbc, ← hπ, sub_eq_neg_add, zpow_add₀ π.ne_zero, mul_smul]
      simp [Units.smul_def]
    refine mem_pointwise_smul_iff_inv_smul_mem.trans ?_
    rw [h, zpow_smul_basis_mem_iff ht, sub_nonneg]
  rw [hD]
  simp only [Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, ← hc]
  refine ⟨fun h ↦ ?_, fun h i ↦ h (c i).property⟩
  rw [← c.span_range_extendOfIsFullLattice (K := K), span_le]
  rintro _ ⟨i, rfl⟩
  simpa using h i

/-- All elementary divisors of `(L, M)` are at most `n` exactly when `M` contains `t ^ n L`, for a
uniformizer `t` viewed as a unit `π` of `K`. -/
theorem forall_latticeElementaryDivisors_le_iff {t : R} (ht : Irreducible t) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K t) {n : ℤ} :
    (∀ a ∈ L.latticeElementaryDivisors K M, a ≤ n) ↔ π ^ n • L ≤ M := by
  have h := forall_le_latticeElementaryDivisors_iff (L := M) (M := L) ht hπ (n := -n)
  rw [latticeElementaryDivisors_swap] at h
  refine Iff.trans ?_ (h.trans ?_)
  · simp
  · rw [_root_.zpow_neg]
    exact pointwise_smul_le_iff.symm

variable (K) in
/-- All elementary divisors of `(L, M)` are nonnegative exactly when `M ≤ L`. -/
theorem forall_latticeElementaryDivisors_nonneg_iff :
    (∀ a ∈ L.latticeElementaryDivisors K M, 0 ≤ a) ↔ M ≤ L := by
  obtain ⟨t, π, ht, hπ, -⟩ := exists_units_maximalIdeal_smul_eq R K V
  simpa using forall_le_latticeElementaryDivisors_iff (L := L) (M := M) ht hπ (n := 0)

variable (K) in
/-- All elementary divisors of `(L, M)` are at most `1` exactly when `M` contains `𝔪 L`. -/
theorem forall_latticeElementaryDivisors_le_one_iff :
    (∀ a ∈ L.latticeElementaryDivisors K M, a ≤ 1) ↔ maximalIdeal R • L ≤ M := by
  obtain ⟨t, π, ht, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  simpa [h𝔪] using forall_latticeElementaryDivisors_le_iff (L := L) (M := M) ht hπ (n := 1)

/-- All elementary divisors of `(L, M)` are `1` exactly when `M = 𝔪 L`. -/
theorem latticeElementaryDivisors_eq_replicate_one_iff :
    L.latticeElementaryDivisors K M = Multiset.replicate (finrank K V) 1 ↔
      M = maximalIdeal R • L := by
  obtain ⟨t, π, ht, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  have h₁ := forall_le_latticeElementaryDivisors_iff (L := L) (M := M) ht hπ (n := 1)
  have h₂ := forall_latticeElementaryDivisors_le_iff (L := L) (M := M) ht hπ (n := 1)
  rw [zpow_one] at h₁ h₂
  rw [Multiset.eq_replicate, h𝔪, le_antisymm_iff (a := M), ← h₁, ← h₂, ← forall₂_and]
  simp [le_antisymm_iff, and_comm]

variable (K L M) in
/-- The index `idx(L, M)` of two full lattices is the sum of their elementary divisors. -/
theorem lengthIndex_eq_sum_latticeElementaryDivisors :
    lengthIndex L M = (L.latticeElementaryDivisors K M).sum := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ht₀ : algebraMap R K t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  -- `M` is the image of `L` under the diagonal map with entries `t ^ a i` in the basis `b`.
  let B := b.extendOfIsFullLattice K
  let g := Matrix.toLin B B (Matrix.diagonal fun i ↦ algebraMap R K t ^ a i)
  have hdet : LinearMap.det g = algebraMap R K t ^ ∑ i, a i := by
    rw [LinearMap.det_toLin, Matrix.det_diagonal,
      Finset.prod_zpow_eq_zpow_sum_of_isUnit _ ht₀.isUnit]
  have hM : L.map (g.restrictScalars R) = M := by
    conv_lhs => rw [← b.span_range_extendOfIsFullLattice (K := K)]
    rw [map_span, ← c.span_range_extendOfIsFullLattice (K := K), ← Set.range_comp]
    refine congrArg (fun w ↦ span R (Set.range w)) (funext fun i ↦ ?_)
    have h := Matrix.toLin_self B B (Matrix.diagonal fun i ↦ algebraMap R K t ^ a i) i
    simpa [B, hbc, Matrix.diagonal_apply] using h
  have := lengthIndex_map_right_self_eq_log_ordFrac_det K L (g := g)
    (hdet ▸ zpow_ne_zero _ ht₀)
  rw [hM, hdet, map_zpow₀, Ring.ordFrac_irreducible ht, WithZero.log_zpow, WithZero.log_exp] at this
  rw [this, hD, smul_eq_mul, mul_one, Finset.sum_map_val]

/-- For `n : ℕ`, the pair `(L, M)` is bounded by the vector with the single nonzero entry `n`
exactly when `M` is a sublattice of `L` of index `n`. -/
theorem isTypeLE_single_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank K V) (i : ι) (n : ℕ) :
    L.IsTypeLE K M (Pi.single i (n : ℤ)) ↔ M ≤ L ∧ lengthIndex L M = n := by
  obtain ⟨a, ha⟩ := Multiset.exists_map_univ_eq (X := ι) (L.latticeElementaryDivisors K M)
    (by simp [hι])
  rw [isTypeLE_iff_majorizes ha.symm, majorizes_single_iff n.cast_nonneg,
    ← forall_latticeElementaryDivisors_nonneg_iff K, lengthIndex_eq_sum_latticeElementaryDivisors K,
    ← ha, Finset.sum_map_val]
  simp [Pi.le_def]

/-- The pair `(L, M)` is bounded by the vector `(1, 0, …, 0)` exactly when `M` is a maximal
proper submodule of `L`, that is, when `M ≤ L` and `L / M` has length one. -/
theorem isTypeLE_single_one_iff_covBy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank K V) (i : ι) :
    L.IsTypeLE K M (Pi.single i 1) ↔ M ⋖ L := by
  rw [covBy_iff_le_and_lengthIndex_eq_one]
  exact_mod_cast isTypeLE_single_iff hι i 1

/-- If the elementary divisors of `(L, M)` are `0` and `2`, so that `V` is a plane, then there is
exactly one submodule `N` with `M ⋖ N ⋖ L`. -/
theorem existsUnique_covBy_covBy_of_latticeElementaryDivisors_eq
    (h : L.latticeElementaryDivisors K M = {0, 2}) :
    ∃! N : Submodule R V, M ⋖ N ∧ N ⋖ L := by
  refine existsUnique_covBy_covBy ((forall_latticeElementaryDivisors_nonneg_iff K).1 ?_) ?_ ?_
  · simp [h]
  · simp [lengthIndex_eq_sum_latticeElementaryDivisors K, h]
  · simp [← forall_latticeElementaryDivisors_le_one_iff K, h]

end Submodule
