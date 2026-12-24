/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
public import TauCeti.LinearAlgebra.End.JordanChain.Partition
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.Data.Multiset.CountLE
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Kernel

/-!
# Elementary divisors from truncations and Jordan blocks

For a finite length module over a discrete valuation ring, the successive differences of the
lengths of its truncations count the exponents above a threshold. A second difference gives
each multiplicity. Over a coefficient field, multiplication by a uniformizer has one Jordan
block per elementary divisor for each dimension of the residue field.
-/

public section

open Module IsLocalRing
open scoped Pointwise

namespace TauCeti.IsDiscreteValuationRing

variable {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M]

/-- Length of the truncation expressed directly in terms of the intrinsic multiset. -/
theorem toNat_length_quotient_pow_maximalIdeal_smul_top (hM : IsFiniteLength R M) (k : ℕ) :
    (length R (M ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R M))).toNat =
      ((elementaryDivisors R M).map (min k)).sum := by
  obtain ⟨n, e, he, ⟨f⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  rw [length_quotient_pow_maximalIdeal_smul_top f, ← he, Multiset.map_map]
  rw [ENat.toNat_natCast, Finset.sum_eq_multiset_sum]
  rfl

/-- Three consecutive truncations recover the multiplicity of the exponent `k + 1`. -/
theorem count_elementaryDivisors_succ (hM : IsFiniteLength R M) (k : ℕ) :
    let d := fun i : ℕ ↦ (length R (M ⧸ (maximalIdeal R ^ i • ⊤ : Submodule R M))).toNat
    (elementaryDivisors R M).count (k + 1) = (d (k + 1) - d k) - (d (k + 2) - d (k + 1)) := by
  dsimp only
  simp only [toNat_length_quotient_pow_maximalIdeal_smul_top hM,
    Multiset.sum_map_min_add_one, Nat.add_sub_cancel_left]
  have h := Multiset.countP_ge_eq_count_add_countP_gt (elementaryDivisors R M) (k + 1)
  exact (Nat.sub_eq_of_eq_add h).symm

variable (K : Type*) [Field K] [Algebra K R] [Module K M] [IsScalarTower K R M]
  {π : R}

/-- The kernel of the uniformizer power has dimension given by the length of the
corresponding truncation times the residue degree. -/
theorem finrank_ker_lsmul_pow (hM : IsFiniteLength R M) (hπ : Irreducible π) (k : ℕ) :
    finrank K (LinearMap.ker (Algebra.lsmul K K M π ^ k)) =
      (length R (M ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R M))).toNat *
        finrank K (ResidueField R) := by
  rw [← map_pow, hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul]
  change finrank K (Submodule.torsionBy R M (π ^ k)) =
    (length R (QuotSMulTop (π ^ k) M)).toNat * _
  rw [length_quotSMulTop_eq_length_torsionBy _ (length_ne_top_iff.mpr hM)]
  exact TauCeti.finrank_eq_length_mul_finrank_residueField K R _

variable [FiniteDimensional K M]

private theorem finiteLength_of_finiteDimensional (K R M : Type*) [Field K] [CommRing R]
    [Algebra K R] [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    [FiniteDimensional K M] : IsFiniteLength R M :=
  TauCeti.isFiniteLength_of_tower K (length_ne_top_iff.mp length_ne_top)

/-- The action of a uniformizer on a module finite dimensional over the base field
vanishes when raised to the length of the module. -/
theorem lsmul_pow_toNat_length_eq_zero (M : Type*) [AddCommGroup M] [Module R M]
    [Module K M] [IsScalarTower K R M] [FiniteDimensional K M] (hπ : Irreducible π) :
    Algebra.lsmul K K M π ^ (length R M).toNat = 0 := by
  have hM := finiteLength_of_finiteDimensional K R M
  apply LinearMap.ker_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_ker_lsmul_pow K hM hπ, TauCeti.finrank_eq_length_mul_finrank_residueField K R M,
    toNat_length_quotient_pow_maximalIdeal_smul_top hM, length_eq_sum_elementaryDivisors hM,
    ENat.toNat_natCast]
  have h (s : Multiset ℕ) : s.map (min s.sum) = s := by
    refine (Multiset.map_congr (f := min s.sum) (g := id) rfl ?_).trans (Multiset.map_id _)
    intro x hx
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
    exact min_eq_right (by simp)
  rw [h]

/-- The uniformizer acts nilpotently on a module finite dimensional over the base field. -/
theorem isNilpotent_lsmul (M : Type*) [AddCommGroup M] [Module R M] [Module K M]
    [IsScalarTower K R M] [FiniteDimensional K M] (hπ : Irreducible π) :
    IsNilpotent (Algebra.lsmul K K M π) :=
  ⟨_, lsmul_pow_toNat_length_eq_zero K M hπ⟩

/-- Every elementary divisor contributes a block of its size for each residue degree. -/
theorem jordanPartition_lsmul_parts (hπ : Irreducible π) :
    ((Algebra.lsmul K K M π).jordanPartition
      (isNilpotent_lsmul K M hπ)).parts =
      finrank K (ResidueField R) • elementaryDivisors R M := by
  have hM := finiteLength_of_finiteDimensional K R M
  ext k
  rw [Multiset.count_nsmul]
  cases k with
  | zero =>
    rw [Multiset.count_eq_zero_of_notMem (fun h ↦ (Nat.lt_irrefl 0) (Nat.Partition.parts_pos _ h)),
      Multiset.count_eq_zero_of_notMem (fun h ↦ (Nat.lt_irrefl 0)
        (pos_of_mem_elementaryDivisors h)), mul_zero]
  | succ k =>
    rw [Module.End.count_jordanPartition_parts_succ, count_elementaryDivisors_succ hM]
    simp only [finrank_ker_lsmul_pow K hM hπ, ← Nat.sub_mul]
    exact mul_comm _ _

/-- For modules finite dimensional over the base field, the conjugacy class of the
uniformizer action determines the module up to isomorphism over the valuation ring.
The conjugating map itself need not be linear over the valuation ring. -/
theorem nonempty_linearEquiv_iff_exists_linearEquiv_conj_lsmul_eq
    {N : Type*} [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
    [FiniteDimensional K N] (hπ : Irreducible π) :
    Nonempty (M ≃ₗ[R] N) ↔
      ∃ e : M ≃ₗ[K] N, e.conj (Algebra.lsmul K K M π) = Algebra.lsmul K K N π := by
  rw [nonempty_linearEquiv_iff_elementaryDivisors_eq
      (finiteLength_of_finiteDimensional K R M) (finiteLength_of_finiteDimensional K R N),
    Module.End.exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq _ _
      (isNilpotent_lsmul K M hπ) (isNilpotent_lsmul K N hπ),
    jordanPartition_lsmul_parts K hπ, jordanPartition_lsmul_parts K hπ]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  by_cases hd : finrank K (ResidueField R) = 0
  · have : Subsingleton M := (Module.finrank_eq_zero_iff_of_free K M).mp (by
      rw [TauCeti.finrank_eq_length_mul_finrank_residueField K R M, hd, mul_zero])
    have : Subsingleton N := (Module.finrank_eq_zero_iff_of_free K N).mp (by
      rw [TauCeti.finrank_eq_length_mul_finrank_residueField K R N, hd, mul_zero])
    rw [elementaryDivisors_eq_zero_of_subsingleton, elementaryDivisors_eq_zero_of_subsingleton]
  ext i
  have he := congrArg (Multiset.count i) h
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) he

end TauCeti.IsDiscreteValuationRing
