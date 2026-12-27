/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Integral elements with Frobenius orbit sum one

For any lift of a positive power of arithmetic Frobenius on the algebraic closure of
`ℚ_p`, and any positive length `n`, there is an integral element of period dividing `n`
whose first `n` translates sum to one. The integral bound is independent of `n`, even
when `n` is a large power of `p`. This allows averaging in semilinear representations
without dividing by `n`.

For a `q`-Frobenius, use the roots of unity of order dividing `m = q^n - 1`. Fourier
orthogonality shows that some orbit sum has norm one. Dividing by that fixed unit
normalizes the sum.
-/

public section

open Finset

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

private theorem exists_norm_sum_pow_eq_one {q n : ℕ} (hq : 1 < q) (hn : 0 < n)
    (hm : ¬ p ∣ q ^ n - 1) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (q ^ n - 1)) :
    ∃ j : ℕ, ‖∑ i ∈ range n, (ζ ^ j) ^ (q ^ i)‖ = 1 := by
  let m := q ^ n - 1
  have hmpos : 0 < m := Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hq)
  have hz : ‖ζ‖ = 1 := (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hmpos, hζ.pow_eq_one⟩).norm_eq_one
  let T (j : ℕ) := ∑ i ∈ range n, (ζ ^ j) ^ (q ^ i)
  have hsum : ∑ j ∈ range m, T j / ζ ^ j = m := by
    simp only [T, sum_div]
    rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp [hζ.ne_zero hmpos.ne']
    intro i hi hi0
    have hiq := Nat.one_lt_pow hi0 hq
    have hlt : q ^ i - 1 < m :=
      Nat.sub_lt_sub_right (by omega) (pow_lt_pow_right₀ hq (mem_range.mp hi))
    have hne := hζ.pow_ne_one_of_pos_of_lt (Nat.sub_ne_zero_of_lt hiq) hlt
    have heq (j : ℕ) : (ζ ^ j) ^ (q ^ i) / ζ ^ j = (ζ ^ (q ^ i - 1)) ^ j := by
      rw [← pow_mul, pow_mul', pow_sub₀ _ (hζ.ne_zero hmpos.ne') hiq.le,
        pow_one, mul_pow, inv_pow, div_eq_mul_inv]
    simp_rw [heq]
    exact (geom_sum_eq_zero_iff_pow_eq_one hne m).mpr (by
      rw [← pow_mul, pow_mul', hζ.pow_eq_one, one_pow])
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (nonempty_range_iff.mpr hmpos.ne') (fun j => T j / ζ ^ j)
  rw [hsum, norm_natCast_eq_one_of_not_dvd hm, norm_div, norm_pow, hz, one_pow, div_one] at hj
  refine ⟨j, le_antisymm ?_ hj⟩
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    fun i _ => by simp [norm_pow, hz]

/-- A lift of `p ^ f`-Frobenius has an integral periodic element with orbit sum one
for every positive length `n`. -/
theorem exists_norm_le_one_sum_pow_apply_eq_one {K : Type*} [Field K]
    [Algebra K (PadicAlgCl p)]
    {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p} {f : ℕ} (hf : f ≠ 0)
    (hσ : (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ f) σ) {n : ℕ} (hn : 0 < n) :
    ∃ x : PadicAlgCl p, ‖x‖ ≤ 1 ∧ (σ ^ n) x = x ∧ ∑ i ∈ range n, (σ ^ i) x = 1 := by
  let q := p ^ f
  have hq : 1 < q := Nat.one_lt_pow hf hp.out.one_lt
  have hm : ¬ p ∣ q ^ n - 1 := by
    dsimp only [q]
    rw [← pow_mul]
    exact hp.out.coprime_iff_not_dvd.mp (Nat.coprime_pow_sub_one hp.out.ne_zero
      (mul_ne_zero hf hn.ne'))
  have hmpos := Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hq)
  have : NeZero (q ^ n - 1) := ⟨hmpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (q ^ n - 1)
  obtain ⟨j, hj⟩ := exists_norm_sum_pow_eq_one hq hn hm hζ
  let z := ζ ^ j
  have hz : z ^ (q ^ n - 1) = 1 := by
    rw [← pow_mul, pow_mul', hζ.pow_eq_one, one_pow]
  have hnorm : ‖z‖ = 1 := (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hmpos, hz⟩).norm_eq_one
  have : CharP (IsLocalRing.ResidueField (PadicAlgCl.integerValuationSubring p)) p := by
    rw [_root_.PadicAlgCl.integerValuationSubring_eq_normedField_valuationSubring]
    exact _root_.PadicAlgCl.instCharPResidueField
  have hact : σ z = z ^ q := hσ.smul_eq_pow_of_pow_eq_one _ _ (by
    rwa [ValuationSubring.valuation_natCast_eq_one_iff, ringChar.eq _ p]) hz
  have hpow (i : ℕ) : (σ ^ i) z = z ^ (q ^ i) := by
    simpa only [AlgEquiv.coe_pow, RingHom.coe_pow, RingHom.coe_coe] using
      pow_apply_of_apply_eq_pow (φ := (σ : PadicAlgCl p →+* PadicAlgCl p)) hact i
  have hperiod : (σ ^ n) z = z :=
    (hpow n).trans (pow_eq_self_of_pow_sub_one_eq_one (by positivity) hz)
  let t := ∑ i ∈ range n, (σ ^ i) z
  have ht : ‖t‖ = 1 := by simpa only [t, hpow] using hj
  have htfix : Function.IsFixedPt σ t :=
    map_sum_range_eq_self_of_periodic (σ : PadicAlgCl p →+ PadicAlgCl p)
      (fun i => (σ ^ i) z) (by rw [hperiod, pow_zero, AlgEquiv.one_apply])
      (fun i => by rw [pow_succ', AlgEquiv.mul_apply, AddMonoidHom.coe_ofClass])
  have htpow (i : ℕ) : (σ ^ i) t = t := by
    rw [AlgEquiv.coe_pow]
    exact htfix.iterate i
  refine ⟨z / t, by simp [norm_div, hnorm, ht], by rw [map_div₀, hperiod, htpow], ?_⟩
  simp only [map_div₀, htpow, ← sum_div]
  exact div_self (norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero))

end TauCeti.PadicAlgCl
