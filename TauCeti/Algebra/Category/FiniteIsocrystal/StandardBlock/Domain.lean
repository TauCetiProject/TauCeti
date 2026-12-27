/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Simple
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.FieldTheory.Galois.FixedField

/-!
# The coprime standard blocks are the ones whose endomorphism ring is a domain

Let `σ` be an automorphism of a field `L` over a field `E`, and let `π ∈ L` be nonzero and fixed by
`σ`. If `s` and `r > 0` have a common divisor `d > 1`, the endomorphism ring of the standard block
`D(s, r)` has zero divisors, whatever the fixed field of `σ` is.

Suppose moreover that `σ` preserves a discrete valuation of rank one on `L` with uniformizer `π`.
For coprime `s` and `r > 0` the block `D(s, r)` is then simple
(`TauCeti.FiniteIsocrystal.simple_standardBlock`), so its endomorphism ring is a division ring. So
under this hypothesis the endomorphism ring of `D(s, r)` is a domain exactly when `s` and `r` are
coprime.

For `s = d m` and `r = d n`, let `Π` be the inverse shift of `D(s, r)`, which satisfies
`Π ^ r = π ^ (-s)`. The endomorphisms `Π ^ n` and `c = π ^ (-m)` commute and have the same `d`-th
power, so `(Π ^ n - c) * ∑ i < d, Π ^ (n i) c ^ (d - 1 - i) = 0`, and neither factor is zero.

## Main results

* `TauCeti.FiniteIsocrystal.not_noZeroDivisors_end_standardBlock`: the endomorphism ring of a
  non-coprime block has zero divisors.
* `TauCeti.FiniteIsocrystal.isDomain_end_standardBlock_iff`: if `σ` preserves a discrete valuation
  of rank one and fixes its uniformizer `π`, the endomorphism ring of `D(s, r)` is a domain exactly
  when `s` and `r` are coprime.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Definition 8.2.7 and Proposition 8.2.8.
-/

public section

open CategoryTheory IntermediateField

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type u} [Field E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {π : L} {hπ : π ≠ 0} {s : ℤ} {r : ℕ}

/-- For `a` fixed by `σ` and `k < r`, the coefficient at `e_(r-1)` of `Π ^ k a ^ l e_(r-1)` in
`D(s, r)` is `a ^ l` if `k = 0`, and `0` otherwise. -/
private theorem shift_pow_mul_diagonal_pow_hom_single_rev_zero [NeZero r] (hσπ : σ π = π)
    (a : fixedField (Subgroup.zpowers (σ ^ r))) (ha : σ a = a) {k : ℕ} (hk : k < r) (l : ℕ) :
    ((standardBlockShift (hπ := hπ) (s := s) hσπ ^ k * standardBlockDiagonal hπ s r a ^ l).asHom.hom
      (Pi.single (Fin.rev 0) 1) : Fin r → L) (Fin.rev 0) = if k = 0 then (a : L) ^ l else 0 := by
  have hc : (standardBlockDiagonal hπ s r a ^ l).asHom.hom (Pi.single (Fin.rev 0) 1) =
      (a : L) ^ l • (Pi.single (Fin.rev 0) 1 : Fin r → L) := by
    rw [← map_pow, standardBlockDiagonal_hom_single, SubmonoidClass.coe_pow,
      Function.iterate_fixed (by rw [map_pow, ha]), Pi.smul_single_one]
  have hP := standardBlockShift_pow_hom_single_rev_zero (hπ := hπ) (s := s) hσπ ⟨k, hk⟩
  rw [End.mul_asHom, hom_comp, LinearMap.comp_apply, hc, map_smul, hP, Pi.smul_apply]
  by_cases h : k = 0
  · subst h; simp
  · rw [Pi.single_eq_of_ne, smul_zero, ite_eq_right h]
    exact fun h' => h (congrArg Fin.val (Fin.rev_injective h')).symm

/-- **The endomorphism ring of a non-coprime block has zero divisors.** If `σ` fixes `π` and `s` and
`r > 0` are not coprime, then `End D(s, r)` has zero divisors. -/
theorem not_noZeroDivisors_end_standardBlock [NeZero r] (hσπ : σ π = π)
    (hsr : ¬s.natAbs.Coprime r) : ¬NoZeroDivisors (End (standardBlock σ hπ s r)) := by
  intro _
  obtain ⟨n, hn⟩ := Nat.gcd_dvd_right s.natAbs r
  obtain ⟨m, hm⟩ := Int.natCast_dvd.2 (Nat.gcd_dvd_left s.natAbs r)
  have hd0 : 0 < s.natAbs.gcd r := Nat.gcd_pos_of_pos_right _ (NeZero.pos r)
  have hd1 : s.natAbs.gcd r ≠ 1 := mt Nat.coprime_iff_gcd_eq_one.mpr hsr
  generalize s.natAbs.gcd r = d at hn hm hd0 hd1
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left (hn ▸ NeZero.pos r)
  have hfix : σ (π ^ (-m)) = π ^ (-m) := by rw [map_zpow₀, hσπ]
  let a : fixedField (Subgroup.zpowers (σ ^ r)) := ⟨π ^ (-m), by
    rw [mem_fixedField_zpowers_iff, AlgEquiv.coe_pow]; exact Function.iterate_fixed hfix r⟩
  let c := standardBlockDiagonal hπ s r a
  let P := standardBlockShift (hπ := hπ) (s := s) (r := r) hσπ
  have hcomm : Commute (P ^ n) c :=
    Commute.pow_left (standardBlockShift_mul_diagonal hσπ (x := a) (y := a) hfix.symm) n
  have hpow : (P ^ n) ^ d = c ^ d := by
    rw [← pow_mul, mul_comm n d, ← hn, ← map_pow]
    refine standardBlockShift_pow_rank_eq_diagonal hσπ ?_
    rw [SubmonoidClass.coe_pow, ← zpow_natCast, ← zpow_mul, hm]
    congr 1
    ring
  have hcoord (k l : ℕ) (hk : k < r) := shift_pow_mul_diagonal_pow_hom_single_rev_zero
    (hπ := hπ) (s := s) hσπ a hfix hk l
  have h0 := hcomm.mul_geom_sum₂ d
  rw [hpow, sub_self] at h0
  have hu : (a : L) ≠ 0 := zpow_ne_zero _ hπ
  have hnr : n < r := hn ▸ lt_mul_left hn0 (by omega)
  -- Neither factor vanishes: their coefficients at `e_(r-1)` are `-π ^ (-m)` and `π ^ (-m (d-1))`.
  rcases mul_eq_zero.1 h0 with h | h
  · have h1 := hcoord n 0 hnr
    have h2 := hcoord 0 1 (NeZero.pos r)
    rw [pow_zero, mul_one, sub_eq_zero.1 h, ite_eq_right hn0.ne'] at h1
    rw [pow_zero, one_mul, pow_one, h1] at h2
    exact hu (by simpa using h2.symm)
  · have h1 : ∑ i ∈ Finset.range d, ((P ^ (n * i) * c ^ (d - 1 - i)).asHom.hom
        (Pi.single (Fin.rev 0) 1) : Fin r → L) (Fin.rev 0) = 0 := by
      have h1 := congrFun (LinearMap.congr_fun (congrArg (fun f => f.asHom.hom) h)
        (Pi.single (Fin.rev 0) 1)) (Fin.rev 0)
      simp only [End.sum_asHom, hom_sum, LinearMap.sum_apply, Finset.sum_apply, ← pow_mul] at h1
      -- The carrier of `D(s, r)` is `Fin r → L`, whose zero vector is the zero function.
      exact h1
    rw [Finset.sum_eq_single 0] at h1
    · rw [mul_zero, hcoord 0 _ (NeZero.pos r)] at h1
      exact pow_ne_zero _ hu (by simpa using h1)
    · intro i hi hi0
      have hlt : n * i < r := by
        rw [hn, mul_comm d]
        exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hi) hn0
      rw [hcoord _ _ hlt, ite_eq_right (Nat.mul_ne_zero hn0.ne' hi0)]
    · exact fun h => absurd (Finset.mem_range.2 hd0) h

/-- **The endomorphism ring of `D(s, r)` is a domain exactly when `s` and `r` are coprime**, for
`r > 0`, if `σ` fixes a uniformizer `π` of a discrete valuation of rank one which it preserves. It
is then a division ring, by the `DivisionRing (End X)` instance of
`Mathlib.CategoryTheory.Preadditive.Schur` and `simple_standardBlock`. -/
theorem isDomain_end_standardBlock_iff [NeZero r] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπu : v.IsUniformizer π) (hσπ : σ π = π) :
    IsDomain (End (standardBlock σ hπ s r)) ↔ s.natAbs.Coprime r := by
  refine ⟨fun _ => by_contra fun hsr =>
    not_noZeroDivisors_end_standardBlock (hπ := hπ) hσπ hsr inferInstance, fun hsr => ?_⟩
  have := simple_standardBlock (hπ := hπ) hv hπu hσπ hsr
  infer_instance

end TauCeti.FiniteIsocrystal
