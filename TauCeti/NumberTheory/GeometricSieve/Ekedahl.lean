/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometricSieve.LargePrimes
public import TauCeti.NumberTheory.GeometricSieve.SmallPrimes
public import TauCeti.RingTheory.MvPolynomial.StronglyDvd
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.NumberTheory.GeometricSieve.LatticePoints
import TauCeti.RingTheory.Jacobson.DimensionLEOne
import TauCeti.RingTheory.KrullDimension.GenericFiber
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# The quantitative Ekedahl sieve

For a closed subscheme `Y` of affine `n`-space over the integers and a bounded region `B`,
count the lattice points in `r • B` reducing into `Y` modulo at least one prime above `M`.
The bound in `TauCeti.GeometricSieve.quantitative_ekedahl_sieve` is
`O(r ^ n / (M ^ (k - 1) * log M) + r ^ (n - k + 1))` for codimension at least `k`.
For `k ≥ 2` the count divided by `r ^ n` becomes arbitrarily small by first taking `M`
large and then taking `r` large.

It suffices to check codimension over the rationals. In particular, finitely many exceptional
fibres only affect the constant. The split at `p = r` counts points on `Y(ℤ)` separately
on the large-prime side because each such point belongs to infinitely many pairs.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, Theorem 3.3.
-/

public section

open MvPolynomial
open scoped Pointwise

namespace TauCeti.GeometricSieve

variable {ι : Type*} (I : Ideal (MvPolynomial ι ℤ)) {B : Set (ι → ℝ)}

/-- The contribution from primes exceeding the dilation factor, including the integral
points of the subscheme. Here `d` bounds the dimension of the generic fibre. -/
theorem exists_ncard_exists_large_prime_le_of_ringKrullDim_map_le [Finite ι] {d : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) ≤ d)
    (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
        ∃ p : ℕ, p.Prime ∧ r < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}.ncard : ℝ) ≤
        C * r ^ (d + 1) := by
  let := Fintype.ofFinite ι
  obtain ⟨A, hA, hZ⟩ := exists_ncard_intCast_mem_smul_zeroLocus_le _ hB hd
  obtain ⟨D, hD, hP⟩ := exists_finite_and_ncard_pairs_large_prime_le_of_ringKrullDim_map_le I hd hB
  refine ⟨A + D, by positivity, fun r hr ↦ ?_⟩
  let Z := {a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
    (fun i ↦ (a i : ℚ)) ∈ zeroLocus ℚ (I.map (map (Int.castRingHom ℚ)))}
  have hfin : Z.Finite :=
    (hB.smul₀ r).finite_setOf_intCast_mem.subset fun _ ha ↦ ha.1
  obtain ⟨hfinP, hcardP⟩ := hP r hr
  rw [add_mul]
  refine (Nat.cast_le.mpr ((Set.ncard_le_ncard ?_ (hfin.union (hfinP.image Prod.fst))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_image_le hfinP) _)))).trans ?_
  · rintro a ⟨ha, p, hp, hrp, hy⟩
    by_cases hz : ∃ f ∈ I, eval a f ≠ 0
    · exact .inr ⟨(a, p), ⟨ha, hp, hrp, hz, hy⟩, rfl⟩
    push Not at hz
    left
    refine ⟨ha, mem_zeroLocus_iff.mpr fun f hf ↦ RingHom.mem_ker.mp ?_⟩
    apply Ideal.map_le_iff_le_comap.mpr _ hf
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← algebraMap_int_eq,
      aeval_map_algebraMap, aeval_intCast_eq_intCast_eval, hz g hg, Int.cast_zero]
  · rw [Nat.cast_add]
    exact add_le_add ((hZ r hr).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (Nat.le_succ d)) hA)) hcardP

variable [Fintype ι]

/-- If the generic fibre is empty, a prime admitting a point is bounded independently
of the dilation. This also treats codimensions larger than the number of variables. -/
private theorem exists_ncard_exists_large_prime_le_of_empty
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) = ⊥)
    (hB : Bornology.IsBounded B) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
        ∃ p : ℕ, p.Prime ∧ r < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}.ncard : ℝ) ≤
        C * r ^ ((Fintype.card ι : ℝ) - k + 1) := by
  -- The weighted point bound with exponents 1 and 0 gives p · #Y(𝔽_p) ≤ K for p > M.
  obtain ⟨K, M, hK⟩ := exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_map_add_le I
    (n := 0) (k := 1) (by simp [hd])
  obtain ⟨A, hA, h⟩ := hB.exists_ncard_intCast_mem_smul_le
  refine ⟨A * (max K M : ℝ) ^ k, by positivity, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  set S := {a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
    ∃ p : ℕ, p.Prime ∧ r < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}
  by_cases hrM : r ≤ (max K M : ℝ)
  · refine (Nat.cast_le.mpr (Set.ncard_le_ncard (s := S) (fun _ ha ↦ ha.1)
      (hB.smul₀ r).finite_setOf_intCast_mem)).trans ((h r hr).trans ?_)
    calc A * r ^ Fintype.card ι
        = A * r ^ k * r ^ ((Fintype.card ι : ℝ) - k) := by
          rw [Real.rpow_sub hr0, Real.rpow_natCast, Real.rpow_natCast]
          field_simp
      _ ≤ _ := by
        gcongr
        linarith
  · suffices S = ∅ by
      rw [this, Set.ncard_empty, Nat.cast_zero]
      positivity
    apply Set.eq_empty_of_forall_notMem
    rintro a ⟨_, p, hp, hrp, hy⟩
    have hp' : max K M < p := by exact_mod_cast (lt_of_not_ge hrM).trans hrp
    have := Fact.mk hp
    have hb := hK p hp (max_lt_iff.mp hp').2
    rw [pow_one, pow_zero, mul_one] at hb
    exact (max_lt_iff.mp hp').1.not_ge ((Nat.le_mul_of_pos_left p
      (Set.ncard_pos (Set.toFinite _) |>.mpr ⟨fun i ↦ (a i : ZMod p), hy⟩)).trans hb)

/-- The large-prime error with a real exponent, including empty generic fibres. -/
private theorem exists_ncard_exists_large_prime_le_rpow {k : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) + k ≤ Fintype.card ι)
    (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
        ∃ p : ℕ, p.Prime ∧ r < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}.ncard : ℝ) ≤
        C * r ^ ((Fintype.card ι : ℝ) - k + 1) := by
  by_cases hk : k ≤ Fintype.card ι
  · have hdim : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) ≤
        (↑(Fintype.card ι - k) : WithBot ℕ∞) := by
      rw [← ENat.WithBot.add_le_add_natCast_right_iff (c := k), ← Nat.cast_add,
        Nat.sub_add_cancel hk]
      exact hd
    obtain ⟨C, hC, h⟩ := exists_ncard_exists_large_prime_le_of_ringKrullDim_map_le I hdim hB
    refine ⟨C, hC, fun r hr ↦ ?_⟩
    simpa only [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] using h r hr
  · apply exists_ncard_exists_large_prime_le_of_empty I _ hB
    rw [← WithBot.lt_zero_iff_eq_bot]
    by_contra! h
    exact hk (by exact_mod_cast (le_add_of_nonneg_left h).trans hd)

/-- **Quantitative Ekedahl sieve under a generic codimension bound.** For a bounded region
`B` and a subscheme of codimension at least `k` over `ℚ`, the estimate holds uniformly in the
dilation `r ≥ 1` and the prime cutoff `M > 1`. -/
theorem quantitative_ekedahl_sieve_of_ringKrullDim_map_add_le {k : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) + k ≤ Fintype.card ι)
    (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r M : ℝ, 1 ≤ r → 1 < M →
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}.ncard : ℝ) ≤
        C * (r ^ Fintype.card ι / (M ^ (k - 1) * Real.log M) +
          r ^ ((Fintype.card ι : ℝ) - k + 1)) := by
  by_cases hk : 2 ≤ k
  · let S := fun p : ℕ ↦ {a : ι → ZMod p | ∀ f ∈ I, aeval a f = 0}
    obtain ⟨K, N, hK⟩ := exists_ncard_zmod_points_mul_pow_le_of_ringKrullDim_map_add_le I hd
    obtain ⟨A, hA, hsmall⟩ := exists_ncard_exists_prime_reduction_mem_le S hk
      (C₀ := K) (M₀ := N) (fun p hp hpN ↦ by
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
        rw [Real.rpow_sub hp0, Real.rpow_natCast, Real.rpow_natCast, ← mul_div_assoc,
          le_div_iff₀ (by positivity)]
        exact_mod_cast hK p hp (by exact_mod_cast hpN)) hB
    obtain ⟨D, -, hlarge⟩ := exists_ncard_exists_large_prime_le_rpow I hd hB
    refine ⟨max A D, le_max_of_le_left hA, fun r M hr hM ↦ ?_⟩
    have hr0 : 0 ≤ r := by linarith
    have hlog := Real.log_pos hM
    have hf := (hB.smul₀ r).finite_setOf_intCast_mem
    have hs := hsmall r M hr0 hM
    have hl := hlarge r hr
    rw [mul_add]
    refine le_trans ?_ ((add_le_add hs hl).trans (add_le_add ?_ ?_))
    · rw [← Nat.cast_add, Nat.cast_le]
      refine (Set.ncard_le_ncard ?_ ?_).trans (Set.ncard_union_le _ _)
      · rintro a ⟨ha, p, hp, hMp, hy⟩
        rcases le_or_gt (p : ℝ) r with hpr | hrp
        · exact .inl ⟨ha, p, hp, hMp, hpr, hy⟩
        · exact .inr ⟨ha, p, hp, hrp, hy⟩
      · apply Set.Finite.union <;> exact hf.subset fun _ ha ↦ ha.1
    · rw [mul_div_assoc]
      gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _
  · -- In codimension at most one the second term alone covers the whole region.
    obtain ⟨C, hC, h⟩ := hB.exists_ncard_intCast_mem_smul_le
    refine ⟨C, hC, fun r M hr hM ↦ ?_⟩
    refine (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (hB.smul₀ r).finite_setOf_intCast_mem)).trans
      ((h r hr).trans (mul_le_mul_of_nonneg_left ?_ hC))
    · exact fun _ ha ↦ ha.1
    · have hlog := Real.log_pos hM
      have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

/-- **Quantitative Ekedahl sieve** (Bhargava, Theorem 3.3). For a closed subscheme of
codimension at least `k` in affine space over `ℤ`, count each lattice point of `r • B` once
if its reduction belongs to the subscheme at any prime above `M`. -/
theorem quantitative_ekedahl_sieve {k : ℕ}
    (hd : ringKrullDim (MvPolynomial ι ℤ ⧸ I) + k ≤ Fintype.card ι + 1)
    (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r M : ℝ, 1 ≤ r → 1 < M →
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}.ncard : ℝ) ≤
        C * (r ^ Fintype.card ι / (M ^ (k - 1) * Real.log M) +
          r ^ ((Fintype.card ι : ℝ) - k + 1)) := by
  apply quantitative_ekedahl_sieve_of_ringKrullDim_map_add_le I _ hB
  have h := (add_le_add_left
    (ringKrullDim_quotient_map_map_algebraMap_add_one_le (K := ℚ) Int.not_isField I)
    (k : WithBot ℕ∞)).trans hd
  rwa [algebraMap_int_eq, add_right_comm, ENat.WithBot.add_le_add_one_right_iff] at h

open Filter Topology

/-- **Qualitative Ekedahl sieve.** In generic codimension at least two, the upper density
relative to `r ^ n` of points reducing into the subscheme at some prime above `M` tends to
zero as `M` tends to infinity. -/
theorem tendsto_limsup_ncard_exists_prime_div_pow_atTop_zero
    (hd : ringKrullDim (MvPolynomial ι ℚ ⧸ I.map (map (Int.castRingHom ℚ))) + 2 ≤ Fintype.card ι)
    (hB : Bornology.IsBounded B) :
    Tendsto (fun M : ℝ ↦ limsup (fun r : ℝ ↦
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}.ncard : ℝ) /
        r ^ Fintype.card ι) atTop) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := quantitative_ekedahl_sieve_of_ringKrullDim_map_add_le I (k := 2)
    (by simpa using hd) hB
  let u := fun M r : ℝ ↦
    ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
      ∃ p : ℕ, p.Prime ∧ M < p ∧ ∀ f ∈ I, aeval (fun i ↦ (a i : ZMod p)) f = 0}.ncard : ℝ) /
      r ^ Fintype.card ι
  have hb (M : ℝ) (hM : 1 < M) : limsup (u M) atTop ∈ Set.Icc 0 (C / (M * Real.log M)) := by
    have hlim : Tendsto (fun r : ℝ ↦ C / (M * Real.log M) + C / r) atTop
        (𝓝 (C / (M * Real.log M))) := by
      have ht : Tendsto (fun r : ℝ ↦ C / r) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using ht.const_add (C / (M * Real.log M))
    have hle : ∀ᶠ r : ℝ in atTop, u M r ≤ C / (M * Real.log M) + C / r := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : 0 < r := by linarith
      refine (div_le_div_of_nonneg_right (h r M hr hM) (by positivity)).trans_eq ?_
      norm_num
      rw [show (Fintype.card ι : ℝ) - 2 + 1 = Fintype.card ι - 1 by ring,
        Real.rpow_sub_one hr0.ne', Real.rpow_natCast]
      have := Real.log_pos hM
      field_simp
    have h0 : ∀ᶠ r : ℝ in atTop, 0 ≤ u M r := by
      filter_upwards [eventually_ge_atTop 0] with r hr
      unfold u
      positivity
    exact ⟨le_limsup_of_frequently_le h0.frequently (hlim.isBoundedUnder_le.mono_le hle),
      (limsup_le_limsup hle (isBoundedUnder_of_eventually_ge h0).isCoboundedUnder_le
        hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq⟩
  have ht : Tendsto (fun M : ℝ ↦ C / (M * Real.log M)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_gt_atTop 1).mono fun M hM ↦ (hb M hM).1)
    ((eventually_gt_atTop 1).mono fun M hM ↦ (hb M hM).2)

/-- **Common large prime divisors of two polynomial values.** If the polynomials have no
common factor of positive degree over `ℚ`, the locus where their values share a prime divisor
above `M` has the codimension-two sieve bound. -/
theorem exists_ncard_exists_prime_dvd_eval_le_of_isRelPrime {f g : MvPolynomial ι ℤ}
    (hfg : IsRelPrime (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) g))
    (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r M : ℝ, 1 ≤ r → 1 < M →
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ (p : ℤ) ∣ eval a f ∧ (p : ℤ) ∣ eval a g}.ncard : ℝ) ≤
        C * (r ^ Fintype.card ι / (M * Real.log M) + r ^ ((Fintype.card ι : ℝ) - 1)) := by
  obtain ⟨C, hC, h⟩ := quantitative_ekedahl_sieve_of_ringKrullDim_map_add_le
    (Ideal.span {f, g}) (k := 2) (by
      rw [Ideal.map_span, Set.image_pair]
      simpa [ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card] using
        Ideal.ringKrullDim_quotient_span_pair_add_two_le_of_isRelPrime hfg) hB
  refine ⟨C, hC, fun r M hr hM ↦ ?_⟩
  have hs := h r M hr hM
  norm_num [show (Fintype.card ι : ℝ) - 2 + 1 = Fintype.card ι - 1 by ring] at hs
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ?_)).trans hs
  · rintro a ⟨ha, p, hp, hMp, hf, hg⟩
    refine ⟨ha, p, hp, hMp, fun q hq ↦ ?_⟩
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hq
    rw [aeval_intCast_eq_intCast_eval, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [map_add, map_mul]
    exact dvd_add (hf.mul_left _) (hg.mul_left _)
  · exact (hB.smul₀ r).finite_setOf_intCast_mem.subset fun _ ha ↦ ha.1

/-- If an integral polynomial is coprime over `ℚ` to one of its partial derivatives, the
points where it is strongly divisible by the square of some prime above `M` satisfy the
codimension-two sieve bound. -/
theorem exists_ncard_exists_prime_stronglyDvdAt_le_of_isRelPrime
    (f : MvPolynomial ι ℤ) (i : ι)
    (hf : IsRelPrime (map (Int.castRingHom ℚ) f) (pderiv i (map (Int.castRingHom ℚ) f)))
    (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r M : ℝ, 1 ≤ r → 1 < M →
      ({a : ι → ℤ | (fun j ↦ (a j : ℝ)) ∈ r • B ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ f.StronglyDvdAt p ((p : ℤ) ^ 2) a}.ncard : ℝ) ≤
        C * (r ^ Fintype.card ι / (M * Real.log M) + r ^ ((Fintype.card ι : ℝ) - 1)) := by
  rw [pderiv_map] at hf
  obtain ⟨C, hC, h⟩ := exists_ncard_exists_prime_dvd_eval_le_of_isRelPrime hf hB
  refine ⟨C, hC, fun r M hr hM ↦ (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ?_)).trans
    (h r M hr hM)⟩
  · rintro a ⟨ha, p, hp, hMp, hs⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact ⟨ha, p, hp, hMp, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs.dvd_eval,
      hs.dvd_eval_pderiv (IsRegular.of_ne_zero hp0).left i⟩
  · exact (hB.smul₀ r).finite_setOf_intCast_mem.subset fun _ ha ↦ ha.1

end TauCeti.GeometricSieve
