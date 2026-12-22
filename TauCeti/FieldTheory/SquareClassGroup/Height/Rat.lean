/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Height.Basic

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.FieldTheory.SquareClassGroup.Height.Map
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Heights of rational square classes and of their images in a number field

Over `ℚ`, with the ring of integers `𝓞 ℚ`, every square class is the class of a unique squarefree
integer `n`, and its height is `|n|` (`TauCeti.SquareClassGroup.height_squareClass_intCast`). So
the square classes of `ℚ` of height at most `N` are counted by the squarefree integers in
`[-N, N]`: there are at most `2N + 1` of them.

Let `K` be a number field of degree `d`. A rational prime `p` that is unramified in `K` and has odd
valuation in a rational number `q` splits into primes of `K` whose norms multiply to `p ^ d`, all
of which have odd valuation in `q`; only the finitely many ramified primes can be lost
(`TauCeti.SquareClassGroup.height_pow_finrank_le_mul_height_squareClassMap`). So the height over
`K` of the image of a rational class `q` is at least a constant multiple of `H(q) ^ d`, and a
coset `a + q_K` of the image of `ℚˣ / ℚˣ²` in `Kˣ / Kˣ²` contains only `O(X ^ (1 / d))` classes of
height at most `X`. For an imaginary quadratic field this is the `O(√X)` bound on each coset of
descending quadratic twists of an elliptic curve.

## Main results

* `TauCeti.SquareClassGroup.height_squareClass_intCast`: the class of a squarefree integer `n`
  has height `|n|`.
* `TauCeti.SquareClassGroup.exists_squarefree_squareClass_intCast_eq`: every square class of `ℚ`
  is the class of a squarefree integer.
* `TauCeti.SquareClassGroup.ncard_setOf_height_le_rat_le`: at most `2N + 1` square classes of `ℚ`
  have height at most `N`.
* `TauCeti.SquareClassGroup.exists_ncard_setOf_height_le_rpow`: in a number field of degree `d`,
  a coset of the image of the rational square classes has `O(X ^ (1 / d))` classes of height at
  most `X`.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), Remark 3.6(ii), p. 7.
* M. Bhargava, Z. Klagsbrun, R. J. Lemke Oliver, A. Shnidman, *Three-isogeny Selmer groups and
  ranks of abelian varieties in quadratic twist families over a number field*, Duke Math. J. 168
  (2019), §2, for the height.
-/

public section

namespace TauCeti.SquareClassGroup

open IsDedekindDomain NumberField Module Rat.HeightOneSpectrum

/-- A height-one prime of `𝓞 ℚ` lies in the odd support of the class of a squarefree integer `n`
exactly when its rational prime divides `n`. -/
theorem mem_oddSupport_squareClass_intCast {n : ℤ} (hn : Squarefree n)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    v ∈ (squareClass (Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn.ne_zero))).oddSupport (𝓞 ℚ) ↔
      (Ideal.absNorm v.asIdeal : ℤ) ∣ n := by
  rw [oddSupport_squareClass, mem_oddSupport]
  set x := Multiplicative.toAdd (v.valuationOfNeZero (Units.mk0 (n : ℚ)
    (Int.cast_ne_zero.mpr hn.ne_zero)))
  -- The valuation of `n` at `v` is `exp x` with `-1 ≤ x ≤ 0`, and `x = 0` exactly when `v ∤ n`.
  have hx : WithZero.exp x = v.valuation ℚ n := by
    have := HeightOneSpectrum.valuationOfNeZero_eq v
      (Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn.ne_zero))
    rw [Units.val_mk0] at this
    rw [← this, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
  have h1 : -1 ≤ x := by
    rw [← WithZero.exp_le_exp, hx]
    exact exp_neg_one_le_valuation_intCast v hn
  have h2 : x ≤ 0 := by
    rw [← WithZero.exp_le_exp, hx, WithZero.exp_zero, ← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
    exact v.valuation_le_one _
  have h3 : x = 0 ↔ ¬(Ideal.absNorm v.asIdeal : ℤ) ∣ n := by
    rw [← WithZero.exp_inj, hx, WithZero.exp_zero, valuation_eq_one_iff_not_dvd]
    simp [absNorm_asIdeal, Int.natCast_dvd, (prime_natGenerator v).ne_one]
  rw [Int.odd_iff, ← not_iff_not, ← h3]
  constructor <;> intro <;> omega

/-- **The height of a squarefree integer.** Over `ℚ`, the class of a squarefree integer `n` has
height `|n|`. -/
@[simp]
theorem height_squareClass_intCast {n : ℤ} (hn : Squarefree n) :
    height (𝓞 ℚ) (squareClass (Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn.ne_zero))) =
      n.natAbs := by
  classical
  rw [height_eq_prod]
  set F := (oddSupport_finite (R := 𝓞 ℚ)
    (squareClass (Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn.ne_zero)))).toFinset
  -- The norms of the primes of the odd support are the prime factors of `|n|`.
  have himage : F.image (fun v ↦ Ideal.absNorm v.asIdeal) = n.natAbs.primeFactors := by
    ext p
    simp only [Finset.mem_image, F, Set.Finite.mem_toFinset, mem_oddSupport_squareClass_intCast hn,
      Nat.mem_primeFactors, Int.natAbs_ne_zero.mpr hn.ne_zero, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨prime_absNorm_asIdeal v, Int.natCast_dvd.mp hv⟩
    · rintro ⟨hp, hpn⟩
      obtain ⟨v, rfl⟩ := exists_absNorm_eq (𝓞 ℚ) hp
      exact ⟨v, Int.natCast_dvd.mpr hpn, rfl⟩
  rw [← Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hn), ← himage,
    Finset.prod_image fun v _ w _ h ↦ absNorm_asIdeal_injective h]

/-- Every square class of `ℚ` is the class of a squarefree integer. -/
theorem exists_squarefree_squareClass_intCast_eq (s : SquareClassGroup ℚ) :
    ∃ (n : ℤ) (hn : Squarefree n),
      squareClass (Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn.ne_zero)) = s := by
  obtain ⟨r, d, hrd, hd⟩ :=
    IsFractionRing.exists_sq_mul_squarefree ℤ ((Additive.toMul s.out : ℚˣ) : ℚ)
  have hr : r ≠ 0 := by
    rintro rfl
    exact (Additive.toMul s.out).ne_zero (by simpa using hrd.symm)
  refine ⟨d, hd, ?_⟩
  rw [← squareClass_toMul_out s, ← squareClass_sq_mul (Units.mk0 r hr)]
  congr 1
  ext
  simp [← hrd]

/-- **Linear count of the square classes of `ℚ`.** At most `2N + 1` square classes of `ℚ` have
height at most `N`: each is the class of a squarefree integer `n` with `|n| ≤ N`. -/
theorem ncard_setOf_height_le_rat_le (N : ℕ) :
    {s : SquareClassGroup ℚ | height (𝓞 ℚ) s ≤ N}.ncard ≤ 2 * N + 1 := by
  choose n hn hns using exists_squarefree_squareClass_intCast_eq
  refine (Set.ncard_le_ncard_of_injOn n (t := ↑(Finset.Icc (-(N : ℤ)) N)) (fun s hs ↦ ?_)
    (fun s _ t _ h ↦ ?_) (Finset.finite_toSet _)).trans ?_
  · rw [Set.mem_ofPred_eq, ← hns s, height_squareClass_intCast (hn s)] at hs
    rw [Finset.coe_Icc, Set.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
    exact_mod_cast hs
  · rw [← hns s, ← hns t]
    congr 1
    ext
    simp [h]
  · rw [Set.ncard_coe_finset, Int.card_Icc]
    omega

variable (K : Type*) [Field K] [NumberField K]

/-- **The height of the image of a rational square class in a number field.** For a number field
`K` of degree `d` there is `c ≥ 1` with `H(q) ^ d ≤ c ^ d · H_K(q_K)` for every square class `q`
of `ℚ`, where `q_K` is its image in `K`; `c` is the product of the primes ramified in `K`. -/
theorem exists_height_pow_finrank_le :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ q : SquareClassGroup ℚ, height (𝓞 ℚ) q ^ finrank ℚ K ≤
      c ^ finrank ℚ K * height (𝓞 K) ((algebraMap ℚ K).squareClassMap q) := by
  have hT : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∈ ramifiedPrimes K}.Finite :=
    (finite_ramifiedPrimes (K := K)).preimage absNorm_asIdeal_injective.injOn
  refine ⟨∏ v ∈ hT.toFinset, Ideal.absNorm v.asIdeal,
    Finset.one_le_prod fun v _ ↦ (Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top).le,
    height_pow_finrank_le_mul_height_squareClassMap _ fun w hw ↦ ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
  exact ramificationIdx_eq_one_of_absNorm_notMem_ramifiedPrimes _ hw w.asIdeal

variable {K}

/-- **The square classes of a number field in a rational coset have few small heights.** Let `K`
be a number field of degree `d` and `a` a square class of `K`. The classes of `K` of the form
`a + q_K`, with `q_K` the image of a square class `q` of `ℚ`, number `O(X ^ (1 / d))` among those
of height at most `X`. -/
theorem exists_ncard_setOf_height_le_rpow (a : SquareClassGroup K) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ({t : SquareClassGroup K | (∃ q : SquareClassGroup ℚ,
          t = a + (algebraMap ℚ K).squareClassMap q) ∧ (height (𝓞 K) t : ℝ) ≤ X}.ncard : ℝ) ≤
        C * X ^ ((finrank ℚ K : ℝ)⁻¹) := by
  classical
  set d := finrank ℚ K
  have hd : d ≠ 0 := finrank_pos.ne'
  obtain ⟨c, hc, hcq⟩ := exists_height_pow_finrank_le K
  set H := height (𝓞 K) a
  have hH : 1 ≤ H := height_pos a
  refine ⟨2 * c * H + 1, by positivity, fun X hX ↦ ?_⟩
  set Y := X ^ ((d : ℝ)⁻¹)
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by positivity)
  -- A rational class `q` with `a + q_K` of height at most `X` has height at most `c H Y`, since
  -- `H(q) ^ d ≤ c ^ d H(q_K) ≤ c ^ d H(a + q_K) H(a) ≤ (c H Y) ^ d`.
  have key (q : SquareClassGroup ℚ)
      (hq : (height (𝓞 K) (a + (algebraMap ℚ K).squareClassMap q) : ℝ) ≤ X) :
      height (𝓞 ℚ) q ≤ ⌊(c * H * Y : ℝ)⌋₊ := by
    -- `(a + q_K) + a = q_K` since `a + a = 0`; `zero_add` closes it by unification, as the
    -- quotient's zero and addition do not match its pattern for `rw`.
    have hq' : a + (algebraMap ℚ K).squareClassMap q + a = (algebraMap ℚ K).squareClassMap q := by
      rw [add_right_comm, ZModModule.add_self]
      exact zero_add ((algebraMap ℚ K).squareClassMap q)
    have h2 := height_add_le (R := 𝓞 K) (a + (algebraMap ℚ K).squareClassMap q) a
    rw [hq'] at h2
    have h3 : (height (𝓞 ℚ) q : ℝ) ^ d ≤
        (c : ℝ) ^ d * ((height (𝓞 K) (a + (algebraMap ℚ K).squareClassMap q) : ℕ) * H) := by
      exact_mod_cast (hcq q).trans (Nat.mul_le_mul_left _ h2)
    refine Nat.le_floor ((pow_le_pow_iff_left₀ (by positivity) (by positivity) hd).mp ?_)
    calc (height (𝓞 ℚ) q : ℝ) ^ d ≤ (c : ℝ) ^ d * (X * H) := h3.trans (by gcongr)
      _ ≤ (c : ℝ) ^ d * (H ^ d * Y ^ d) := by
          rw [Real.rpow_inv_natCast_pow (by positivity) hd, mul_comm (X : ℝ)]
          gcongr
          exact_mod_cast Nat.le_self_pow hd H
      _ = (c * H * Y) ^ d := by ring
  -- So the classes counted are images of rational classes of height at most `⌊c H Y⌋`.
  set M := ⌊(c * H * Y : ℝ)⌋₊
  have hfin : {q : SquareClassGroup ℚ | height (𝓞 ℚ) q ≤ M}.Finite := Northcott.finite_le M
  have hsub : {t : SquareClassGroup K | (∃ q : SquareClassGroup ℚ,
      t = a + (algebraMap ℚ K).squareClassMap q) ∧ (height (𝓞 K) t : ℝ) ≤ X} ⊆
      (fun q ↦ a + (algebraMap ℚ K).squareClassMap q) '' {q | height (𝓞 ℚ) q ≤ M} := by
    rintro t ⟨⟨q, rfl⟩, ht⟩
    exact ⟨q, key q ht, rfl⟩
  have hM : (M : ℝ) ≤ c * H * Y := Nat.floor_le (by positivity)
  calc (_ : ℝ) ≤ (((fun q ↦ a + (algebraMap ℚ K).squareClassMap q) ''
          {q | height (𝓞 ℚ) q ≤ M}).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ ({q : SquareClassGroup ℚ | height (𝓞 ℚ) q ≤ M}.ncard : ℝ) := by
        exact_mod_cast Set.ncard_image_le hfin
    _ ≤ 2 * M + 1 := by exact_mod_cast ncard_setOf_height_le_rat_le M
    _ ≤ 2 * (c * H * Y) + 1 * Y := by gcongr; linarith
    _ = (2 * c * H + 1) * Y := by ring

end TauCeti.SquareClassGroup
