/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DrinfeldModules.CarlitzProduct
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.Data.Fintype.BigOperators
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.Finite.PowerSums
import TauCeti.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Depth-one power sums over monic polynomials

Let `F` have `q` elements. In `F(θ)`, write `S_d(k)` for the sum of the inverse `k`-th powers
of the monic polynomials of degree `d`. For `1 ≤ k ≤ q`, Carlitz's identity gives
`S_d(k) = ℓ_d⁻ᵏ`. This identifies the factors of Thakur's multiple zeta sums with those of
Carlitz multiple polylogarithms whenever every index entry is at most `q`.

For all positive exponents, `powerSum_ne_zero` follows by detecting a pole at an
irreducible polynomial of degree `d` when `d > 0`. At infinity, `inftyValuation_powerSum_le`
bounds the size of the sum by `q^(-kd)`. In the small-exponent range,
`powerSum_eq_inv_carlitzDenominator_pow` gives Carlitz's identity and
`intDegree_powerSum_of_le_card` computes the exact degree.

We sum out one coefficient at a time, beginning with the constant term. The normalized
Carlitz polynomials `E_i` are linear over `F`, kill powers of `θ` below `i` and take `θ ^ i` to
one. After the first `i` sums, the new denominator at `z` is `ℓ_i E_i(z)`. The next
coefficient therefore translates `E_i(z)` by the elements of `F`, and the reciprocal sum
on this translate has denominator `ℓ_(i+1) E_(i+1)(z)`.

## References

* B.-H. Im, H. Kim, K. N. Le, T. Ngo Dac and L. H. Pham, *Zagier–Hoffman's conjectures
  in positive characteristic*, arXiv:2205.07165v2, Lemma 1.2.
* D. S. Thakur, *Power sums with applications to multizeta and zeta zero distribution for
  `F_q[t]`*, Finite Fields and Their Applications 15 (2009), Theorem 4 and its proof.
-/

public section

noncomputable section

namespace TauCeti.DrinfeldModules

open _root_.Polynomial Finset
open TauCeti.Polynomial

variable (F : Type*) [Field F]

section PowerSum

variable [Finite F]

/-- The depth-one power sum `S_d(k)` of the inverse `k`-th powers of all monic polynomials
of degree `d` in `F[θ]`, computed in the rational function field. -/
def powerSum (d k : ℕ) : RatFunc F :=
  ∑ a ∈ monicsOfDegree F d, (algebraMap F[X] (RatFunc F) a)⁻¹ ^ k

theorem powerSum_def (d k : ℕ) :
    powerSum F d k = ∑ a ∈ monicsOfDegree F d, (algebraMap F[X] (RatFunc F) a)⁻¹ ^ k :=
  (rfl)

/-- The equivalent sum over the `d` free lower coefficients of a monic polynomial. -/
theorem powerSum_eq_finsum (d k : ℕ) :
    powerSum F d k = ∑ᶠ a : Fin d → F,
      (RatFunc.X ^ d + ∑ j : Fin d, RatFunc.C (a j) * RatFunc.X ^ (j : ℕ))⁻¹ ^ k := by
  let _ := Fintype.ofFinite F
  rw [powerSum_def, sum_monicsOfDegree, finsum_eq_sum_of_fintype]
  simp only [monicOfCoeff_eq_X_pow_add, coe_degreeLTEquiv_symm_apply,
    ← C_mul_X_pow_eq_monomial, map_add, map_sum, map_mul, map_pow, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X]

@[simp]
theorem powerSum_zero_left (k : ℕ) : powerSum F 0 k = 1 := by
  let _ := Fintype.ofFinite F
  simp [powerSum, sum_monicsOfDegree]

@[simp]
theorem powerSum_zero_right (d : ℕ) : powerSum F d 0 = if d = 0 then 1 else 0 := by
  let _ := Fintype.ofFinite F
  have h : (Fintype.card F : RatFunc F) = 0 := by
    rw [← map_natCast (algebraMap F (RatFunc F)), Nat.cast_card_eq_zero, map_zero]
  simp [powerSum_def, card_monicsOfDegree, Nat.card_eq_fintype_card, h, zero_pow_eq]

open IsDedekindDomain.HeightOneSpectrum in
/-- At each irreducible of degree `d`, the sum `S_d(k)` has a pole of order `k`
for every positive `k`. Only the summand indexed by its monic associate has a pole. -/
theorem valuation_powerSum_of_irreducible {p : F[X]} (hirr : Irreducible p)
    {k : ℕ} (hk : 0 < k) :
    (ofIrreducible hirr).valuation (RatFunc F) (powerSum F p.natDegree k) =
      WithZero.exp (k : ℤ) := by
  classical
  have hp := monic_normalize hirr.ne_zero
  have hspan : (ofIrreducible hirr).asIdeal = Ideal.span {normalize p} := by
    rw [ofIrreducible_asIdeal, Ideal.span_singleton_eq_span_singleton]
    exact (normalize_associated p).symm
  have hval : (ofIrreducible hirr).valuation (RatFunc F)
      ((algebraMap F[X] (RatFunc F) (normalize p))⁻¹ ^ k) = WithZero.exp (k : ℤ) := by
    rw [map_pow, map_inv₀, valuation_of_algebraMap, intValuation_singleton _ hp.ne_zero hspan,
      ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_one]
  rw [powerSum_def]
  refine Eq.trans (Valuation.map_sum_eq_of_lt _
    (mem_monicsOfDegree.mpr ⟨hp, natDegree_normalize⟩) ?_) hval
  intro a ha
  obtain ⟨ha, hne⟩ := mem_sdiff.mp ha
  obtain ⟨hm, hd⟩ := mem_monicsOfDegree.mp ha
  have hunit : a ∉ (ofIrreducible hirr).asIdeal := by
    rw [hspan, Ideal.mem_span_singleton]
    rw [← natDegree_normalize (p := p)] at hd
    exact fun h ↦ hne (mem_singleton.mpr (eq_of_monic_of_dvd_of_natDegree_le hp hm h hd.le))
  rw [hval, map_pow, map_inv₀, (valuation_eq_one_iff_notMem _).mpr hunit, inv_one, one_pow,
    WithZero.one_lt_exp_iff]
  exact_mod_cast hk

/-- Depth-one power sums are nonzero for every positive exponent, with no bound by `q`. -/
theorem powerSum_ne_zero (d : ℕ) {k : ℕ} (hk : 0 < k) : powerSum F d k ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  obtain ⟨p, _, hirr, rfl⟩ := exists_monic_irreducible_natDegree_eq F d hd
  intro h
  have hv := valuation_powerSum_of_irreducible F hirr hk
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

/-- The bound at infinity `|S_d(k)| ≤ q^(-kd)`, in the native multiplicative valuation.
This suffices for convergence of the zeta series even at exponent one. -/
theorem inftyValuation_powerSum_le [DecidableEq (RatFunc F)] (d k : ℕ) :
    RatFunc.inftyValuation F (powerSum F d k) ≤ WithZero.exp (-(k * (d : ℤ))) := by
  rw [powerSum_def]
  refine Valuation.map_sum_le _ fun a ha ↦ ?_
  obtain ⟨hm, hd⟩ := mem_monicsOfDegree.mp ha
  rw [map_pow, map_inv₀, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial F hm.ne_zero, hd, ← WithZero.exp_neg,
    ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg]

end PowerSum

section Elimination

variable [Fintype F]

local notation "q" => Fintype.card F
local notation "θ" => (RatFunc.X : RatFunc F)
local notation "ℓ" d:max => algebraMap F[X] (RatFunc F) (carlitzDenominator F d)

/-- The normalized additive Carlitz polynomials as linear maps, used to eliminate the
lower coefficients of a monic polynomial. -/
private def normalizedCarlitz : ℕ → RatFunc F →ₗ[F] RatFunc F
  | 0 => LinearMap.id
  | i + 1 => (θ ^ q ^ (i + 1) - θ)⁻¹ •
      (((_root_.FiniteField.frobeniusAlgHom F (RatFunc F)).toLinearMap - LinearMap.id).comp
        (normalizedCarlitz i))

local notation "E" => normalizedCarlitz F

private theorem normalizedCarlitz_zero (z : RatFunc F) : E 0 z = z := by
  simp [normalizedCarlitz]

private theorem normalizedCarlitz_succ (i : ℕ) (z : RatFunc F) :
    E (i + 1) z = (E i z ^ q - E i z) / (θ ^ q ^ (i + 1) - θ) := by
  simp [normalizedCarlitz, div_eq_inv_mul]

private theorem normalizedCarlitz_mul_bracket (i : ℕ) (z : RatFunc F) :
    E (i + 1) z * (θ ^ q ^ (i + 1) - θ) = E i z ^ q - E i z := by
  rw [normalizedCarlitz_succ, div_mul_cancel₀ _ (RatFunc.X_pow_sub_X_ne_zero
    (Nat.one_lt_pow (Nat.succ_ne_zero i) Fintype.one_lt_card))]

/-- Moving the variable through the normalized polynomial lowers the index by one. -/
private theorem normalizedCarlitz_X_mul (i : ℕ) (z : RatFunc F) :
    E (i + 1) (θ * z) = θ ^ q ^ (i + 1) * E (i + 1) z + E i z := by
  have hne (j : ℕ) : θ ^ q ^ (j + 1) - θ ≠ 0 :=
    RatFunc.X_pow_sub_X_ne_zero (Nat.one_lt_pow (Nat.succ_ne_zero j) Fintype.one_lt_card)
  induction i with
  | zero =>
    apply mul_right_cancel₀ (hne _)
    rw [normalizedCarlitz_mul_bracket, add_mul, mul_assoc, normalizedCarlitz_mul_bracket,
      normalizedCarlitz_zero, normalizedCarlitz_zero, mul_pow, pow_one]
    ring
  | succ i ih =>
    have hadd (a b : RatFunc F) : (a + b) ^ q = a ^ q + b ^ q := by
      simpa only [_root_.FiniteField.coe_frobeniusAlgHom] using
        map_add (_root_.FiniteField.frobeniusAlgHom F (RatFunc F)) a b
    apply mul_right_cancel₀ (hne _)
    rw [normalizedCarlitz_mul_bracket, add_mul, mul_assoc, normalizedCarlitz_mul_bracket,
      ih, hadd, mul_pow, ← pow_mul, ← pow_succ]
    linear_combination -(normalizedCarlitz_mul_bracket F i z)

private theorem normalizedCarlitz_X_pow (i : ℕ) : E i (θ ^ i) = 1 := by
  induction i with
  | zero => simp [normalizedCarlitz_zero]
  | succ i ih =>
    have h : E (i + 1) (θ ^ i) = 0 := by simp [normalizedCarlitz_succ, ih]
    rw [pow_succ', normalizedCarlitz_X_mul, h, ih, mul_zero, zero_add]

/-- The last coefficient sum introduces exactly the next signed Carlitz factor. -/
private theorem sum_normalizedCarlitz_inv_pow {k : ℕ} (hk : 0 < k) (hle : k ≤ q)
    (i : ℕ) (z : RatFunc F) (hz : E (i + 1) z ≠ 0) :
    ∑ c : F, (ℓ i * E i (c • θ ^ i + z))⁻¹ ^ k = (ℓ (i + 1) * E (i + 1) z)⁻¹ ^ k := by
  have hfactor : ℓ (i + 1) * E (i + 1) z = ℓ i * (E i z - E i z ^ q) := by
    simp only [carlitzDenominator_succ, map_mul, map_sub, map_pow, RatFunc.algebraMap_X,
      Nat.card_eq_fintype_card]
    linear_combination -(ℓ i) * normalizedCarlitz_mul_bracket F i z
  have hne : E i z - E i z ^ q ≠ 0 := by
    rw [← neg_sub, ← normalizedCarlitz_mul_bracket]
    exact neg_ne_zero.mpr (mul_ne_zero hz (RatFunc.X_pow_sub_X_ne_zero
      (Nat.one_lt_pow (Nat.succ_ne_zero i) Fintype.one_lt_card)))
  simp only [map_add, map_smul, normalizedCarlitz_X_pow, ← Algebra.algebraMap_eq_smul_one,
    hfactor, mul_inv, mul_pow, ← mul_sum,
    FiniteField.sum_algebraMap_add_inv_pow_of_le_card hne hk hle]

/-- Sum over the additive translate by polynomials of degree strictly below `d`.
The condition on `z` prevents poles at every intermediate sum. -/
private theorem sum_inv_pow_add_lower {k : ℕ} (hk : 0 < k) (hle : k ≤ q)
    (d : ℕ) (z : RatFunc F) (hz : E d z ≠ 0) :
    ∑ a : Fin d → F, ((∑ j : Fin d, a j • θ ^ (j : ℕ)) + z)⁻¹ ^ k =
      (ℓ d * E d z)⁻¹ ^ k := by
  induction d generalizing z with
  | zero => simp [normalizedCarlitz_zero]
  | succ d ih =>
    have hne (c : F) : E d (c • θ ^ d + z) ≠ 0 := by
      intro h
      have he : E (d + 1) (c • θ ^ d + z) = 0 := by
        rw [normalizedCarlitz_succ, h, zero_pow Fintype.card_pos.ne', sub_zero, zero_div]
      have hzero : E (d + 1) (θ ^ d) = 0 := by
        simp [normalizedCarlitz_succ, normalizedCarlitz_X_pow]
      exact hz (by simpa only [map_add, map_smul, hzero, smul_zero, zero_add] using he)
    rw [Fintype.sum_fin_snoc, sum_comm, ← sum_normalizedCarlitz_inv_pow F hk hle d z hz]
    refine sum_congr rfl fun c _ ↦ ?_
    simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.val_castSucc, Fin.val_last, add_assoc] using ih _ (hne c)

end Elimination

variable [Finite F]

/-- **Carlitz's identity** for all exponents from one through the field cardinality.
The denominator `ℓ_d` uses the factors `θ - θ ^ (q ^ i)`. -/
theorem powerSum_eq_inv_carlitzDenominator_pow (d : ℕ) {k : ℕ} (hk : 0 < k)
    (hle : k ≤ Nat.card F) :
    powerSum F d k = (algebraMap F[X] (RatFunc F) (carlitzDenominator F d))⁻¹ ^ k := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hle
  have h := sum_inv_pow_add_lower F hk hle d (RatFunc.X ^ d)
    (by rw [normalizedCarlitz_X_pow]; exact one_ne_zero)
  rw [normalizedCarlitz_X_pow, mul_one] at h
  rw [powerSum_eq_finsum, finsum_eq_sum_of_fintype, ← h]
  simp only [RatFunc.smul_eq_C_mul, add_comm]

/-- The exact degree of the depth-one power sum in Carlitz's range. At `k = 0` this uses
Mathlib's convention `RatFunc.intDegree 0 = 0`. -/
theorem intDegree_powerSum_of_le_card (d : ℕ) {k : ℕ} (hle : k ≤ Nat.card F) :
    (powerSum F d k).intDegree =
      -((k : ℤ) * (Nat.card F * (Nat.card F ^ d - 1) / (Nat.card F - 1) : ℕ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [apply_ite RatFunc.intDegree]
  rw [powerSum_eq_inv_carlitzDenominator_pow F d hk hle, inv_pow, ← map_pow,
    RatFunc.intDegree_inv, RatFunc.intDegree_polynomial, natDegree_pow,
    natDegree_carlitzDenominator, Nat.cast_mul]

end TauCeti.DrinfeldModules
