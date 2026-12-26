/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.FieldTheory.RatFunc.Valuation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hankel-rank arcs and Padé approximation at infinity

In the geometric circle method over `K(T)` of Browning and Sawin, a frequency is a truncated
Laurent tail `α = ∑_{r=1}^{L} b_r T^(-r)` with coefficient vector `b ∈ K^L`. For `m ≤ L` the
rectangular Hankel matrix `H_m(b) = (b_(i+j-1))`, with `L - m` rows and `m + 1` columns, measures
how well `α` is approximated by rational functions with denominator of degree at most `m`. The
*Hankel-rank arc* `A_m` is the set of `b` for which `H_m(b)` has rank at most `m`; these are the
major arcs of the method, stratified by `m`.

The main result identifies `A_m` with the frequencies that admit a Padé approximant: `b ∈ A_m`
exactly when there are a monic `h₂` of degree `m' ≤ m` and an `h₁` of degree `< m'` such that
`α - h₁ / h₂` has valuation at infinity at most `-L - 1 + m - m'`, that is
`α = h₁ / h₂ + O(T^(-L-1+m-m'))`. A nonzero kernel vector of `H_m(b)` is the coefficient vector of a
denominator, and the vanishing of `H_m(b)` on it says that the coefficients of `T^(-1), …,
T^(-(L-m))` in `h₂ α` vanish. Valuations are those of `RatFunc.inftyValuation`, so that `T` has
valuation `exp 1`.

On the stratum `A_m ∖ A_(m-1)` the approximants are reduced: `h₁` and `h₂` are coprime, and when
`m' < m` the error has valuation exactly `-L - 1 + m - m'`. When moreover `2 m ≤ L` the approximant
is unique: for two approximants `h₁ / h₂` and `g₁ / g₂`, clearing denominators in their errors
shows that `T^L (h₁ g₂ - g₁ h₂)` has degree `< 2 m ≤ L`, so the cross numerator `h₁ g₂ - g₁ h₂`
vanishes, and then coprimality and monicity identify the pairs. This makes the approximant a
well-defined function on each stratum, the input for charting the major arcs by pairs of
polynomials.

The zero-based conventions are: `b : Fin L → K` with `b r` the coefficient of `T^(-(r+1))`, and
`frequencyHankelMatrix L m b` has entry `b (i + j)` in row `i` and column `j`. Stages `m ≥ L` are
covered too: their matrix has no rows, and the arc is everything.

## Main definitions

* `TauCeti.frequencyHankelMatrix L m b`: the `(L - m) × (m + 1)` Hankel matrix `H_m(b)`.
* `TauCeti.hankelArc K L m`: the vectors `b` with `rank H_m(b) ≤ m`.
* `TauCeti.frequencyRatFunc b`: the frequency `∑_{r<L} b_r T^(-(r+1))` as a rational function.
* `TauCeti.frequencyNumerator b`: the numerator `T^L α` of the frequency, a polynomial.
* `TauCeti.IsFrequencyPadeApproximant m b h₁ h₂`: `h₂` is monic of degree `m' ≤ m`,
  `deg h₁ < m'`, and `α - h₁ / h₂ = O(T^(-L-1+m-m'))`.

## Main results

* `TauCeti.mem_hankelArc_iff_exists_mulVec_eq_zero`: `b ∈ A_m` iff `H_m(b)` has a nonzero kernel
  vector.
* `TauCeti.mem_hankelArc_iff_exists_isFrequencyPadeApproximant`: `b ∈ A_m` iff `α` has a Padé
  approximant of level `m`.
* `TauCeti.mem_hankelArc_iff_exists_monic`, `TauCeti.isFrequencyPadeApproximant_iff_degree_lt`:
  the polynomial forms of arc membership and of a Padé approximant, in terms of the numerator
  `T^L α`.
* `TauCeti.IsFrequencyPadeApproximant.isCoprime`,
  `TauCeti.IsFrequencyPadeApproximant.inftyValuation_eq`: on `A_m ∖ A_(m-1)` an approximant is
  reduced, and its error is exact when `m' < m`.
* `TauCeti.IsFrequencyPadeApproximant.unique`,
  `TauCeti.existsUnique_isFrequencyPadeApproximant`: for `2 m ≤ L` the approximant on
  `A_m ∖ A_(m-1)` exists and is unique.
* `TauCeti.hankelArc_mono`: the arcs are nested, `A_m ⊆ A_(m+1)`.
* `TauCeti.hankelArc_zero`: `A_0` is the zero vector.
* `TauCeti.hankelArc_eq_univ_iff`: `A_m` is everything exactly when `L ≤ 2 m`;
  `TauCeti.pi_single_notMem_hankelArc` is the witness for `2 m < L`.
* `TauCeti.comp_mem_hankelArc_iff`: membership is unchanged by a field homomorphism.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. (2) 191
  (2020), 893–948, §2, Definition 2.3 and Lemma 2.4 with its proof.
-/

public section

open Polynomial Matrix

namespace TauCeti

section Matrix

variable {K : Type*}

/-- The rectangular Hankel matrix `H_m(b) = (b_(i+j-1))` of a frequency vector `b`, with `L - m`
rows and `m + 1` columns. In zero-based indexing its entry in row `i` and column `j` is
`b (i + j)`. For `m ≥ L` it has no rows. -/
def frequencyHankelMatrix (L m : ℕ) (b : Fin L → K) : Matrix (Fin (L - m)) (Fin (m + 1)) K :=
  Matrix.of fun i j => b ⟨i + j, by omega⟩

@[simp]
theorem frequencyHankelMatrix_apply (L m : ℕ) (b : Fin L → K) (i : Fin (L - m))
    (j : Fin (m + 1)) : frequencyHankelMatrix L m b i j = b ⟨i + j, by omega⟩ :=
  (rfl)

@[simp]
theorem frequencyHankelMatrix_map {K' : Type*} (L m : ℕ) (b : Fin L → K) (f : K → K') :
    (frequencyHankelMatrix L m b).map f = frequencyHankelMatrix L m (f ∘ b) :=
  (rfl)

end Matrix

section Arc

variable (K : Type*) [Field K]

/-- The Hankel-rank arc `A_m`: the frequency vectors `b ∈ K^L` whose Hankel matrix `H_m(b)` has
rank at most `m`. These are the `K`-points of the major arc of Browning–Sawin of level `m`. -/
def hankelArc (L m : ℕ) : Set (Fin L → K) :=
  {b | (frequencyHankelMatrix L m b).rank ≤ m}

variable {K} {L m : ℕ} {b : Fin L → K}

theorem mem_hankelArc_iff : b ∈ hankelArc K L m ↔ (frequencyHankelMatrix L m b).rank ≤ m :=
  Iff.rfl

/-- A frequency vector lies in `A_m` exactly when its Hankel matrix `H_m(b)` has a nonzero
kernel vector. -/
theorem mem_hankelArc_iff_exists_mulVec_eq_zero :
    b ∈ hankelArc K L m ↔ ∃ c ≠ 0, frequencyHankelMatrix L m b *ᵥ c = 0 := by
  have h := (frequencyHankelMatrix L m b).rank_lt_card_iff_exists_mulVec_eq_zero
  rwa [Fintype.card_fin, Nat.lt_add_one_iff] at h

/-! ### The numerator of the frequency and coefficients of `h * α` -/

/-- The numerator `T^L α = ∑_{r<L} b_r T^(L-1-r)` of the frequency `α` of `b`. -/
noncomputable def frequencyNumerator (b : Fin L → K) : K[X] :=
  ∑ r : Fin L, monomial (L - 1 - r) (b r)

/-- The numerator `T^L α` is the polynomial whose coefficient vector is `b` reversed. -/
private theorem frequencyNumerator_eq_ofFn [DecidableEq K] (b : Fin L → K) :
    frequencyNumerator b = ofFn L (b ∘ Fin.rev) := by
  rw [ofFn_eq_sum_monomial, frequencyNumerator, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.val_rev]
  rw [show L - 1 - (L - ((r : ℕ) + 1)) = r by omega]

/-- The coefficient of `T^(L-1-r)` in the numerator `T^L α` is `b r`. -/
@[simp]
theorem coeff_frequencyNumerator (b : Fin L → K) (r : Fin L) :
    (frequencyNumerator b).coeff (L - 1 - r) = b r := by
  classical
  rw [frequencyNumerator_eq_ofFn, ofFn_coeff_eq_val_of_lt _ (by omega), Function.comp_apply]
  exact congrArg b (Fin.ext (by simp only [Fin.val_rev]; omega))

/-- The numerator `T^L α` has degree `< L`. -/
theorem degree_frequencyNumerator_lt (b : Fin L → K) :
    (frequencyNumerator b).degree < L := by
  classical
  exact frequencyNumerator_eq_ofFn b ▸ ofFn_degree_lt _

/-- A polynomial of degree `< L` is the numerator `T^L α` of the frequency vector formed by its
coefficients: the vector whose entry `r` is its coefficient of `T^(L-1-r)`. -/
theorem frequencyNumerator_eq_of_degree_lt {p : K[X]} (hp : p.degree < L) :
    frequencyNumerator (fun r : Fin L => p.coeff (L - 1 - r)) = p := by
  ext n
  rcases lt_or_ge n L with hn | hn
  · have h := coeff_frequencyNumerator (fun r : Fin L => p.coeff (L - 1 - r)) ⟨L - 1 - n, by omega⟩
    simp only [show L - 1 - (L - 1 - n) = n by omega] at h
    exact h
  · rw [coeff_eq_zero_of_degree_lt ((degree_frequencyNumerator_lt _).trans_le
      (by exact_mod_cast hn)), coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hn))]

/-- The entries of `H_m(b) c` are the coefficients of `T^(L-1-i)` in `p_c · T^L α`, where
`p_c = ∑_j c_j T^j`. -/
theorem frequencyHankelMatrix_mulVec_apply [DecidableEq K] (b : Fin L → K) (c : Fin (m + 1) → K)
    (i : Fin (L - m)) :
    (frequencyHankelMatrix L m b *ᵥ c) i =
      (ofFn (m + 1) c * frequencyNumerator b).coeff (L - 1 - i) := by
  simp only [ofFn_eq_sum_monomial, Matrix.mulVec, dotProduct, frequencyHankelMatrix_apply,
    frequencyNumerator, Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial, finsetSum_coeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.symm ((Finset.sum_eq_single (M := K) (⟨i + j, by omega⟩ : Fin L) (fun r _ hr => ?_)
    (by simp)).trans ?_)
  · refine coeff_monomial_of_ne _ fun h => hr (Fin.ext ?_)
    simp only
    omega
  · rw [coeff_monomial_apply, ite_eq_left (by simp only; omega), mul_comm]

/-- The leading columns `0, …, m - 1` of `H_m(b)`, with the rows reindexed by `r`, applied to `c`
give the coefficients of `p_c · T^L α`, where `p_c = ∑_j c_j T^j`. -/
theorem frequencyHankelMatrix_submatrix_castSucc_mulVec_apply [DecidableEq K] (b : Fin L → K)
    {n : ℕ} (r : Fin n → Fin (L - m)) (c : Fin m → K) (i : Fin n) :
    ((frequencyHankelMatrix L m b).submatrix r Fin.castSucc *ᵥ c) i =
      (ofFn m c * frequencyNumerator b).coeff (L - 1 - r i) := by
  -- Extend `c` by a zero entry in the last column.
  set c' : Fin (m + 1) → K := toFn (m + 1) (ofFn m c)
  have hc' : ofFn (m + 1) c' = ofFn m c := ofFn_comp_toFn_eq_id_of_natDegree_lt
    (Nat.lt_succ_of_le (natDegree_le_of_degree_le (ofFn_degree_lt c).le))
  rw [← hc', ← frequencyHankelMatrix_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.sum_univ_castSucc]
  simp [c', toFn, ofFn_coeff_eq_val_of_lt, ofFn_coeff_eq_zero_of_ge]

/-- The polynomial form of membership in `A_m`: there is a monic `h` of degree at most `m` such
that the coefficients of `T^m, …, T^(L-1)` in `h · T^L α` vanish. -/
theorem mem_hankelArc_iff_exists_monic :
    b ∈ hankelArc K L m ↔ ∃ h : K[X], h.Monic ∧ h.natDegree ≤ m ∧
      ∀ t, m ≤ t → t < L → (h * frequencyNumerator b).coeff t = 0 := by
  classical
  rw [mem_hankelArc_iff_exists_mulVec_eq_zero]
  constructor
  · rintro ⟨c, hc, hker⟩
    set p : K[X] := ofFn (m + 1) c with hp_def
    have hp : p ≠ 0 := (map_ne_zero_iff _ (injective_ofFn _)).mpr hc
    have hpdeg : p.natDegree ≤ m := Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) c)
    refine ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp,
      (natDegree_mul_leadingCoeff_inv p hp).trans_le hpdeg, fun t hmt htL => ?_⟩
    have h := congrFun hker ⟨L - 1 - t, by omega⟩
    rw [frequencyHankelMatrix_mulVec_apply, Pi.zero_apply, show L - 1 - (L - 1 - t) = t by omega,
      ← hp_def] at h
    rw [mul_right_comm, coeff_mul_C, h, zero_mul]
  · rintro ⟨h, hmon, hdeg, hcoeff⟩
    refine ⟨toFn (m + 1) h, fun hc => ?_, funext fun i => ?_⟩
    · have := congrFun hc ⟨h.natDegree, by omega⟩
      simp [toFn, hmon.coeff_natDegree] at this
    · rw [frequencyHankelMatrix_mulVec_apply, ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega),
        Pi.zero_apply]
      exact hcoeff _ (by omega) (by omega)

/-! ### Nesting and the extreme stages -/

variable (L) in
/-- The Hankel-rank arcs are nested: `A_m ⊆ A_(m+1)`, and more generally `A_m ⊆ A_m'` for
`m ≤ m'`. -/
theorem hankelArc_mono : Monotone (hankelArc K L) := by
  refine monotone_nat_of_le_succ fun m b hb => ?_
  obtain ⟨h, hmon, hdeg, hcoeff⟩ := mem_hankelArc_iff_exists_monic.mp hb
  exact mem_hankelArc_iff_exists_monic.mpr
    ⟨h, hmon, hdeg.trans m.le_succ, fun t ht htL => hcoeff t (by omega) htL⟩

variable (L) in
/-- The arc `A_0` consists of the zero frequency vector alone. -/
@[simp]
theorem hankelArc_zero : hankelArc K L 0 = {0} := by
  ext b
  rw [mem_hankelArc_iff_exists_mulVec_eq_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, hker⟩
    have hc0 : c 0 ≠ 0 := fun h => hc (funext fun j => by rw [Fin.fin_one_eq_zero j, h]; rfl)
    funext r
    have h := congrFun hker ⟨r, by omega⟩
    simpa [Matrix.mulVec, dotProduct, hc0] using h
  · rintro rfl
    exact ⟨1, one_ne_zero, funext fun i => by simp [Matrix.mulVec, dotProduct]⟩

/-- Below the threshold `L ≤ 2 m` the arc `A_m` is proper: the frequency vector with a single
`1` in position `m`, the frequency `T^(-(m+1))`, has `H_m` of full rank `m + 1`. -/
theorem pi_single_notMem_hankelArc (hmL : 2 * m < L) :
    Pi.single (⟨m, by omega⟩ : Fin L) (1 : K) ∉ hankelArc K L m := by
  rw [mem_hankelArc_iff_exists_mulVec_eq_zero]
  rintro ⟨c, hc, hker⟩
  refine hc (funext fun j => ?_)
  have h := congrFun hker ⟨m - j, by omega⟩
  simp only [Matrix.mulVec, dotProduct, frequencyHankelMatrix_apply, Pi.zero_apply,
    Pi.single_apply, Fin.ext_iff, ite_mul, one_mul, zero_mul] at h
  rw [Finset.sum_eq_single j (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by omega)))
    (by simp), ite_eq_left (by omega)] at h
  exact h

/-- **Automatic-full range.** The arc `A_m` is all of `K^L` exactly when `L ≤ 2 m`, that is when
`m ≥ ⌈L / 2⌉`. -/
theorem hankelArc_eq_univ_iff : hankelArc K L m = Set.univ ↔ L ≤ 2 * m := by
  refine ⟨fun h => ?_, fun h => Set.eq_univ_of_forall fun b => ?_⟩
  · by_contra hlt
    exact pi_single_notMem_hankelArc (K := K) (not_le.mp hlt) (h ▸ Set.mem_univ _)
  · refine mem_hankelArc_iff.mpr ((frequencyHankelMatrix L m b).rank_le_card_height.trans ?_)
    simp only [Fintype.card_fin]
    omega

/-- Membership in a Hankel-rank arc is unchanged by a field homomorphism applied to the
frequency vector; in particular it is unchanged by field extension. -/
@[simp]
theorem comp_mem_hankelArc_iff (b : Fin L → K) {K' : Type*} [Field K'] (φ : K →+* K') :
    φ ∘ b ∈ hankelArc K' L m ↔ b ∈ hankelArc K L m := by
  rw [mem_hankelArc_iff, mem_hankelArc_iff, ← frequencyHankelMatrix_map, Matrix.rank_map]

/-! ### Padé approximation -/

/-- The frequency `α = ∑_{r<L} b_r T^(-(r+1))` of a coefficient vector `b ∈ K^L`, as a rational
function. -/
noncomputable def frequencyRatFunc (b : Fin L → K) : RatFunc K :=
  ∑ r : Fin L, RatFunc.C (b r) / RatFunc.X ^ ((r : ℕ) + 1)

/-- A *Padé approximant of level `m`* of the frequency `α` of `b`: a pair `(h₁, h₂)` with `h₂`
monic of degree `m' ≤ m`, `deg h₁ < m'`, and `α - h₁ / h₂ = O(T^(-L-1+m-m'))` at infinity. For
`m' = 0` the numerator is `0`. -/
structure IsFrequencyPadeApproximant [DecidableEq (RatFunc K)] (m : ℕ) (b : Fin L → K)
    (h₁ h₂ : K[X]) : Prop where
  /-- The denominator is monic. -/
  monic : h₂.Monic
  /-- The denominator has degree `m' ≤ m`. -/
  natDegree_le : h₂.natDegree ≤ m
  /-- The numerator has degree `< m'`. -/
  degree_lt : h₁.degree < h₂.natDegree
  /-- The error `α - h₁ / h₂` is `O(T^(-L-1+m-m'))` at infinity. -/
  inftyValuation_le : RatFunc.inftyValuation K (frequencyRatFunc b -
      algebraMap K[X] (RatFunc K) h₁ / algebraMap K[X] (RatFunc K) h₂) ≤
    WithZero.exp ((m : ℤ) - h₂.natDegree - L - 1)

/-- The frequency is its numerator divided by `T^L`: `α = (T^L α) / T^L`. -/
theorem frequencyRatFunc_eq_div (b : Fin L → K) :
    frequencyRatFunc b =
      algebraMap K[X] (RatFunc K) (frequencyNumerator b) / algebraMap K[X] (RatFunc K) (X ^ L) := by
  simp only [frequencyRatFunc, frequencyNumerator, ← C_mul_X_pow_eq_monomial, map_sum, map_mul,
    map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [div_eq_div_iff (pow_ne_zero _ RatFunc.X_ne_zero) (pow_ne_zero _ RatFunc.X_ne_zero),
    mul_assoc, ← pow_add, show L - 1 - r + (r + 1) = L by omega]

/-- Clearing the denominators `T^L` and `h₂` in the error `α - h₁ / h₂` of a Padé approximant. -/
private theorem inftyValuation_frequencyRatFunc_sub [DecidableEq (RatFunc K)] (b : Fin L → K)
    {h₁ h₂ : K[X]} (hmon : h₂.Monic) :
    RatFunc.inftyValuation K (frequencyRatFunc b -
        algebraMap K[X] (RatFunc K) h₁ / algebraMap K[X] (RatFunc K) h₂) =
      RatFunc.inftyValuation K
          (algebraMap K[X] (RatFunc K) (h₂ * frequencyNumerator b - X ^ L * h₁)) /
        WithZero.exp ((L : ℤ) + h₂.natDegree) := by
  have hX : algebraMap K[X] (RatFunc K) (X ^ L) ≠ 0 := by simp [RatFunc.X_ne_zero]
  have h₂0 : algebraMap K[X] (RatFunc K) h₂ ≠ 0 := by simpa using hmon.ne_zero
  rw [frequencyRatFunc_eq_div, div_sub_div _ _ hX h₂0, ← map_mul, ← map_mul, ← map_mul,
    ← map_sub, mul_comm (frequencyNumerator b), map_div₀]
  congr 1
  rw [RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial K ((monic_X_pow L).mul hmon).ne_zero,
    (monic_X_pow L).natDegree_mul hmon, natDegree_X_pow, Nat.cast_add]

private theorem inftyValuation_frequencyRatFunc_sub_le_iff [DecidableEq (RatFunc K)]
    (b : Fin L → K) {h₁ h₂ : K[X]} (hmon : h₂.Monic) :
    RatFunc.inftyValuation K (frequencyRatFunc b -
        algebraMap K[X] (RatFunc K) h₁ / algebraMap K[X] (RatFunc K) h₂) ≤
      WithZero.exp ((m : ℤ) - h₂.natDegree - L - 1) ↔
      (h₂ * frequencyNumerator b - X ^ L * h₁).degree < (m : WithBot ℕ) := by
  rw [inftyValuation_frequencyRatFunc_sub b hmon, div_le_iff₀ (by simp),
    ← WithZero.lt_mul_exp_iff_le (by simp), ← WithZero.exp_add, ← WithZero.exp_add,
    show (m : ℤ) - h₂.natDegree - L - 1 + (L + h₂.natDegree) + 1 = m by ring,
    RatFunc.inftyValuation_algebraMap_lt_exp_iff]

/-- The polynomial form of a Padé approximant: the error `h₂ · T^L α - T^L h₁` has degree
`< m`. -/
theorem isFrequencyPadeApproximant_iff_degree_lt [DecidableEq (RatFunc K)] {h₁ h₂ : K[X]} :
    IsFrequencyPadeApproximant m b h₁ h₂ ↔
      h₂.Monic ∧ h₂.natDegree ≤ m ∧ h₁.degree < h₂.natDegree ∧
      (h₂ * frequencyNumerator b - X ^ L * h₁).degree < (m : WithBot ℕ) :=
  ⟨fun h => ⟨h.monic, h.natDegree_le, h.degree_lt,
      (inftyValuation_frequencyRatFunc_sub_le_iff b h.monic).mp h.inftyValuation_le⟩,
    fun ⟨hmon, hdeg, h₁deg, hE⟩ =>
      ⟨hmon, hdeg, h₁deg, (inftyValuation_frequencyRatFunc_sub_le_iff b hmon).mpr hE⟩⟩

/-- **Hankel rank and Padé approximation.** A frequency vector `b` lies in the Hankel-rank arc
`A_m` exactly when its frequency `α` has a Padé approximant of level `m`: a monic `h₂` of degree
`m' ≤ m` and an `h₁` of degree `< m'` with `α - h₁ / h₂ = O(T^(-L-1+m-m'))`. -/
theorem mem_hankelArc_iff_exists_isFrequencyPadeApproximant [DecidableEq (RatFunc K)] :
    b ∈ hankelArc K L m ↔ ∃ h₁ h₂ : K[X], IsFrequencyPadeApproximant m b h₁ h₂ := by
  simp only [isFrequencyPadeApproximant_iff_degree_lt]
  rw [mem_hankelArc_iff_exists_monic]
  constructor
  · rintro ⟨h₂, hmon, hdeg, hcoeff⟩
    -- The numerator is the polynomial part of `h₂ α`, and the error is the remainder.
    set h₁ := (h₂ * frequencyNumerator b) /ₘ X ^ L
    have hrem :
        h₂ * frequencyNumerator b - X ^ L * h₁ = (h₂ * frequencyNumerator b) %ₘ X ^ L := by
      rw [modByMonic_eq_sub_mul_div]
    have hremdeg : ((h₂ * frequencyNumerator b) %ₘ X ^ L).degree < L := by
      simpa using degree_modByMonic_lt (h₂ * frequencyNumerator b) (monic_X_pow L)
    -- The coefficients of `h₂ · T^L α` vanish from `T^(m' + L)` on.
    have hhigh (s : ℕ) (hs : h₂.natDegree + L ≤ s) : (h₂ * frequencyNumerator b).coeff s = 0 := by
      rw [mul_comm]
      exact coeff_eq_zero_of_degree_lt ((degree_mul_lt_of_degree_lt_of_natDegree_le
        (degree_frequencyNumerator_lt b) le_rfl).trans_le (by exact_mod_cast (by omega)))
    refine ⟨h₁, h₂, hmon, hdeg, ?_, ?_⟩
    · refine degree_lt_iff_coeff_zero _ _ |>.mpr fun s hs => ?_
      have h := congrArg (·.coeff (s + L)) hrem
      simp only [coeff_sub, coeff_X_pow_mul, hhigh (s + L) (by omega), zero_sub,
        coeff_eq_zero_of_degree_lt
          (hremdeg.trans_le (by exact_mod_cast (le_add_self : L ≤ s + L))),
        neg_eq_zero] at h
      exact h
    · rw [hrem]
      refine degree_lt_iff_coeff_zero _ _ |>.mpr fun t ht => ?_
      rcases lt_or_ge t L with htL | htL
      · rw [← hrem, coeff_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_zero]
        exact hcoeff t ht htL
      · exact coeff_eq_zero_of_degree_lt (hremdeg.trans_le (by exact_mod_cast htL))
  · rintro ⟨h₁, h₂, hmon, hdeg, -, hE⟩
    refine ⟨h₂, hmon, hdeg, fun t ht htL => ?_⟩
    have h := coeff_eq_zero_of_degree_lt (hE.trans_le (by exact_mod_cast ht))
    rwa [coeff_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_zero] at h

/-! ### Reduced approximants on a rank stratum -/

variable {h₁ h₂ g₁ g₂ : K[X]}

/-- Two rational approximations `h₁ / h₂` and `g₁ / g₂` of the same frequency, with errors
`h₂ · T^L α - T^L h₁` of degree `< e` and `g₂ · T^L α - T^L g₁` of degree `< e'`, have equal cross
products `h₁ g₂ = g₁ h₂` once `e' + deg h₂ ≤ L` and `e + deg g₂ ≤ L`. -/
theorem mul_eq_mul_of_degree_mul_frequencyNumerator_sub_lt {e e' : ℕ}
    (hE : (h₂ * frequencyNumerator b - X ^ L * h₁).degree < (e : WithBot ℕ))
    (hE' : (g₂ * frequencyNumerator b - X ^ L * g₁).degree < (e' : WithBot ℕ))
    (hL : e' + h₂.natDegree ≤ L) (hL' : e + g₂.natDegree ≤ L) : h₁ * g₂ = g₁ * h₂ := by
  rw [← sub_eq_zero]
  by_contra hne
  -- `T^L (h₁ g₂ - g₁ h₂)` is a combination of the two errors, of degree `< L`.
  have hlt : (X ^ L * (h₁ * g₂ - g₁ * h₂)).degree < (L : WithBot ℕ) := by
    rw [show X ^ L * (h₁ * g₂ - g₁ * h₂) = (g₂ * frequencyNumerator b - X ^ L * g₁) * h₂ -
        (h₂ * frequencyNumerator b - X ^ L * h₁) * g₂ by ring]
    exact (degree_sub_le _ _).trans_lt (max_lt
      ((degree_mul_lt_of_degree_lt_of_natDegree_le hE' le_rfl).trans_le (by exact_mod_cast hL))
      ((degree_mul_lt_of_degree_lt_of_natDegree_le hE le_rfl).trans_le (by exact_mod_cast hL')))
  rw [degree_mul, degree_X_pow, degree_eq_natDegree hne, ← Nat.cast_add, Nat.cast_lt] at hlt
  omega

variable [DecidableEq (RatFunc K)]

/-- On the stratum `A_m ∖ A_(m-1)`, every Padé approximant of level `m` is reduced: a common factor
of `h₁` and `h₂` could be cancelled to give an approximant of level `m - 1`. -/
theorem IsFrequencyPadeApproximant.isCoprime (h : IsFrequencyPadeApproximant m b h₁ h₂)
    (hb : ∀ k < m, b ∉ hankelArc K L k) : IsCoprime h₁ h₂ := by
  obtain ⟨hmon, hdeg, h₁deg, hE⟩ := isFrequencyPadeApproximant_iff_degree_lt.mp h
  rw [← isRelPrime_iff_isCoprime]
  intro d hd₁ hd₂
  by_contra hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hmon.ne_zero (zero_dvd_iff.mp hd₂)
  have hdpos : 0 < d.natDegree := Nat.pos_of_ne_zero fun h0 =>
    hd (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hd0, h0, Nat.cast_zero]))
  -- Make the common factor monic and cancel it.
  classical
  set e := normalize d
  have he : e.Monic := monic_normalize hd0
  have hedeg : e.natDegree = d.natDegree := natDegree_normalize
  have hed : e ∣ d := normalize_dvd_iff.mpr dvd_rfl
  obtain ⟨q₁, rfl⟩ := hed.trans hd₁
  obtain ⟨q₂, rfl⟩ := hed.trans hd₂
  have hq₂ : q₂.Monic := he.of_mul_monic_left hmon
  have hq₂deg : (e * q₂).natDegree = e.natDegree + q₂.natDegree := he.natDegree_mul hq₂
  refine hb (m - 1) (by omega) (mem_hankelArc_iff_exists_isFrequencyPadeApproximant.mpr
    ⟨q₁, q₂, isFrequencyPadeApproximant_iff_degree_lt.mpr ⟨hq₂, by omega, ?_, ?_⟩⟩)
  · have h := he.degree_lt_of_mul_lt h₁deg
    rwa [hq₂deg, Nat.add_sub_cancel_left] at h
  · rw [show e * q₂ * frequencyNumerator b - X ^ L * (e * q₁) =
      e * (q₂ * frequencyNumerator b - X ^ L * q₁) by ring] at hE
    exact (he.degree_lt_of_mul_lt hE).trans_le (by exact_mod_cast (by omega))

/-- On the stratum `A_m ∖ A_(m-1)`, a Padé approximant of level `m` whose denominator has degree
`m' < m` has error of valuation exactly `-L-1+m-m'`: the coefficient of `T^(-L-1+m-m')` in
`α - h₁ / h₂` is nonzero. -/
theorem IsFrequencyPadeApproximant.inftyValuation_eq (h : IsFrequencyPadeApproximant m b h₁ h₂)
    (hb : ∀ k < m, b ∉ hankelArc K L k) (hlt : h₂.natDegree < m) :
    RatFunc.inftyValuation K (frequencyRatFunc b -
        algebraMap K[X] (RatFunc K) h₁ / algebraMap K[X] (RatFunc K) h₂) =
      WithZero.exp ((m : ℤ) - h₂.natDegree - L - 1) := by
  obtain ⟨hmon, -, h₁deg, hE⟩ := isFrequencyPadeApproximant_iff_degree_lt.mp h
  -- A smaller error would make `(h₁, h₂)` an approximant of level `m - 1`.
  have hE' : ¬(h₂ * frequencyNumerator b - X ^ L * h₁).degree < ((m - 1 : ℕ) : WithBot ℕ) :=
    fun hE' => hb (m - 1) (by omega) (mem_hankelArc_iff_exists_isFrequencyPadeApproximant.mpr
      ⟨h₁, h₂, isFrequencyPadeApproximant_iff_degree_lt.mpr ⟨hmon, by omega, h₁deg, hE'⟩⟩)
  have hE0 : h₂ * frequencyNumerator b - X ^ L * h₁ ≠ 0 := by
    rintro h0
    exact hE' (by simp [h0])
  rw [degree_eq_natDegree hE0, Nat.cast_lt] at hE hE'
  rw [inftyValuation_frequencyRatFunc_sub b hmon, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial K hE0, ← WithZero.exp_sub]
  congr 1
  omega

/-- **Uniqueness of the reduced Padé approximant.** For `2 m ≤ L`, on the stratum
`A_m ∖ A_(m-1)` two Padé approximants of level `m` coincide. -/
theorem IsFrequencyPadeApproximant.unique (h : IsFrequencyPadeApproximant m b h₁ h₂)
    (h' : IsFrequencyPadeApproximant m b g₁ g₂) (hmL : 2 * m ≤ L)
    (hb : ∀ k < m, b ∉ hankelArc K L k) : h₁ = g₁ ∧ h₂ = g₂ := by
  have hc := h.isCoprime hb
  have hc' := h'.isCoprime hb
  obtain ⟨hmon, hdeg, -, hE⟩ := isFrequencyPadeApproximant_iff_degree_lt.mp h
  obtain ⟨hmon', hdeg', -, hE'⟩ := isFrequencyPadeApproximant_iff_degree_lt.mp h'
  -- Both errors have degree `< m` and both denominators degree `≤ m`, with `2 m ≤ L`.
  have hcross : h₁ * g₂ = g₁ * h₂ :=
    mul_eq_mul_of_degree_mul_frequencyNumerator_sub_lt hE hE' (by omega) (by omega)
  have h₂g₂ : h₂ = g₂ := eq_of_monic_of_associated hmon hmon' (associated_of_dvd_dvd
    (hc.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left h₂ g₁))
    (hc'.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left g₂ h₁)))
  subst h₂g₂
  exact ⟨mul_right_cancel₀ hmon.ne_zero hcross, rfl⟩

/-- For `2 m ≤ L`, every frequency vector on the stratum `A_m ∖ A_(m-1)` has exactly one Padé
approximant of level `m`. -/
theorem existsUnique_isFrequencyPadeApproximant (hmL : 2 * m ≤ L) (hbm : b ∈ hankelArc K L m)
    (hb : ∀ k < m, b ∉ hankelArc K L k) :
    ∃! p : K[X] × K[X], IsFrequencyPadeApproximant m b p.1 p.2 := by
  obtain ⟨h₁, h₂, h⟩ := mem_hankelArc_iff_exists_isFrequencyPadeApproximant.mp hbm
  exact ⟨(h₁, h₂), h, fun p hp => Prod.ext (hp.unique h hmL hb).1 (hp.unique h hmL hb).2⟩

end Arc

/-! ### Checks -/

/-- For `L = 9` the frequency vector with `b₅ = 1` alone is not in `A_4`: the threshold
`⌈L / 2⌉ = 5` of `hankelArc_eq_univ_iff` cannot be lowered to `⌊L / 2⌋ = 4`. -/
example : Pi.single (4 : Fin 9) (1 : ℚ) ∉ hankelArc ℚ 9 4 :=
  pi_single_notMem_hankelArc (by norm_num)

/-- For `L = 3` the vector `b = (0, 1, 0)`, the frequency `T^(-2)`, is not in `A_1`: no
`h₁ / h₂` with `deg h₂ ≤ 1` agrees with `T^(-2)` up to `O(T^(-4+1-deg h₂))`. -/
example : Pi.single (1 : Fin 3) (1 : ℚ) ∉ hankelArc ℚ 3 1 :=
  pi_single_notMem_hankelArc (by norm_num)

/-- The geometric progression `b = (1, 2, 4)` lies in `A_1`, with kernel vector `(-2, 1)` of
`H_1(b)`, the coefficients of the denominator `T - 2`. -/
example : ![(1 : ℚ), 2, 4] ∈ hankelArc ℚ 3 1 := by
  refine mem_hankelArc_iff_exists_mulVec_eq_zero.mpr ⟨![-2, 1], by simp, funext fun i => ?_⟩
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Uniqueness fails above `L / 2`: for `L = 3` the vector `b = (1, 0, 1)` lies on `A_2 ∖ A_1`,
and both `T / (T² - 1)` and `(T + 1) / (T² + T - 1)` are Padé approximants of level `2`, so the
hypothesis `2 m ≤ L` of `IsFrequencyPadeApproximant.unique` cannot be dropped. -/
example [DecidableEq (RatFunc ℚ)] : ![(1 : ℚ), 0, 1] ∉ hankelArc ℚ 3 1 ∧
    IsFrequencyPadeApproximant 2 ![(1 : ℚ), 0, 1] X (X ^ 2 - 1) ∧
    IsFrequencyPadeApproximant 2 ![(1 : ℚ), 0, 1] (X + 1) (X ^ 2 + X - 1) := by
  have hn : frequencyNumerator ![(1 : ℚ), 0, 1] = X ^ 2 + 1 := by
    simp [frequencyNumerator, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial]
  have hd₁ : (X ^ 2 - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hd₂ : (X ^ 2 + X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine ⟨fun hb => ?_, isFrequencyPadeApproximant_iff_degree_lt.mpr ⟨?_, ?_, ?_, ?_⟩,
    isFrequencyPadeApproximant_iff_degree_lt.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨c, hc, hker⟩ := mem_hankelArc_iff_exists_mulVec_eq_zero.mp hb
    have h₀ : c 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hker 0
    have h₁ : c 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hker 1
    exact hc (funext fun j => by fin_cases j <;> simp [h₀, h₁])
  · monicity!
  · rw [hd₁]
  · rw [hd₁, degree_X]
    decide
  · rw [hn, show (X ^ 2 - 1) * (X ^ 2 + 1) - X ^ 3 * X = (-1 : ℚ[X]) by ring, degree_neg,
      degree_one]
    decide
  · monicity!
  · rw [hd₂]
  · rw [hd₂, ← C_1, degree_X_add_C]
    decide
  · rw [hn, show (X ^ 2 + X - 1) * (X ^ 2 + 1) - X ^ 3 * (X + 1) = (X - 1 : ℚ[X]) by ring,
      ← C_1, degree_X_sub_C]
    decide

end TauCeti
