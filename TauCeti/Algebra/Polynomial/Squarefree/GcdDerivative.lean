/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Squarefree.Basic
public import TauCeti.Algebra.Polynomial.Squarefree.Decomposition
import Mathlib.RingTheory.Polynomial.Radical
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct

/-!
# The gcd of a polynomial with its derivative

Let `F` be a field and `f ∈ F[X]` nonzero. A monic irreducible factor `g` of `f` of multiplicity
`e` has multiplicity `e - 1` in `gcd(f, f')` if `e g' ≠ 0`, that is, if `e ≠ 0` in `F` and
`g' ≠ 0`, and multiplicity `e` otherwise. Hence `v = f / gcd(f, f')` is `lc(f)` times the product
of the `g` with `e g' ≠ 0`; in particular it is squarefree. For `u = gcd(f, f')`, the quotient
`u / gcd(u, v ^ deg f)` is the product of the `g ^ e` with `e g' = 0`.

Let `g₁, g₂, …` be the squarefree factors of `f`, so that `f = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢⁱ`. If the
characteristic of `F` is `0` or larger than `deg f`, then each `gᵢ` is separable, and for `f ≠ 0`
the monic gcd of `f` and `f'` is `∏_{1 ≤ i ≤ deg f} gᵢ^(i-1)`, so that
`f / gcd(f, f') = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢ` is `lc(f)` times the radical of `f`.

The versions ending in `_of_separable` only require each non-unit `gᵢ` to be separable with
`i ≠ 0` in `F`. The characteristic bound suffices because it makes every multiplicity and
the degree of every irreducible factor of `f` nonzero in `F`. It cannot be dropped: over a field
of characteristic `ℓ > 0`, `f = Xˡ` has `f' = 0`, so `gcd(f, f') = Xˡ`, while `∏ gᵢ^(i-1) = Xˡ⁻¹`.

The multiplicities come from the Leibniz formula: if `f = gᵉ h` with `g ∤ h`, then
`f' = e gᵉ⁻¹ g' h + gᵉ h'`, so `gᵉ⁻¹` divides `f'`, and `gᵉ` divides `f'` exactly when `e g' = 0`
(`Polynomial.not_pow_dvd_derivative_pow_mul`).

## Main results

* `Polynomial.separable_squarefreeFactor`: each `gᵢ` is separable.
* `Polynomial.not_pow_dvd_derivative_of_dvd_squarefreeFactor`: for a divisor `p` of `gⱼ`,
  `pʲ ∤ f'` if `p' ≠ 0` and `j ≠ 0` in `F`.
* `Polynomial.count_normalizedFactors_gcd_derivative`: the multiplicities in `gcd(f, f')`, over
  every field.
* `Polynomial.gcd_derivative_eq_prod_primeFactors_pow`,
  `Polynomial.div_gcd_derivative_eq_C_mul_prod_primeFactors`: `gcd(f, f')` for `f ≠ 0`, and
  `f / gcd(f, f')`, as products over the monic irreducible factors of `f`, over every field.
* `Polynomial.normalizedFactors_div_gcd_derivative`, `Polynomial.squarefree_div_gcd_derivative`:
  the normalized factors of `f / gcd(f, f')`, which is squarefree for `f ≠ 0`.
* `Polynomial.gcd_derivative_div_gcd_pow_eq_prod_primeFactors`: the quotient
  `u / gcd(u, v ^ deg f)` for `u = gcd(f, f')` and `v = f / u`, for `f ≠ 0`.
  By `Polynomial.primeFactors_eq_union_gcd_derivative`, the monic irreducible factors of `f` are
  those of `v` and of this quotient, whose degree is at most `deg f`
  (`Polynomial.natDegree_gcd_derivative_div_gcd_pow_le`).
* `Polynomial.div_gcd_derivative_eq_of_separable`,
  `Polynomial.gcd_derivative_eq_prod_squarefreeFactor_pow_of_separable`: the formulas in the
  squarefree factors if each non-unit `gᵢ` is separable with `i ≠ 0` in `F`.
* `Polynomial.gcd_derivative_eq_prod_squarefreeFactor_pow`: `gcd(f, f') = ∏ gᵢ^(i-1)` for `f ≠ 0`.
* `Polynomial.div_gcd_derivative_eq`: `f / gcd(f, f') = lc(f) ∏ gᵢ`.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, Algorithm 14.19 and Theorem 14.20, p. 394 (monic `f`, characteristic `0`), and
  Exercises 14.22 and 14.27, pp. 425-426.

The proofs of `Polynomial.separable_squarefreeFactor` and
`Polynomial.not_pow_dvd_derivative_of_dvd_squarefreeFactor`, and the statements of
`Polynomial.gcd_derivative_eq_prod_squarefreeFactor_pow` and `Polynomial.div_gcd_derivative_eq`,
are adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
`POLY/Squarefree/Decomposition.lean` (`POLY.Polynomial.separable_squarefreeFactor`,
`POLY.Polynomial.not_pow_dvd_derivative`,
`POLY.Polynomial.gcd_derivative_eq_prod_squarefreeFactor_pow`,
`POLY.Polynomial.div_gcd_derivative_eq_prod_squarefreeFactor`), stated there for monic `f`.
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- If `ringChar F = 0` or `deg f < ringChar F`, each squarefree factor of `f` is separable.
Some hypothesis is needed: over `F = 𝔽_ℓ(t)`, the polynomial `f = Xˡ - t` is irreducible, so
`g₁ = f`, but `f' = 0`. -/
theorem separable_squarefreeFactor {f : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (i : ℕ) :
    (squarefreeFactor f i).Separable := by
  by_cases hi : i = 0 ∨ f.natDegree < i
  · rw [squarefreeFactor_eq_one hi]
    exact separable_one
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  apply (squarefree_squarefreeFactor f i).separable_of_natDegree_lt_ringChar
  refine hchar.imp_right (lt_of_le_of_lt (natDegree_le_of_dvd ?_ hf))
  apply dvd_trans _ radical_dvd_self
  rw [← prod_squarefreeFactor_eq_radical]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr (by omega))

/-- If `p` divides `gⱼ`, `p' ≠ 0` and `j ≠ 0` in `F`, then `pʲ ∤ f'`. -/
theorem not_pow_dvd_derivative_of_dvd_squarefreeFactor {f p : F[X]} {j : ℕ}
    (hpd : derivative p ≠ 0) (hj : (j : F) ≠ 0)
    (hpj : p ∣ squarefreeFactor f j) : ¬p ^ j ∣ derivative f := by
  obtain ⟨h, rfl, hph⟩ := exists_eq_pow_mul_of_dvd_squarefreeFactor hpj
  have hc : IsCoprime p (C (j : F) * h) := by
    rwa [isCoprime_mul_unit_left_right (isUnit_C.mpr hj.isUnit)]
  exact not_pow_dvd_derivative_pow_mul fun hd ↦
    hpd (dvd_derivative_iff.mp (hc.dvd_of_dvd_mul_left hd))

/-- **The multiplicities in `gcd(f, f')`.** If `g` occurs `e` times among the normalized factors of
`f`, it occurs `e` times among those of `gcd(f, f')` if `e = 0` in the field or `g' = 0`, and
`e - 1` times otherwise. This includes `e = 0`: only factors of `f` occur. For `f = 0` all these
multiplicities are `0`. -/
theorem count_normalizedFactors_gcd_derivative (f g : F[X]) :
    (normalizedFactors (gcd f (derivative f))).count g =
      if ((normalizedFactors f).count g : F) = 0 ∨ derivative g = 0 then
        (normalizedFactors f).count g else (normalizedFactors f).count g - 1 := by
  by_cases hg : g ∈ normalizedFactors f
  swap
  · have hg' : g ∉ normalizedFactors (gcd f (derivative f)) := by
      rcases eq_or_ne f 0 with rfl | hf
      · simp
      · exact mt (Multiset.mem_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors
          (gcd_ne_zero_of_left hf) hf).mp (gcd_dvd_left _ _))) hg
    simp [Multiset.count_eq_zero.mpr hg, Multiset.count_eq_zero.mpr hg']
  have hirr := irreducible_of_normalized_factor g hg
  have hf : f ≠ 0 := by rintro rfl; simp at hg
  have hpos := Multiset.count_pos.mpr hg
  have hcount : emultiplicity g f = (normalizedFactors f).count g := by
    rw [emultiplicity_eq_count_normalizedFactors hirr hf, normalize_normalized_factor g hg]
  generalize (normalizedFactors f).count g = e at hpos hcount ⊢
  obtain ⟨⟨h, rfl⟩, hndvd⟩ := emultiplicity_eq_coe.mp hcount
  have hgh : ¬g ∣ h := fun hd ↦ hndvd (pow_succ g e ▸ mul_dvd_mul_left _ hd)
  refine count_normalizedFactors_eq hirr (normalize_normalized_factor g hg) ?_ ?_
  · split_ifs with hc
    · refine dvd_gcd (dvd_mul_right _ _) ?_
      -- The term `e gᵉ⁻¹ g' h` of the Leibniz formula vanishes.
      have h0 : derivative (g ^ e) = 0 := by
        rw [derivative_pow]
        rcases hc with hc | hc <;> simp [hc]
      rw [derivative_mul, h0, zero_mul, zero_add]
      exact dvd_mul_right _ _
    · exact dvd_gcd ((pow_dvd_pow g (Nat.sub_le e 1)).trans (dvd_mul_right _ _))
        (pow_sub_one_dvd_derivative_of_pow_dvd (dvd_mul_right _ _))
  · split_ifs with hc
    · exact fun hd ↦ hndvd (hd.trans (gcd_dvd_left _ _))
    · rw [Nat.sub_add_cancel hpos]
      refine fun hd ↦ not_pow_dvd_derivative_pow_mul (fun hd' ↦ ?_) (hd.trans (gcd_dvd_right _ _))
      rw [not_or] at hc
      rcases hirr.prime.dvd_or_dvd hd' with hd' | hd'
      · rw [IsUnit.dvd_mul_left (isUnit_C.mpr (Ne.isUnit hc.1))] at hd'
        exact hgh hd'
      · exact hc.2 (dvd_derivative_iff.mp hd')

/-- **The gcd of `f` and `f'` over every field.** For `f ≠ 0` it is the product of the powers
`g ^ e` or `g ^ (e - 1)` over the monic irreducible factors `g` of `f`, where `e` is the
multiplicity of `g` in `f`: the exponent is `e` if `e = 0` in the field or `g' = 0`, and `e - 1`
otherwise. For `f = 0` the gcd is `0` and the product is `1`. -/
theorem gcd_derivative_eq_prod_primeFactors_pow {f : F[X]} (hf : f ≠ 0) :
    gcd f (derivative f) = ∏ g ∈ primeFactors f,
      g ^ if ((normalizedFactors f).count g : F) = 0 ∨ derivative g = 0 then
        (normalizedFactors f).count g else (normalizedFactors f).count g - 1 := by
  simp_rw [← count_normalizedFactors_gcd_derivative]
  exact (TauCeti.prod_primeFactors_pow_count_normalizedFactors_of_dvd hf (gcd_dvd_left _ _)
    (normalize_gcd _ _)).symm

/-- **The quotient by the gcd over every field.** `f / gcd(f, f')` is `lc(f)` times the product of
the monic irreducible factors `g` of `f` with `g' ≠ 0` whose multiplicity in `f` is nonzero in the
field. For `f = 0` both sides are `0`. -/
theorem div_gcd_derivative_eq_C_mul_prod_primeFactors (f : F[X]) :
    f / gcd f (derivative f) = C f.leadingCoeff *
      ∏ g ∈ primeFactors f with ((normalizedFactors f).count g : F) ≠ 0 ∧ derivative g ≠ 0, g := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hfac : gcd f (derivative f) * (C f.leadingCoeff *
      ∏ g ∈ primeFactors f with ((normalizedFactors f).count g : F) ≠ 0 ∧ derivative g ≠ 0, g) =
        f := by
    conv_rhs => rw [← leadingCoeff_mul_prod_normalizedFactors f, Finset.prod_multiset_count,
      toFinset_normalizedFactors]
    rw [gcd_derivative_eq_prod_primeFactors_pow hf, mul_left_comm, Finset.prod_filter,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun g hg ↦ ?_
    have hpos := Multiset.count_pos.mpr (mem_primeFactors.mp hg)
    by_cases hc : ((normalizedFactors f).count g : F) = 0 ∨ derivative g = 0
    · rw [ite_eq_left hc, ite_eq_right (by tauto), mul_one]
    · rw [ite_eq_right hc, ite_eq_left (by tauto), ← pow_succ, Nat.sub_add_cancel hpos]
  -- Rewrite only the numerator `f`, not the `f` inside the gcd.
  nth_rewrite 1 [← hfac]
  exact mul_div_cancel_left₀ _ (gcd_ne_zero_of_left hf)

/-- Over every field, the normalized factors of `f / gcd(f, f')` are the normalized factors `g` of
`f` with `g' ≠ 0` whose multiplicity in `f` is nonzero in the field, each taken once. -/
theorem normalizedFactors_div_gcd_derivative (f : F[X]) :
    normalizedFactors (f / gcd f (derivative f)) =
      {g ∈ primeFactors f | ((normalizedFactors f).count g : F) ≠ 0 ∧ derivative g ≠ 0}.val := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hu : IsUnit (C f.leadingCoeff) := isUnit_C.mpr (leadingCoeff_ne_zero.mpr hf).isUnit
  rw [div_gcd_derivative_eq_C_mul_prod_primeFactors,
    (associated_unit_mul_left _ _ hu).normalizedFactors_eq]
  have h := TauCeti.normalizedFactors_finset_prod_pow (S := {g ∈ primeFactors f |
    ((normalizedFactors f).count g : F) ≠ 0 ∧ derivative g ≠ 0}) (fun g hg ↦ by
      have hg := mem_primeFactors.mp (Finset.mem_filter.mp hg).1
      exact ⟨normalize_normalized_factor g hg, irreducible_of_normalized_factor g hg⟩) fun _ ↦ 1
  simpa only [pow_one, one_nsmul, Finset.sum_multiset_singleton] using h

/-- Over every field, `f / gcd(f, f')` is squarefree for `f ≠ 0`. -/
theorem squarefree_div_gcd_derivative {f : F[X]} (hf : f ≠ 0) :
    Squarefree (f / gcd f (derivative f)) := by
  have hv : f / gcd f (derivative f) ≠ 0 :=
    ne_zero_of_dvd_ne_zero hf (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left _ _))
  rw [squarefree_iff_nodup_normalizedFactors hv, normalizedFactors_div_gcd_derivative]
  exact Finset.nodup _

/-- **The remaining part of the gcd over every field.** For `f ≠ 0` put `u = gcd(f, f')` and
`v = f / u`. Then `u / gcd(u, v ^ deg f)` is the product of the powers `g ^ e` over the monic
irreducible factors `g` of `f`, of multiplicity `e`, with `e = 0` in the field or `g' = 0`. These
are the factors that do not divide `v`. For `f = 0` the quotient is `0` and the product is `1`. -/
theorem gcd_derivative_div_gcd_pow_eq_prod_primeFactors {f : F[X]} (hf : f ≠ 0) :
    gcd f (derivative f) /
        gcd (gcd f (derivative f)) ((f / gcd f (derivative f)) ^ f.natDegree) =
      ∏ g ∈ primeFactors f with ((normalizedFactors f).count g : F) = 0 ∨ derivative g = 0,
        g ^ (normalizedFactors f).count g := by
  set u := gcd f (derivative f)
  have hu0 : u ≠ 0 := gcd_ne_zero_of_left hf
  have hv0 : (f / u) ^ f.natDegree ≠ 0 := pow_ne_zero _ (squarefree_div_gcd_derivative hf).ne_zero
  refine (EuclideanDomain.eq_div_of_mul_eq_right
    (gcd_ne_zero_of_left (b := (f / u) ^ f.natDegree) hu0) ?_).symm
  -- Compare the exponents of each normalized factor `g` of `f`.
  rw [← TauCeti.prod_primeFactors_pow_count_normalizedFactors_of_dvd hf
    ((gcd_dvd_left u _).trans (gcd_dvd_left _ _)) (normalize_gcd _ _)]
  conv_rhs => rw [← TauCeti.prod_primeFactors_pow_count_normalizedFactors_of_dvd (a := u) hf
    (gcd_dvd_left _ _) (normalize_gcd _ _)]
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g hg ↦ ?_
  have hle : (normalizedFactors f).count g - 1 ≤ f.natDegree := (Nat.sub_le _ _).trans
    ((Multiset.count_le_card g _).trans (card_normalizedFactors_le_natDegree f))
  rw [normalizedFactors_gcd hu0 hv0, Multiset.count_inter, normalizedFactors_pow,
    Multiset.count_nsmul, normalizedFactors_div_gcd_derivative,
    Multiset.count_eq_of_nodup (Finset.nodup _), count_normalizedFactors_gcd_derivative]
  by_cases hc : ((normalizedFactors f).count g : F) = 0 ∨ derivative g = 0
  · have hc' : ¬(((normalizedFactors f).count g : F) ≠ 0 ∧ derivative g ≠ 0) := by tauto
    simp [hc, hc']
  · have hc' : ((normalizedFactors f).count g : F) ≠ 0 ∧ derivative g ≠ 0 := by tauto
    simp [hc', hg, hle]

/-- Over every field, with `u = gcd(f, f')` and `v = f / u`, the monic irreducible factors of `f`
are those of `v` and those of `u / gcd(u, v ^ deg f)`. -/
theorem primeFactors_eq_union_gcd_derivative (f : F[X]) :
    primeFactors f = primeFactors (f / gcd f (derivative f)) ∪
      primeFactors (gcd f (derivative f) /
        gcd (gcd f (derivative f)) ((f / gcd f (derivative f)) ^ f.natDegree)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  ext g
  rw [Finset.mem_union, mem_primeFactors (b := f / _), normalizedFactors_div_gcd_derivative,
    gcd_derivative_div_gcd_pow_eq_prod_primeFactors hf, mem_primeFactors (b := ∏ _ ∈ _, _),
    TauCeti.normalizedFactors_finset_prod_pow fun g hg ↦ ?_]
  · simp only [Finset.mem_val, Finset.mem_filter, Multiset.mem_sum, Multiset.mem_nsmul,
      Multiset.mem_singleton]
    constructor
    · intro hg
      by_cases hc : ((normalizedFactors f).count g : F) = 0 ∨ derivative g = 0
      · exact .inr ⟨g, ⟨hg, hc⟩, (Multiset.count_pos.mpr (mem_primeFactors.mp hg)).ne', rfl⟩
      · exact .inl ⟨hg, not_or.mp hc⟩
    · rintro (hg | ⟨_, hg, -, rfl⟩) <;> exact hg.1
  · have hg := mem_primeFactors.mp (Finset.mem_filter.mp hg).1
    exact ⟨normalize_normalized_factor g hg, irreducible_of_normalized_factor g hg⟩

/-- Over every field, `u / gcd(u, v ^ deg f)` has degree at most `deg f`, for `u = gcd(f, f')` and
`v = f / u`. -/
theorem natDegree_gcd_derivative_div_gcd_pow_le (f : F[X]) :
    (gcd f (derivative f) / gcd (gcd f (derivative f))
      ((f / gcd f (derivative f)) ^ f.natDegree)).natDegree ≤ f.natDegree := by
  refine (natDegree_le_natDegree (degree_div_le _ _)).trans ?_
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact natDegree_le_of_dvd (gcd_dvd_left _ _) hf

/-- The squarefree part formula when every non-unit squarefree factor is separable and its
multiplicity is nonzero in the field. -/
theorem div_gcd_derivative_eq_of_separable {f : F[X]}
    (h : ∀ i, ¬IsUnit (squarefreeFactor f i) → (squarefreeFactor f i).Separable ∧ (i : F) ≠ 0) :
    f / gcd f (derivative f) =
      C f.leadingCoeff * ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i := by
  rw [div_gcd_derivative_eq_C_mul_prod_primeFactors, prod_squarefreeFactor_eq_radical,
    Finset.filter_eq_self.mpr fun g hg ↦ ?_]
  · simp [radical]
  have hdvd := dvd_of_mem_normalizedFactors
    (mem_normalizedFactors_squarefreeFactor.mpr ⟨mem_primeFactors.mp hg, rfl⟩)
  have hirr := irreducible_of_mem_primeFactors hg
  obtain ⟨hsep, hcast⟩ := h _ fun hu ↦ hirr.not_isUnit (isUnit_of_dvd_unit hdvd hu)
  exact ⟨hcast, (separable_iff_derivative_ne_zero hirr).mp (hsep.of_dvd hdvd)⟩

/-- The gcd formula when every non-unit squarefree factor is separable and its multiplicity
is nonzero in the field. -/
theorem gcd_derivative_eq_prod_squarefreeFactor_pow_of_separable {f : F[X]} (hf : f ≠ 0)
    (h : ∀ i, ¬IsUnit (squarefreeFactor f i) → (squarefreeFactor f i).Separable ∧ (i : F) ≠ 0) :
    gcd f (derivative f) = ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) := by
  have hlc : C f.leadingCoeff ≠ 0 := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
  -- Both sides times `lc(f) rad(f)` are `f`.
  refine mul_right_cancel₀ (mul_ne_zero hlc (radical_ne_zero (a := f))) ?_
  rw [← prod_squarefreeFactor_eq_radical, ← div_gcd_derivative_eq_of_separable h,
    EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hf) (gcd_dvd_left _ _),
    div_gcd_derivative_eq_of_separable h, prod_squarefreeFactor_eq_radical, ← mul_assoc,
    mul_comm _ (C _), C_leadingCoeff_mul_prod_squarefreeFactor_pow_sub_one,
    EuclideanDomain.divRadical_mul_radical]

private theorem separable_and_cast_ne_zero_of_not_isUnit_squarefreeFactor {f : F[X]}
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) (i : ℕ)
    (hi : ¬IsUnit (squarefreeFactor f i)) : (squarefreeFactor f i).Separable ∧ (i : F) ≠ 0 := by
  obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp (mem_Icc_of_dvd_squarefreeFactor hi dvd_rfl)
  exact ⟨separable_squarefreeFactor hchar i, TauCeti.natCast_ne_zero_of_le_of_ringChar hchar
    (Nat.ne_of_gt hi₀) hi₁⟩

/-- **The gcd of `f` and `f'`.** If `f ≠ 0` and `ringChar F = 0` or `deg f < ringChar F`, then
the monic gcd of `f` and `f'` is `∏_{1 ≤ i ≤ deg f} gᵢ^(i-1)`. The hypothesis on the
characteristic cannot be dropped: over `𝔽_ℓ`, `f = Xˡ` has `gcd(f, f') = Xˡ` but
`∏ gᵢ^(i-1) = Xˡ⁻¹`. -/
theorem gcd_derivative_eq_prod_squarefreeFactor_pow {f : F[X]} (hf : f ≠ 0)
    (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) :
    gcd f (derivative f) = ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) :=
  gcd_derivative_eq_prod_squarefreeFactor_pow_of_separable hf
    (separable_and_cast_ne_zero_of_not_isUnit_squarefreeFactor hchar)

/-- **The squarefree part.** If `ringChar F = 0` or `deg f < ringChar F`, then
`f / gcd(f, f') = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢ`, `lc(f)` times the radical of `f`. For `f = 0` both
sides are `0`. The hypothesis cannot be dropped: over `𝔽_ℓ`, `f = Xˡ` gives `f / gcd(f, f') = 1`,
while `∏ gᵢ = X`. -/
theorem div_gcd_derivative_eq {f : F[X]} (hchar : ringChar F = 0 ∨ f.natDegree < ringChar F) :
    f / gcd f (derivative f) =
      C f.leadingCoeff * ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i :=
  div_gcd_derivative_eq_of_separable
    (separable_and_cast_ne_zero_of_not_isUnit_squarefreeFactor hchar)

end Polynomial
