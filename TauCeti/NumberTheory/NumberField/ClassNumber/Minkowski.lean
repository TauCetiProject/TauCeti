/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.StretchedBall
public import TauCeti.RingTheory.Valuation.Discrete.Order

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.Insert
import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# The Minkowski bound for the class group

The Minkowski constant `minkowskiConstant` is positive and at most one. The real ideal-class
cutoff `minkowskiClassBound` lies between one and the square root of the absolute discriminant
(`one_le_minkowskiClassBound` and `minkowskiClassBound_le_sqrt_abs_discr`). It is at most the
threshold of Minkowski's theorem for the stretched Euclidean balls of the mixed space
(`minkowskiClassBound_le_convexBodySumSqConst`).

Every ideal class of a number field contains a nonzero integral ideal of norm at most the
Minkowski bound, so the class number is at most the number of such ideals
(`TauCeti.NumberField.classNumber_le_card_idealsLE`). The same count bounds the class number for
every real `b` such that each ideal class contains a nonzero integral ideal of norm at most `b`
(`TauCeti.NumberField.classNumber_le_card_idealsLE_of_forall_exists_absNorm_le`).

The classes of prime ideals of norm at most the Minkowski bound generate the class group of
any number field (`closure_classGroupMk_image_absNorm_le_eq_top`). Both the ideal count and
the generating set can use the square root of the absolute discriminant as a norm cutoff. If `S`
contains these primes, the `S`-integers are a principal ideal domain
(`isPrincipalIdealRing_integer_of_forall_absNorm_le`), and for every prime `v` of larger norm there
is a unit away from `S ∪ {v}` of order one at `v`
(`exists_mem_unit_insert_and_ord_eq_one_of_lt_absNorm`). With the threshold of the Euclidean balls
in place of the Minkowski bound, the inverse of such a unit can be taken in `v⁻¹` and in a small
ball (`exists_mem_unit_insert_and_ord_eq_neg_one_of_lt_absNorm`).

The proof uses Mathlib's `NumberField.exists_ideal_in_class_of_norm_le` and the prime-support
criterion `ClassGroup.mk0_mem_closure_of_count_eq`: every prime factor of a small integral
ideal has norm at most that of the ideal.

## References

* W. Stein, *Algebraic Number Theory, a Computational Approach*, §7.3, Lemma 7.3.1.
* K. Conrad, *Class group calculations by Minkowski bound*, §1.
* O. Bordellès, *An inequality for the class number*, J. Inequal. Pure Appl. Math. 7 (2006),
  Art. 87, Lemma 1.1.
* R. P. Groenewegen, *Bounds for computing the tame kernel*, Math. Comp. **73** (2004),
  1443–1458, Lemma 4 (the unit of order one) and §4 (the small inverse generators).
-/

public section

open IsDedekindDomain Module NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors Real

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The Minkowski constant `(4 / π) ^ r₂ * (n ! / n ^ n)` for a number field of degree
`n` with `r₂` complex places. -/
noncomputable def minkowskiConstant : ℝ :=
  (4 / Real.pi) ^ nrComplexPlaces K * ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K)

/-- The defining formula for the Minkowski constant in terms of the degree and complex places. -/
theorem minkowskiConstant_def :
    minkowskiConstant K =
      (4 / Real.pi) ^ nrComplexPlaces K *
        ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K) := (rfl)

/-- The Minkowski constant of a number field is positive. -/
theorem minkowskiConstant_pos : 0 < minkowskiConstant K := by
  rw [minkowskiConstant_def]
  have hn : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  positivity

/-- The Minkowski constant of any number field is at most one. -/
theorem minkowskiConstant_le_one : minkowskiConstant K ≤ 1 := by
  rw [minkowskiConstant_def]
  set n := finrank ℚ K
  set r := nrComplexPlaces K
  have hsig : 2 * r ≤ n := by
    have h := card_add_two_mul_card_eq_rank K
    omega
  have hr : r ≤ n := by omega
  -- Bound the first `r` factors by `r` and the remaining factors by `n`.
  have hfactorial : 2 ^ r * n.factorial ≤ n ^ n := by
    rw [← Nat.factorial_mul_descFactorial (Nat.sub_le n r), Nat.sub_sub_self hr]
    calc
      2 ^ r * (r.factorial * n.descFactorial (n - r)) ≤ 2 ^ r * (r ^ r * n ^ (n - r)) := by
        gcongr
        · exact Nat.factorial_le_pow r
        · exact n.descFactorial_le_pow _
      _ = (2 * r) ^ r * n ^ (n - r) := by rw [mul_pow, mul_assoc]
      _ ≤ n ^ r * n ^ (n - r) := by gcongr
      _ = n ^ n := by rw [← pow_add, Nat.add_sub_of_le hr]
  have hπ : (4 : ℝ) / Real.pi ≤ 2 :=
    (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr finrank_pos
  rw [← mul_div_assoc, div_le_one (by positivity)]
  calc
    (4 / Real.pi) ^ r * (n.factorial : ℝ) ≤ 2 ^ r * (n.factorial : ℝ) := by gcongr
    _ ≤ (n : ℝ) ^ n := by exact_mod_cast hfactorial

/-- The Minkowski constant of the rational field is one. -/
@[simp]
theorem minkowskiConstant_rat : minkowskiConstant ℚ = 1 := by
  simp [minkowskiConstant_def, nrComplexPlaces_eq_zero_of_finrank_eq_one (finrank_self ℚ)]

/-- The real Minkowski bound for an integral ideal representative of an ideal class of `K`.
This is the Minkowski constant times the square root of the absolute discriminant. -/
noncomputable def minkowskiClassBound : ℝ :=
  minkowskiConstant K * Real.sqrt |(NumberField.discr K : ℝ)|

/-- The formula for the class representative bound in terms of the Minkowski constant. -/
theorem minkowskiClassBound_def :
    minkowskiClassBound K = minkowskiConstant K * Real.sqrt |(NumberField.discr K : ℝ)| := (rfl)

/-- The real Minkowski bound of the rational field is one. -/
@[simp]
theorem minkowskiClassBound_rat : minkowskiClassBound ℚ = 1 := by
  simp [minkowskiClassBound_def]

/-- The real Minkowski bound is at most the square root of the absolute discriminant. -/
theorem minkowskiClassBound_le_sqrt_abs_discr :
    minkowskiClassBound K ≤ Real.sqrt |(NumberField.discr K : ℝ)| := by
  rw [minkowskiClassBound_def]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (minkowskiConstant_le_one K)

open MeasureTheory _root_.NumberField _root_.NumberField.mixedEmbedding
  _root_.TauCeti.NumberField.mixedEmbedding in
open scoped Classical in
/-- **Comparison of the two Minkowski bounds.** The bound for the norm of an ideal in a given ideal
class that Minkowski's theorem gives for the convex bodies
`NumberField.mixedEmbedding.convexBodySum` is at most the threshold
`TauCeti.NumberField.mixedEmbedding.convexBodySumSqConst K` of the stretched balls: the ball
`convexBodySumSq 1 1` is contained in the body of the points with `∑ w, mult w * |x_w| ≤ n`, where
`n = [K : ℚ]`. -/
theorem minkowskiClassBound_le_convexBodySumSqConst :
    minkowskiClassBound K ≤ convexBodySumSqConst K := by
  have hd := convexBodySumSqConst_pos K
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < convexBodySumFactor K * finrank ℚ K ^ finrank ℚ K :=
    mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (convexBodySumFactor_ne_zero K))) (pow_pos hn _)
  have hsub : convexBodySumSq 1 1 ⊆ convexBodySum K (finrank ℚ K) := by
    simpa using convexBodySumSq_one_subset_convexBodySum (K := K) (t := 1)
  have hV : volume.real (convexBodySum K (finrank ℚ K)) =
      convexBodySumFactor K * finrank ℚ K ^ finrank ℚ K := by
    simp [measureReal_def, convexBodySum_volume]
  -- the comparison of the volumes of `convexBodySumSq 1 1` and of the larger body
  have hvol : 2 ^ (nrRealPlaces K + nrComplexPlaces K) * √|(discr K : ℝ)| / convexBodySumSqConst K ≤
      convexBodySumFactor K * finrank ℚ K ^ finrank ℚ K := by
    have hr : (2 : ℝ) ^ finrank ℚ K * (2 ^ nrComplexPlaces K)⁻¹ =
        2 ^ (nrRealPlaces K + nrComplexPlaces K) := by
      rw [← card_add_two_mul_card_eq_rank K, two_mul, ← add_assoc, pow_add _ (_ + _),
        mul_inv_cancel_right₀ (by positivity)]
    have h := measureReal_mono (μ := volume) hsub (by
      rw [convexBodySum_volume]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp))
    rw [hV, volume_real_convexBodySumSq_eq_two_pow_mul_covolume_mul _ zero_le_one,
      covolume_integerLattice, inv_pow, ← mul_assoc, hr] at h
    simpa [div_eq_mul_inv] using h
  -- the classical bound is the threshold of the larger body
  have hclass : minkowskiClassBound K * (convexBodySumFactor K * finrank ℚ K ^ finrank ℚ K) =
      2 ^ (nrRealPlaces K + nrComplexPlaces K) * √|(discr K : ℝ)| := by
    have h2 : (2 : ℝ) ^ nrComplexPlaces K =
        (4 / Real.pi) ^ nrComplexPlaces K * (Real.pi / 2) ^ nrComplexPlaces K := by
      rw [← mul_pow, div_mul_div_cancel₀ Real.pi_ne_zero]
      norm_num
    rw [minkowskiClassBound_def, minkowskiConstant_def, pow_add, h2]
    push_cast [NNReal.coe_real_pi]
    field_simp
  exact le_of_mul_le_mul_right (hclass.trans_le ((div_le_iff₀' hd).1 hvol)) hF

/-- Every ideal class contains a nonzero integral ideal of norm at most
`minkowskiClassBound K`. This is Mathlib's `NumberField.exists_ideal_in_class_of_norm_le`
with the cutoff expressed in terms of the Minkowski constant. -/
theorem _root_.ClassGroup.exists_ideal_of_absNorm_le_minkowskiClassBound {K : Type*} [Field K]
    [NumberField K] (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ minkowskiClassBound K := by
  simpa only [minkowskiClassBound_def, minkowskiConstant_def, mul_assoc,
    NumberField.minkowskiNormBound] using
    NumberField.exists_ideal_in_class_of_norm_le C

/-- The real Minkowski bound is at least one. -/
theorem one_le_minkowskiClassBound : 1 ≤ minkowskiClassBound K := by
  obtain ⟨I, -, hI⟩ := (1 : ClassGroup (𝓞 K)).exists_ideal_of_absNorm_le_minkowskiClassBound
  have hnorm : 1 ≤ Ideal.absNorm (I : Ideal (𝓞 K)) :=
    Ideal.absNorm_pos_of_nonZeroDivisors I
  exact (Nat.one_le_cast.mpr hnorm).trans hI

/-- **The class-number lemma as an ideal count.** If every ideal class of `K` contains a nonzero
integral ideal of norm at most `b`, then the class number of `K` is at most the number of nonzero
integral ideals of `𝓞 K` of norm at most `b`.

The Minkowski bound `minkowskiClassBound K` is such a `b`, and so is every real number at least
the Minkowski bound (`classNumber_le_card_idealsLE`), such as `√|d_K|`
(`minkowskiClassBound_le_sqrt_abs_discr`). See Bordellès (2006), Lemma 1.1. -/
theorem classNumber_le_card_idealsLE_of_forall_exists_absNorm_le {b : ℝ}
    (hb : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ b) :
    NumberField.classNumber K ≤ (TauCeti.idealsLE K b).card := by
  classical
  -- Each ideal class is the class of a nonzero integral ideal of norm at most `b`.
  have hM : Set.SurjOn ClassGroup.mk0 (TauCeti.idealsLE K b : Set (Ideal (𝓞 K))⁰)
      (Finset.univ : Finset (ClassGroup (𝓞 K))) := by
    intro C _
    obtain ⟨I, hI, hle⟩ := hb C
    exact ⟨I, (TauCeti.mem_normLE _).mpr hle, hI⟩
  have hcard := Finset.card_le_card_of_surjOn _ hM
  rwa [Finset.card_univ, ← NumberField.classNumber] at hcard

/-- **Minkowski's bound as an ideal count.** The class number of `K` is at most the number of
nonzero integral ideals of `𝓞 K` of norm at most `x`, whenever `x` is at least the Minkowski
bound.

In particular, the exact Minkowski bound can be used by taking `hx := le_rfl`. -/
theorem classNumber_le_card_idealsLE {x : ℝ}
    (hx : minkowskiClassBound K ≤ x) :
    NumberField.classNumber K ≤ (TauCeti.idealsLE K x).card :=
  classNumber_le_card_idealsLE_of_forall_exists_absNorm_le K fun C ↦
    let ⟨I, hI, hle⟩ := C.exists_ideal_of_absNorm_le_minkowskiClassBound
    ⟨I, hI, hle.trans hx⟩

/-- **Minkowski's class-group generation bound.** The classes of nonzero prime ideals of norm
at most `B` generate the class group whenever `B` is at least the Minkowski bound.

In particular, the exact Minkowski bound can be used by taking `hB := le_rfl`. -/
theorem closure_classGroupMk_image_absNorm_le_eq_top {B : ℝ}
    (hB : minkowskiClassBound K ≤ B) :
    Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      {v : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm v.asIdeal : ℝ) ≤ B}) = ⊤ := by
  refine top_unique fun C _ ↦ ?_
  obtain ⟨I, rfl, hI⟩ := C.exists_ideal_of_absNorm_le_minkowskiClassBound
  have hI0 := nonZeroDivisors.coe_ne_zero I
  refine ClassGroup.mk0_mem_closure_of_count_eq K 1 fun v hv ↦ ?_
  rw [Units.val_one, map_one, FractionalIdeal.count_one,
    FractionalIdeal.count_coeIdeal_eq_zero_iff hI0]
  intro hd
  have hn : Ideal.absNorm v.asIdeal ≤ Ideal.absNorm (I : Ideal (𝓞 K)) :=
    Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hd))
  exact hv ((Nat.cast_le.mpr hn).trans (hI.trans hB))

/-- **The `S`-integers of a number field are a principal ideal domain** if `S` contains every prime
of norm at most the Minkowski bound. -/
theorem isPrincipalIdealRing_integer_of_forall_absNorm_le {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm v.asIdeal : ℝ) ≤ minkowskiClassBound K → v ∈ S) :
    IsPrincipalIdealRing (S.integer K) :=
  (IsDedekindDomain.isPrincipalIdealRing_integer_iff K S).2 <| top_unique <|
    (closure_classGroupMk_image_absNorm_le_eq_top K le_rfl).ge.trans
      (Subgroup.closure_mono (Set.image_mono hS))

/-- **Units of order one at a large prime.** If `S` contains every prime of norm at most the
Minkowski bound and the norm of the prime `v` is larger than this bound, then there is a unit `ϖ`
away from `S ∪ {v}` of order one at `v`: for `v ∉ S` the `S`-integers are a principal ideal domain,
and `ϖ` generates the prime over `v`. -/
theorem exists_mem_unit_insert_and_ord_eq_one_of_lt_absNorm {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)}
    (hS : ∀ w : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm w.asIdeal : ℝ) ≤ minkowskiClassBound K → w ∈ S)
    (hv : minkowskiClassBound K < Ideal.absNorm v.asIdeal) :
    ∃ ϖ ∈ (insert v S).unit K, (v.valuation K).ord (ϖ : K) = 1 := by
  have : IsPrincipalIdealRing ((S \ {v}).integer K) :=
    isPrincipalIdealRing_integer_of_forall_absNorm_le K fun w hw ↦
      ⟨hS w hw, fun h ↦ (hw.trans_lt hv).ne (by rw [Set.mem_singleton_iff.1 h])⟩
  rw [← Set.insert_sdiff_singleton]
  exact (Set.isPrincipal_integerPrimeOverOfNotMem_iff fun h : v ∈ S \ {v} ↦ h.2 rfl).1
    (IsPrincipalIdealRing.principal _)

open _root_.NumberField _root_.NumberField.mixedEmbedding
  _root_.TauCeti.NumberField.mixedEmbedding in
/-- **Small inverse generators of large primes.** Let `d_K` be the threshold of Minkowski's theorem
for the balls `B_t` of the mixed space. If `S` contains every prime of norm at most `d_K` and the
norm of the prime `v` is larger than `d_K`, then `v⁻¹` has an element in the ball `B_t` for
`t = d_K / N(v)` that is a unit away from `S ∪ {v}` of order `-1` at `v`. -/
theorem exists_mem_unit_insert_and_ord_eq_neg_one_of_lt_absNorm {K : Type*} [Field K]
    [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)}
    (hS : ∀ w : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm w.asIdeal : ℝ) ≤ convexBodySumSqConst K → w ∈ S)
    (hv : convexBodySumSqConst K < Ideal.absNorm v.asIdeal) :
    ∃ ϖ ∈ (insert v S).unit K, (v.valuation K).ord (ϖ : K) = -1 ∧
      (ϖ : K) ∈ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹ ∧
      mixedEmbedding K ϖ ∈
        convexBodySumSq 1 (convexBodySumSqConst K / Ideal.absNorm v.asIdeal) := by
  have hq : (0 : ℝ) < Ideal.absNorm v.asIdeal := (convexBodySumSqConst_pos K).trans hv
  obtain ⟨a, hav, ha0, haB⟩ := exists_ne_zero_mem_ideal_mem_convexBodySumSq (ξ := 1)
    (t := convexBodySumSqConst K / Ideal.absNorm v.asIdeal) (v.unitOfPrime K)⁻¹
    (by simp [FractionalIdeal.coeIdeal_absNorm, div_eq_inv_mul])
  rw [Units.val_inv_eq_inv_val, HeightOneSpectrum.coe_unitOfPrime] at hav
  -- the ideal `a v` has norm at most `d_K`
  obtain ⟨J, hJ, hJN⟩ := FractionalIdeal.exists_coeIdeal_eq_spanSingleton_mul_of_mem_inv hav
  have hJle : (Ideal.absNorm J : ℝ) ≤ convexBodySumSqConst K := by
    have hN := norm_le_of_mem_convexBodySumSq (fun _ ↦ one_ne_zero) haB
    rw [norm_eq_norm] at hN
    have hJN' : (Ideal.absNorm J : ℝ) = |Algebra.norm ℚ a| * Ideal.absNorm v.asIdeal := by
      exact_mod_cast hJN
    rw [hJN', ← le_div_iff₀ hq]
    simpa using hN
  have hv0 := FractionalIdeal.coeIdeal_ne_zero (K := K).2 v.ne_bot
  have ha0' : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.2 ha0
  have hJ0 : J ≠ ⊥ := FractionalIdeal.coeIdeal_ne_zero (K := K).1 (hJ ▸ mul_ne_zero ha0' hv0)
  -- so a prime `w` of larger norm does not divide it
  have hord {w : HeightOneSpectrum (𝓞 K)} (hw : convexBodySumSqConst K < Ideal.absNorm w.asIdeal) :
      (w.valuation K).ord a =
        -FractionalIdeal.count K w (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
    have h := (FractionalIdeal.count_coeIdeal_eq_zero_iff (K := K) hJ0).2 fun hdvd ↦
      (hJle.trans_lt hw).not_ge <| by
        exact_mod_cast Nat.le_of_dvd (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.2 (by simpa))
          (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 hdvd))
    rw [hJ, FractionalIdeal.count_mul K w ha0' hv0,
      FractionalIdeal.count_spanSingleton_eq_neg_log_valuation, ← Valuation.ord_def] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨Units.mk0 a ha0, fun w hw ↦ ?_, ?_, hav, haB⟩
  · obtain ⟨hwv, hwS⟩ : w ≠ v ∧ w ∉ S := by simpa using hw
    rw [← Valuation.mem_unitGroup_iff, Valuation.mem_unitGroup_iff_ord_eq_zero, Units.val_mk0,
      hord (not_le.1 fun h ↦ hwS (hS w h)), FractionalIdeal.count_maximal_coprime K w hwv.symm,
      neg_zero]
  · rw [Units.val_mk0, hord hv, FractionalIdeal.count_self]

end TauCeti.NumberField
