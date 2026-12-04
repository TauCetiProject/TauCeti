/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.QuadraticGalois
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# Rational primes represented by the norm of an order

Away from the conductor, a rational prime splits completely in a quadratic order's ring class
field precisely when it is unramified there and is the absolute norm of an element of the order.
For imaginary quadratic orders the field norm is nonnegative. Primes outside the index of
the order and the discriminant of the base field therefore satisfy the signed norm criterion
used in Cox's proof of Theorem 11.1(ii).

## References

* D. A. Cox, *Primes of the Form x² + ny²*, Theorem 9.4 and equation (11.28).
* [SmwYin/XYin, the two splitting criteria](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/ClassField.lean#L124-L158).
-/

public section

open NumberField Module Ideal Filter
open scoped NumberField

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields

variable {K : Type} [Field K] [NumberField K] (O : NumberFieldOrder K) {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- A completely split rational prime away from the index of an order occurs as the absolute
norm of an element of the order. -/
theorem exists_natAbs_norm_eq_of_ncard_primesOver_ringClassField_eq_finrank
    (hc : ¬ p ∣ O.index)
    (hs : ((span {(p : ℤ)}).primesOver (𝓞 (ringClassField O))).ncard =
      finrank ℚ (ringClassField O)) :
    ∃ α ∈ O.toRingOfIntegers, (Algebra.norm ℤ α).natAbs = p := by
  by_cases hp : p = 0
  · subst p
    exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨Q, hQ, hQp⟩ := Set.nonempty_of_ncard_ne_zero (hs.trans_ne finrank_pos.ne')
  have : Fact p.Prime := ⟨Nat.prime_iff_prime_int.mpr <|
    (span_singleton_prime (Nat.cast_ne_zero.mpr hp)).mp (isPrime_of_liesOver Q _)⟩
  obtain ⟨P, hP, hPp, _⟩ := TauCeti.exists_isPrime_and_absNorm_eq_of_ncard_primesOver_eq_finrank hs
  let q := P.under (𝓞 K)
  let J : integralIdealsPrimeTo O.conductorModulus :=
    ⟨q, O.mem_integralIdealsPrimeTo_conductorModulus_of_liesOver_span_natPrime hc q⟩
  have hf := (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (span {(p : ℤ)}) P (by rwa [NumberField.RingOfIntegers.rank])).2
  obtain ⟨hq, hrel⟩ := mul_eq_one.mp ((inertiaDeg_tower q P).symm.trans hf)
  obtain ⟨α, hα, hgen⟩ := (O.picClass_eq_one_iff J).mp
    ((inertiaDeg_eq_one_iff_picClass_eq_one O J P).mp hrel)
  refine ⟨α, hα, ?_⟩
  -- The underlying ideal of the conductor-coprime representative `J` is `q`.
  change q = span {α} at hgen
  rw [← absNorm_span_singleton, ← hgen, ← pow_inertiaDeg p q, hq, pow_one]

/-- If the ring class field is Galois over the rationals, a prime away from the index splits
completely in it iff it is unramified and is the absolute norm of an element of the order. -/
theorem
    ncard_primesOver_ringClassField_eq_finrank_iff_ramificationIdxIn_eq_one_and_exists_natAbs_norm
    [IsGalois ℚ (ringClassField O)] (hc : ¬ p ∣ O.index) :
    ((span {(p : ℤ)}).primesOver (𝓞 (ringClassField O))).ncard = finrank ℚ (ringClassField O) ↔
      (span {(p : ℤ)}).ramificationIdxIn (𝓞 (ringClassField O)) = 1 ∧
        ∃ α ∈ O.toRingOfIntegers, (Algebra.norm ℤ α).natAbs = p := by
  have h := NumberField.ncard_primesOver_eq_finrank_iff (ringClassField O) p
  refine ⟨fun hs ↦ ⟨(h.mp hs).1, exists_natAbs_norm_eq_of_ncard_primesOver_ringClassField_eq_finrank
    O hc hs⟩, ?_⟩
  rintro ⟨he, α, hα, hN⟩
  let q : Ideal (𝓞 K) := span {α}
  have hq : q.absNorm = p := (absNorm_span_singleton _).trans hN
  have hprime : q.IsPrime := isPrime_of_irreducible_absNorm (hq ▸ (Fact.out : p.Prime))
  have : q.LiesOver (span {(p : ℤ)}) :=
    ⟨by simpa [hq, Ideal.under_def] using Ideal.span_singleton_absNorm (I := q) (hq ▸ Fact.out)⟩
  let J : integralIdealsPrimeTo O.conductorModulus :=
    ⟨q, O.mem_integralIdealsPrimeTo_conductorModulus_of_liesOver_span_natPrime hc q⟩
  have : q.IsMaximal := IsMaximal.of_liesOver_isMaximal q (span {(p : ℤ)})
  obtain ⟨⟨P, hP, hPq⟩⟩ := nonempty_primesOver (S := 𝓞 (ringClassField O)) q
  have : P.LiesOver (span {(p : ℤ)}) := LiesOver.trans P q _
  have hrel := (inertiaDeg_eq_one_iff_picClass_eq_one O J P).mpr
    ((O.picClass_eq_one_iff J).mpr ⟨α, hα, rfl⟩)
  have hdeg : q.inertiaDeg ℤ = 1 := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    simpa only [pow_one] using (pow_inertiaDeg p q).trans hq
  refine h.mpr ⟨he, ?_⟩
  rw [inertiaDegIn_eq_inertiaDeg _ P (Gal(ringClassField O/ℚ)), inertiaDeg_tower q P,
    hdeg, hrel, one_mul]

/-- In a totally complex number field with ring class field Galois over the rationals, the
signed norm detects completely split primes away from the index and the discriminant. -/
theorem ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm_of_isGalois
    [IsTotallyComplex K] [IsGalois ℚ (ringClassField O)]
    (hc : ¬ p ∣ O.index)
    (hd : ¬ (p : ℤ) ∣ discr K) :
    ((span {(p : ℤ)}).primesOver (𝓞 (ringClassField O))).ncard = finrank ℚ (ringClassField O) ↔
      ∃ α ∈ O.toRingOfIntegers, Algebra.norm ℤ α = (p : ℤ) := by
  have hu := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp
    (Fact.out : p.Prime))).mp hd
  obtain ⟨⟨P, hP, hPp⟩⟩ := nonempty_primesOver (S := 𝓞 (ringClassField O)) (span {(p : ℤ)})
  have he : (span {(p : ℤ)}).ramificationIdxIn (𝓞 (ringClassField O)) = 1 := by
    rw [ramificationIdxIn_eq_ramificationIdx _ P (Gal(ringClassField O/ℚ))]
    let q := P.under (𝓞 K)
    obtain ⟨hne, hcop⟩ := O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp
      (O.mem_integralIdealsPrimeTo_conductorModulus_of_liesOver_span_natPrime hc q)
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨q, inferInstance, hne⟩
    have hvc : ¬ v.asIdeal ∣ O.conductor := fun h ↦
      (inferInstance : q.IsPrime).ne_top ((sup_eq_left.mpr (Ideal.dvd_iff_le.mp h)).symm.trans hcop)
    have := isUnramifiedAt_ringClassField O hvc P
    rw [ramificationIdx_tower q P,
      hu.ramificationIdx_eq_one (inferInstance : q.LiesOver (span {(p : ℤ)})),
      P.ramificationIdx_eq_one (𝓞 K), one_mul]
  rw [ncard_primesOver_ringClassField_eq_finrank_iff_ramificationIdxIn_eq_one_and_exists_natAbs_norm
    O hc, and_iff_right he]
  exact exists_congr fun α ↦ and_congr_right fun _ ↦ by
    rw [← Nat.cast_inj (R := ℤ),
      Int.natAbs_of_nonneg (RingOfIntegers.norm_nonneg_of_isTotallyComplex α)]

/-- **Cox's norm criterion.** A rational prime outside the discriminant of an imaginary
quadratic field and the index of its order splits completely in the ring class field iff it is
the norm of an element of the order. -/
theorem ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (hc : ¬ p ∣ O.index)
    (hd : ¬ (p : ℤ) ∣ discr K) :
    ((span {(p : ℤ)}).primesOver (𝓞 (ringClassField O))).ncard = finrank ℚ (ringClassField O) ↔
      ∃ α ∈ O.toRingOfIntegers, Algebra.norm ℤ α = (p : ℤ) := by
  let := isGalois_ringClassField_of_finrank_eq_two O hK
  exact ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm_of_isGalois O hc hd

/-- For all but finitely many rational primes, complete splitting in the ring class field
of an order in a totally complex field is equivalent to representation by its element norm,
provided the ring class field is Galois over the rationals. -/
theorem eventually_ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm_of_isGalois
    [IsTotallyComplex K] [IsGalois ℚ (ringClassField O)] :
    ∀ᶠ p : ℕ in cofinite, p.Prime →
      (((span {(p : ℤ)}).primesOver (𝓞 (ringClassField O))).ncard = finrank ℚ (ringClassField O) ↔
        ∃ α ∈ O.toRingOfIntegers, Algebra.norm ℤ α = (p : ℤ)) := by
  filter_upwards [O.index.divisors.finite_toSet.compl_mem_cofinite,
    (NumberField.finite_ramifiedPrimes (K := K)).compl_mem_cofinite] with p hindex hunr hp
  have : Fact p.Prime := ⟨hp⟩
  apply ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm_of_isGalois O
  · exact fun hd ↦ hindex (Nat.mem_divisors.mpr ⟨hd, O.index_ne_zero⟩)
  · exact fun hd ↦ hunr ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mpr hd)

/-- For all but finitely many rational primes, complete splitting in the ring class field
of an imaginary quadratic order is equivalent to representation by its element norm. -/
theorem eventually_ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) :
    ∀ᶠ p : ℕ in cofinite, p.Prime →
      (((span {(p : ℤ)}).primesOver (𝓞 (ringClassField O))).ncard = finrank ℚ (ringClassField O) ↔
        ∃ α ∈ O.toRingOfIntegers, Algebra.norm ℤ α = (p : ℤ)) := by
  let := isGalois_ringClassField_of_finrank_eq_two O hK
  exact eventually_ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm_of_isGalois O

end TauCeti.ClassFieldTheory
