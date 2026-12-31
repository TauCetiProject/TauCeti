/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Comprehensive.Homogenization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# The canonical strata of `(a x + 1, b x + 1)`

Let `A` be a commutative ring with elements `a, b` such that `a - b` is prime and does not divide
`a`, for instance `A = k[a, b]` for a field `k`. We compute the strata
`MonomialOrder.truncatedLeadingExponentsStratum` of the ideal `I = (a x + 1, b x + 1)`, where `x`
may be one of several variables. There are at most three of them, and exactly three for
`A = k[a, b]`. The description of the second stratum holds for all `a, b` in any commutative ring;
the hypotheses on `a - b` are used for the first and the third.

* On `D(a - b)` the fibre ideal is the unit ideal, and the constant `a - b ∈ I` shows this in total
  degree `0`.
* On `V(a - b) ∩ D(a)` the fibre ideal is `(a x + 1)`, with leading exponent that of `x`.
* On `V(a, b)` the fibre ideal is again the unit ideal, but the element `1` of the fibre is the
  specialization of an element of `I` of total degree `1`, and not of one of total degree `0`.

The leading exponents of the fibre ideals do not distinguish the first and the third stratum. For
`A = k[a, b]` their union `D(a - b) ∪ V(a, b)` is not locally closed (see
`TauCeti.Examples.NonLocallyClosedStratum.not_isLocallyClosed_standardMonomialsStratum_empty`).

## Main results

In the namespace `TauCeti.Examples.TruncatedLeadingExponentsStratum`:

* `truncatedLeadingExponentsStratum_eq_setOf_sub_notMem`,
  `truncatedLeadingExponentsStratum_eq_setOf_sub_mem_and_notMem` and
  `truncatedLeadingExponentsStratum_eq_setOf_mem_and_mem`: the three strata.

## References

* Antonio Montes and Michael Wibmer, *Gröbner bases for polynomial systems with parameters*,
  J. Symbolic Comput. 45 (2010), 1391-1425.
-/

public section

namespace TauCeti.Examples.TruncatedLeadingExponentsStratum

open MvPolynomial MonomialOrder

variable {σ A : Type*} [CommRing A] (m : MonomialOrder σ) (i : σ) {a b : A} {p : PrimeSpectrum A}

/-- The ideal `(a x + 1, b x + 1)`, where `x` is the variable `X i`. -/
local notation "J" => (Ideal.span {C a * X i + 1, C b * X i + 1} : Ideal (MvPolynomial σ A))

/-- The multiple of `a x + 1` by a monomial `X^c` has total degree at most `|c| + 1`. -/
private theorem totalDegree_monomial_mul_le (c : σ →₀ ℕ) :
    (monomial c 1 * (C a * X i + 1)).totalDegree ≤ c.degree + 1 := by
  refine (totalDegree_mul _ _).trans (add_le_add (totalDegree_monomial_le _ _) ?_)
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  exact (totalDegree_mul _ _).trans (by simp)

private theorem monomial_mul_mem (c : σ →₀ ℕ) : monomial c 1 * (C a * X i + 1) ∈ J :=
  Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl rfl))

/-- On `D(a - b)` every exponent of total degree at most `d` is a leading exponent. -/
private theorem truncatedLeadingExponents_of_sub_notMem (h : a - b ∉ p.asIdeal) :
    m.truncatedLeadingExponents J p = fun d ↦ {c | c.degree ≤ d} := by
  ext d c
  refine ⟨degree_le_of_mem_truncatedLeadingExponents, fun hc ↦
    mem_truncatedLeadingExponents.2 ⟨monomial c (a - b), ?_,
      (totalDegree_monomial_le _ _).trans hc, ?_⟩⟩
  · have hab : (C (a - b) : MvPolynomial σ A) =
        C a * (C b * X i + 1) - C b * (C a * X i + 1) := by
      rw [C_sub]
      ring
    rw [← mul_one (a - b), ← C_mul_monomial, hab]
    exact Ideal.mul_mem_right _ _ (Ideal.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr rfl)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl rfl))))
  · classical
    have h0 : algebraMap A p.asIdeal.ResidueField (a - b) ≠ 0 :=
      fun h0 ↦ h (Ideal.algebraMap_residueField_eq_zero.1 h0)
    rw [map_monomial, m.degree_monomial, ite_eq_right h0]
    exact ⟨mt monomial_eq_zero.1 h0, rfl⟩

/-- On `V(a - b) ∩ D(a)` the leading exponents are the multiples of the exponent of `x`. -/
private theorem truncatedLeadingExponents_of_notMem (h : a - b ∈ p.asIdeal) (ha : a ∉ p.asIdeal) :
    m.truncatedLeadingExponents J p = fun d ↦ {c | c i ≠ 0 ∧ c.degree ≤ d} := by
  set φ := algebraMap A p.asIdeal.ResidueField
  have hα : φ a ≠ 0 := fun h0 ↦ ha (Ideal.algebraMap_residueField_eq_zero.1 h0)
  have hαβ : φ b = φ a := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact Ideal.algebraMap_residueField_eq_zero.2 h
  -- The specialization of `a x + 1` is `φ a` times the monic polynomial `x + (φ a)⁻¹`.
  have hx : map φ (C a * X i + 1) = C (φ a) * (X i + C (φ a)⁻¹) := by
    rw [mul_add, ← C_mul, mul_inv_cancel₀ hα]
    simp
  have hdeg (g : MvPolynomial σ p.asIdeal.ResidueField) (hg : g ≠ 0) :
      m.degree (g * map φ (C a * X i + 1)) = m.degree g + Finsupp.single i 1 := by
    have h1 : X i + C (φ a)⁻¹ ≠ 0 := (m.monic_X_add_C i _).ne_zero
    rw [hx, m.degree_mul hg (mul_ne_zero (C_ne_zero.2 hα) h1),
      m.degree_mul (C_ne_zero.2 hα) h1, m.degree_C, zero_add, m.degree_X_add_C]
  have hx0 : map φ (C a * X i + 1) ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (C_ne_zero.2 hα) (m.monic_X_add_C i _).ne_zero
  ext d c
  refine ⟨fun hc ↦ ⟨?_, degree_le_of_mem_truncatedLeadingExponents hc⟩, fun ⟨hci, hc⟩ ↦ ?_⟩
  · obtain ⟨f, hf, -, hf0, rfl⟩ := mem_truncatedLeadingExponents.1 hc
    have hfp := Ideal.map_mem_fiberIdeal _ p hf
    have hb : map φ (C b * X i + 1) = map φ (C a * X i + 1) := by simp [hαβ]
    rw [Ideal.fiberIdeal_span, Set.image_pair, hb, Set.pair_eq_singleton,
      Ideal.mem_span_singleton'] at hfp
    obtain ⟨g, hg⟩ := hfp
    rw [← hg, hdeg g (by rintro rfl; exact hf0 (by rw [← hg, zero_mul]))]
    simp
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + Finsupp.single i 1 :=
      ⟨c - Finsupp.single i 1, (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hci))).symm⟩
    have h1 : (monomial c' 1 : MvPolynomial σ p.asIdeal.ResidueField) ≠ 0 := by simp
    classical
    refine mem_truncatedLeadingExponents.2 ⟨_, monomial_mul_mem i c',
      (totalDegree_monomial_mul_le i c').trans (by simpa using hc), ?_⟩
    rw [map_mul, map_monomial, map_one]
    refine ⟨mul_ne_zero h1 hx0, ?_⟩
    rw [hdeg _ h1, m.degree_monomial, ite_eq_right one_ne_zero]

/-- Let `f ∈ I` have total degree at most `d`. If `a - b` is prime and does not divide `a`, then the
coefficients of `f` in degree `d` are multiples of `a` modulo `a - b`. -/
private theorem coeff_mem_span_of_degree_eq (hab : Prime (a - b)) (hdvd : ¬ a - b ∣ a)
    {f : MvPolynomial σ A} (hf : f ∈ J) {c : σ →₀ ℕ} (hfc : f.totalDegree ≤ c.degree) :
    f.coeff c ∈ Ideal.span {a, a - b} := by
  classical
  -- Modulo `a - b` the polynomial `f` is a multiple `g (a x + 1)`, over a domain.
  set π := Ideal.Quotient.mk (Ideal.span {a - b})
  have : (Ideal.span {a - b}).IsPrime := (Ideal.span_singleton_prime hab.ne_zero).2 hab
  have hπa : π a ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hπb : π b = π a := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)).symm
  obtain ⟨g, hg⟩ : ∃ g, g * (C (π a) * X i + 1) = map π f := by
    have := Ideal.mem_map_of_mem (map π) hf
    simpa [Ideal.map_span, Set.image_pair, hπb, Ideal.mem_span_singleton'] using this
  -- Total degrees add, so `g` has total degree less than `|c|`.
  have hgc : g.coeff c = 0 := by
    obtain rfl | hg0 := eq_or_ne g 0
    · simp
    have h1 : 1 ≤ (C (π a) * X i + 1 : MvPolynomial σ _).totalDegree := by
      refine (Finsupp.degree_single i 1).symm.le.trans (le_totalDegree ?_)
      simpa [coeff_one] using hπa
    have h2 := totalDegree_map_le π f
    rw [← hg, totalDegree_mul_of_isDomain hg0 (by rintro h; simp [h] at h1)] at h2
    refine coeff_eq_zero_of_totalDegree_lt ?_
    rw [← Finsupp.degree_apply]
    omega
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((g * X i).coeff c)
  have hfr : f.coeff c - a * r ∈ Ideal.span {a - b} := by
    refine Ideal.Quotient.eq.1 ?_
    have hg' : map π f = C (π a) * (g * X i) + g := by
      rw [← hg]
      ring
    rw [← coeff_map, hg', map_mul, hr]
    simp [hgc, π]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hfr
  exact Ideal.mem_span_pair.2 ⟨r, s, by rw [hs]; ring⟩

/-- On `V(a)` every exponent of total degree less than `d` is a leading exponent. -/
private theorem mem_truncatedLeadingExponents_of_degree_lt (ha : a ∈ p.asIdeal) {c : σ →₀ ℕ} {d : ℕ}
    (hc : c.degree < d) : c ∈ m.truncatedLeadingExponents J p d := by
  classical
  refine mem_truncatedLeadingExponents.2 ⟨_, monomial_mul_mem i c,
    (totalDegree_monomial_mul_le i c).trans hc, ?_⟩
  have h1 : map (algebraMap A p.asIdeal.ResidueField) (monomial c 1 * (C a * X i + 1)) =
      monomial c 1 := by
    simp [Ideal.algebraMap_residueField_eq_zero.2 ha]
  rw [h1, m.degree_monomial, ite_eq_right one_ne_zero]
  simp

/-- On `V(a, b)` every exponent of total degree less than `d` is a leading exponent, but none of
total degree `d`. -/
private theorem truncatedLeadingExponents_of_mem (hab : Prime (a - b)) (hdvd : ¬ a - b ∣ a)
    (ha : a ∈ p.asIdeal) (hb : b ∈ p.asIdeal) :
    m.truncatedLeadingExponents J p = fun d ↦ {c | c.degree < d} := by
  ext d c
  refine ⟨fun hc ↦ (degree_le_of_mem_truncatedLeadingExponents hc).lt_of_ne fun hcd ↦ ?_,
    mem_truncatedLeadingExponents_of_degree_lt m i ha⟩
  obtain ⟨f, hf, hfd, hf0, rfl⟩ := mem_truncatedLeadingExponents.1 hc
  refine mem_support_iff.1 (m.degree_mem_support hf0) ?_
  rw [coeff_map]
  refine Ideal.algebraMap_residueField_eq_zero.2 (Ideal.span_le.2 ?_
    (coeff_mem_span_of_degree_eq i hab hdvd hf (hfd.trans_eq hcd.symm)))
  rintro _ (rfl | rfl)
  exacts [ha, p.asIdeal.sub_mem ha hb]

/-- The three families of leading exponents are pairwise different. -/
private theorem families_ne :
    (fun d ↦ {c : σ →₀ ℕ | c.degree ≤ d}) ≠ (fun d ↦ {c | c i ≠ 0 ∧ c.degree ≤ d}) ∧
      (fun d ↦ {c : σ →₀ ℕ | c.degree ≤ d}) ≠ (fun d ↦ {c | c.degree < d}) ∧
        (fun d ↦ {c : σ →₀ ℕ | c i ≠ 0 ∧ c.degree ≤ d}) ≠ (fun d ↦ {c | c.degree < d}) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using Set.ext_iff.1 (congrFun h 0) 0
  · simpa using Set.ext_iff.1 (congrFun h 0) 0
  · simpa using Set.ext_iff.1 (congrFun h 1) 0

/-- **The first stratum of `(a x + 1, b x + 1)`** is `D(a - b)`. There every monomial of degree at
most `d` leads the specialization of an element of total degree at most `d`. -/
theorem truncatedLeadingExponentsStratum_eq_setOf_sub_notMem (hab : Prime (a - b))
    (hdvd : ¬ a - b ∣ a) :
    m.truncatedLeadingExponentsStratum J (fun d ↦ {c | c.degree ≤ d}) =
      {p | a - b ∉ p.asIdeal} := by
  obtain ⟨h₁, h₂, -⟩ := families_ne i
  ext p
  rw [mem_truncatedLeadingExponentsStratum, Set.mem_ofPred]
  refine ⟨fun h hp ↦ ?_, truncatedLeadingExponents_of_sub_notMem m i⟩
  by_cases ha : a ∈ p.asIdeal
  · rw [truncatedLeadingExponents_of_mem m i hab hdvd ha
      ((Submodule.sub_mem_iff_right _ ha).1 hp)] at h
    exact h₂ h.symm
  · rw [truncatedLeadingExponents_of_notMem m i hp ha] at h
    exact h₁ h.symm

/-- **The second stratum of `(a x + 1, b x + 1)`** is `V(a - b) ∩ D(a)`. There the leading exponents
are those of the multiples of `x`. This holds for all `a, b` in any commutative ring. -/
theorem truncatedLeadingExponentsStratum_eq_setOf_sub_mem_and_notMem :
    m.truncatedLeadingExponentsStratum J (fun d ↦ {c | c i ≠ 0 ∧ c.degree ≤ d}) =
      {p | a - b ∈ p.asIdeal ∧ a ∉ p.asIdeal} := by
  obtain ⟨h₁, -, -⟩ := families_ne i
  ext p
  rw [mem_truncatedLeadingExponentsStratum, Set.mem_ofPred]
  refine ⟨fun h ↦ ?_, fun h ↦ truncatedLeadingExponents_of_notMem m i h.1 h.2⟩
  have hp : a - b ∈ p.asIdeal := by
    by_contra hp
    rw [truncatedLeadingExponents_of_sub_notMem m i hp] at h
    exact h₁ h
  refine ⟨hp, fun ha ↦ ?_⟩
  -- If `a ∈ p`, then the exponent `0`, which is not one of a multiple of `x`, occurs in degree `1`.
  have h0 := mem_truncatedLeadingExponents_of_degree_lt (b := b) m i ha (c := 0) (d := 1) (by simp)
  rw [h] at h0
  exact h0.1 rfl

/-- **The third stratum of `(a x + 1, b x + 1)`** is `V(a, b)`. There every monomial of degree
less than `d`, but none of degree `d`, leads the specialization of an element of total degree at
most `d`. -/
theorem truncatedLeadingExponentsStratum_eq_setOf_mem_and_mem (hab : Prime (a - b))
    (hdvd : ¬ a - b ∣ a) :
    m.truncatedLeadingExponentsStratum J (fun d ↦ {c | c.degree < d}) =
      {p | a ∈ p.asIdeal ∧ b ∈ p.asIdeal} := by
  obtain ⟨-, h₂, h₃⟩ := families_ne i
  ext p
  rw [mem_truncatedLeadingExponentsStratum, Set.mem_ofPred]
  refine ⟨fun h ↦ ?_, fun h ↦ truncatedLeadingExponents_of_mem m i hab hdvd h.1 h.2⟩
  have hp : a - b ∈ p.asIdeal := by
    by_contra hp
    rw [truncatedLeadingExponents_of_sub_notMem m i hp] at h
    exact h₂ h
  have ha : a ∈ p.asIdeal := by
    by_contra ha
    rw [truncatedLeadingExponents_of_notMem m i hp ha] at h
    exact h₃ h
  exact ⟨ha, (Submodule.sub_mem_iff_right _ ha).1 hp⟩

/-- The hypotheses hold for the two variables of `k[a, b]`, for `k` a field. -/
example (k : Type*) [Field k] :
    Prime (X 0 - X 1 : MvPolynomial (Fin 2) k) ∧ ¬ (X 0 - X 1 : MvPolynomial (Fin 2) k) ∣ X 0 :=
  ⟨prime_X_sub_X zero_ne_one, fun h ↦ mk_X_ne_zero (0 : Fin 2) 1 <|
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩

end TauCeti.Examples.TruncatedLeadingExponentsStratum
