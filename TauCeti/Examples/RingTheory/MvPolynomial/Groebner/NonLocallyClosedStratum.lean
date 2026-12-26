/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Comprehensive.Stratum

/-!
# A stratum that is not locally closed

Over a commutative ring `A` with parameters `a, b ∈ A`, consider the ideal `I = (a x + 1, b x + 1)`
of `A[x]`. Its fibre ideal at a prime `p` is the unit ideal exactly when `a - b ∉ p` or `a ∈ p`: if
`a = b ≠ 0` in `κ(p)`, then `x = -1/a` is a common zero, and otherwise there is none. The primes
with this property are those whose fibre ideal has no standard monomials. The results below allow
further variables, with `x` one of them.

For `A = k[a, b]` with `k` a field this set `D(a - b) ∪ V(a, b)` is not locally closed. It contains
the generic point and the origin, but not the generic point of the line `a = b`, which is a
specialization of the first and a generization of the second. So the homogeneity hypothesis of
`MonomialOrder.isLocallyClosed_standardMonomialsStratum` cannot be dropped.

## Main results

* `TauCeti.Examples.NonLocallyClosedStratum.mem_standardMonomialsStratum_empty_iff`: the fibre ideal
  of `(a x + 1, b x + 1)` at `p` has no standard monomials exactly when `a - b ∉ p` or `a ∈ p`.
* `TauCeti.Examples.NonLocallyClosedStratum.not_isLocallyClosed_standardMonomialsStratum_empty`:
  over `k[a, b]`, the set of these primes is not locally closed.

## References

* Antonio Montes and Michael Wibmer, *Gröbner bases for polynomial systems with parameters*,
  J. Symbolic Comput. 45 (2010), 1391-1425.
-/

public section

namespace TauCeti.Examples.NonLocallyClosedStratum

open MvPolynomial MonomialOrder

variable {σ : Type*} (m : MonomialOrder σ) (i : σ)

/-- Over a field, `(α x + 1, β x + 1)` is the unit ideal exactly when `α ≠ β` or `α = 0`. -/
private theorem span_C_mul_X_add_one_eq_top_iff {K : Type*} [Field K] (α β : K) :
    Ideal.span {C α * X i + 1, C β * X i + 1} = (⊤ : Ideal (MvPolynomial σ K)) ↔
      α ≠ β ∨ α = 0 := by
  constructor
  · contrapose!
    rintro ⟨rfl, hα⟩ h
    -- The point with all coordinates `-α⁻¹` is a common zero.
    have hle : Ideal.span {C α * X i + 1, C α * X i + 1} ≤
        RingHom.ker (eval fun _ : σ ↦ -α⁻¹) := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl) <;> simp [RingHom.mem_ker, hα]
    exact RingHom.ker_ne_top _ (top_le_iff.1 (h ▸ hle))
  · rw [Ideal.eq_top_iff_one]
    set J : Ideal (MvPolynomial σ K) := Ideal.span {C α * X i + 1, C β * X i + 1}
    have h1 : C α * X i + 1 ∈ J := Ideal.subset_span (.inl rfl)
    have h2 : C β * X i + 1 ∈ J := Ideal.subset_span (.inr rfl)
    rintro (h | rfl)
    · have hX : C (α - β)⁻¹ * ((C α * X i + 1) - (C β * X i + 1)) = (X i : MvPolynomial σ K) := by
        rw [add_sub_add_right_eq_sub, ← sub_mul, ← C_sub, ← mul_assoc, ← C_mul,
          inv_mul_cancel₀ (sub_ne_zero.2 h), C_1, one_mul]
      have hXJ : X i ∈ J := hX ▸ J.mul_mem_left _ (J.sub_mem h1 h2)
      simpa using J.sub_mem h1 (J.mul_mem_left (C α) hXJ)
    · simpa using h1

/-- The fibre ideal of `(a x + 1, b x + 1)` at `p` has no standard monomials exactly when
`a - b ∉ p` or `a ∈ p`. -/
theorem mem_standardMonomialsStratum_empty_iff {A : Type*} [CommRing A] (a b : A)
    (p : PrimeSpectrum A) :
    p ∈ m.standardMonomialsStratum
        (Ideal.span {C a * X i + 1, C b * X i + 1} : Ideal (MvPolynomial σ A)) ∅ ↔
      a - b ∉ p.asIdeal ∨ a ∈ p.asIdeal := by
  set I : Ideal (MvPolynomial σ A) := Ideal.span {C a * X i + 1, C b * X i + 1}
  have hfib : I.fiberIdeal p = Ideal.span
      {C (algebraMap A p.asIdeal.ResidueField a) * X i + 1,
        C (algebraMap A p.asIdeal.ResidueField b) * X i + 1} := by
    simp [I, Ideal.fiberIdeal_span]
  rw [mem_standardMonomialsStratum, standardMonomials_eq_empty_iff, hfib,
    span_C_mul_X_add_one_eq_top_iff, ← Ideal.algebraMap_residueField_eq_zero (I := p.asIdeal),
    ← Ideal.algebraMap_residueField_eq_zero (I := p.asIdeal), map_sub, sub_eq_zero]

/-- **Homogeneity is needed for the strata to be locally closed.** Over `k[a, b]`, for `k` a field,
the primes at which the fibre ideal of `(a x + 1, b x + 1)` has no standard monomials do not form a
locally closed set. -/
theorem not_isLocallyClosed_standardMonomialsStratum_empty (k : Type*) [Field k] :
    ¬ IsLocallyClosed (m.standardMonomialsStratum
      (Ideal.span {C (X 0) * X i + 1, C (X 1) * X i + 1} :
        Ideal (MvPolynomial σ (MvPolynomial (Fin 2) k))) ∅) := by
  rintro ⟨U, Z, hU, hZ, hS⟩
  -- The generic point `η`, the generic point `ζ` of the line `a = b`, and the origin `o`.
  let η : PrimeSpectrum (MvPolynomial (Fin 2) k) := ⟨⊥, Ideal.isPrime_bot⟩
  let ζ : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
    ⟨RingHom.ker (eval₂Hom Polynomial.C fun _ : Fin 2 ↦ (Polynomial.X : Polynomial k)),
      RingHom.ker_isPrime _⟩
  let o : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
    ⟨RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k), RingHom.ker_isPrime _⟩
  have hζo : ζ ≤ o := fun f hf ↦ by
    have h : (Polynomial.constantCoeff.comp
        (eval₂Hom Polynomial.C fun _ : Fin 2 ↦ (Polynomial.X : Polynomial k))) =
        (constantCoeff : MvPolynomial (Fin 2) k →+* k) := by
      ext <;> simp
    refine RingHom.mem_ker.2 ?_
    rw [← h, RingHom.comp_apply, RingHom.mem_ker.1 hf, map_zero]
  have hη : η ∈ U ∩ Z := hS ▸ (mem_standardMonomialsStratum_empty_iff m i _ _ η).2 (.inl fun h ↦ by
    exact zero_ne_one (X_injective (sub_eq_zero.1 (Ideal.mem_bot.1 h))))
  have ho : o ∈ U ∩ Z := hS ▸ (mem_standardMonomialsStratum_empty_iff m i _ _ o).2 (.inr (by
    simp [o]))
  have hζ : ζ ∈ U ∩ Z :=
    ⟨((PrimeSpectrum.le_iff_specializes _ _).1 hζo).mem_open hU ho.1,
      ((PrimeSpectrum.le_iff_specializes η ζ).1 bot_le).mem_closed hZ hη.2⟩
  rw [← hS, mem_standardMonomialsStratum_empty_iff] at hζ
  simp [ζ] at hζ

end TauCeti.Examples.NonLocallyClosedStratum
