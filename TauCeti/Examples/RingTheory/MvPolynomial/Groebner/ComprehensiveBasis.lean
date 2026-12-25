/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Comprehensive.Basis

/-!
# The comprehensive Gröbner basis `{a x, b x}`

Over a commutative ring `A` with parameters `a, b ∈ A`, consider the ideal `I = (a x, b x)` of
`A[x]`. At a prime `p` of `A` where `a` or `b` does not vanish, the fibre ideal is `(x)`; where
both vanish, it is zero. In either case the specializations of `a x` and `b x` form a Gröbner
basis of the fibre ideal, so `{a x, b x}` is a comprehensive Gröbner basis of `I`, for every
monomial order.

A comprehensive Gröbner basis cannot in general be chosen to specialize to the reduced Gröbner
bases of the fibres. For `A = k[a, b]` over a domain `k`, the reduced Gröbner basis of the fibre
ideal at every prime outside `V(a, b)` is `{x}`. Yet no element of `I` specializes to `x` at all
these primes: at the generic point the specialization map is injective, so such an element would
have `x`-coefficient `1`, whereas all coefficients of elements of `I` lie in the ideal `(a, b)`.

## Main results

* `TauCeti.isComprehensiveGroebnerBasis_C_mul_X_pair`: `{a x, b x}` is a comprehensive Gröbner
  basis of `(a x, b x)` over every commutative ring.
* `TauCeti.isReducedGroebnerBasis_fiberIdeal_span_C_mul_X_pair_of_notMem_zeroLocus` and
  `TauCeti.isReducedGroebnerBasis_empty_fiberIdeal_span_C_mul_X_pair_of_mem_zeroLocus`: the
  reduced Gröbner basis of the fibre ideal is `{x}` off `V(a, b)` and empty on `V(a, b)`.
* `TauCeti.not_exists_mem_forall_map_residueField_eq_X`: over `k[a, b]`, no element of
  `(a x, b x)` specializes to `x` at every prime outside `V(a, b)`.

## References

* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834 (arXiv:math/0608019v1).
-/

public section

namespace TauCeti

open MvPolynomial MonomialOrder

variable {σ : Type*} (m : MonomialOrder σ)

/-- Over a field, if `α ≠ 0` then the ideal `(α x, β x)` is `(x)`. -/
private theorem span_C_mul_X_pair_eq_span_X {K : Type*} [Field K] {α : K} (β : K) (hα : α ≠ 0)
    (i : σ) : Ideal.span {C α * X i, C β * X i} = Ideal.span {(X i : MvPolynomial σ K)} := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ (rfl | rfl) <;> exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rintro _ rfl
    -- `x = α⁻¹ (α x)`.
    have h := Ideal.mul_mem_left _ (C α⁻¹)
      (Ideal.subset_span (Set.mem_insert (C α * X i) {C β * X i}))
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hα, C_1, one_mul] at h

/-- Over a field, if `α ≠ 0` then `{α x, β x}` is a Gröbner basis of the ideal it generates. -/
private theorem isGroebnerBasis_C_mul_X_pair_of_ne_zero {K : Type*} [Field K] {α : K} (β : K)
    (hα : α ≠ 0) (i : σ) :
    m.IsGroebnerBasis {C α * X i, C β * X i} (Ideal.span {C α * X i, C β * X i}) := by
  -- Both `(α x, β x)` and `(α x)` are the ideal `(x)`.
  have hspan : Ideal.span {C α * X i, C β * X i} = Ideal.span {C α * X i} := by
    rw [span_C_mul_X_pair_eq_span_X β hα, ← span_C_mul_X_pair_eq_span_X α hα,
      Set.pair_eq_singleton]
  have hle : ({C α * X i, C β * X i} : Set (MvPolynomial σ K)) ⊆ Ideal.span {C α * X i} :=
    hspan ▸ Ideal.subset_span
  rw [hspan]
  refine (m.isGroebnerBasis_singleton ?_).mono (by simp) hle
  rw [C_mul_X_eq_monomial, leadingCoeff_monomial]
  exact mem_nonZeroDivisors_of_ne_zero hα

variable {A : Type*} [CommRing A] (a b : A) (i : σ)

/-- The fibre ideal of `(a x, b x)` at `p` is `(a(p) x, b(p) x)`. -/
private theorem fiberIdeal_span_C_mul_X_pair (p : PrimeSpectrum A) :
    (Ideal.span {C a * X i, C b * X i}).fiberIdeal p =
      Ideal.span {C (algebraMap A p.asIdeal.ResidueField a) * X i,
        C (algebraMap A p.asIdeal.ResidueField b) * X i} := by
  rw [Ideal.fiberIdeal_span, Set.image_pair]
  simp only [map_mul, map_C, map_X]

/-- **The comprehensive Gröbner basis `{a x, b x}`.** For parameters `a, b` in a commutative ring
`A` and a variable `x`, the set `{a x, b x}` is a comprehensive Gröbner basis of the ideal
`(a x, b x)` of `A[σ]`, for every monomial order. -/
theorem isComprehensiveGroebnerBasis_C_mul_X_pair :
    m.IsComprehensiveGroebnerBasis {C a * X i, C b * X i} (Ideal.span {C a * X i, C b * X i}) := by
  refine isComprehensiveGroebnerBasis_iff.2 ⟨Ideal.subset_span, fun p ↦ ?_⟩
  rw [fiberIdeal_span_C_mul_X_pair, Set.image_pair]
  simp only [map_mul, map_C, map_X]
  by_cases ha : algebraMap A p.asIdeal.ResidueField a = 0
  · by_cases hb : algebraMap A p.asIdeal.ResidueField b = 0
    · -- Both parameters vanish at `p`, and the fibre ideal is zero.
      have h0 : ({0} : Set (MvPolynomial σ p.asIdeal.ResidueField)) =
          ((⊥ : Ideal (MvPolynomial σ p.asIdeal.ResidueField)) : Set _) :=
        Submodule.bot_coe.symm
      rw [ha, hb, C_0, zero_mul, Set.pair_eq_singleton, Ideal.span_singleton_zero, h0]
      exact isGroebnerBasis_self _
    · rw [Set.pair_comm]
      exact isGroebnerBasis_C_mul_X_pair_of_ne_zero m _ hb i
  · exact isGroebnerBasis_C_mul_X_pair_of_ne_zero m _ ha i

/-- **The fibres of `(a x, b x)` off `V(a, b)`.** At every prime `p` outside `V(a, b)`, the set
`{x}` is the reduced Gröbner basis of the fibre ideal of `(a x, b x)`. -/
theorem isReducedGroebnerBasis_fiberIdeal_span_C_mul_X_pair_of_notMem_zeroLocus
    {p : PrimeSpectrum A} (hp : p ∉ PrimeSpectrum.zeroLocus {a, b}) :
    m.IsReducedGroebnerBasis {X i} ((Ideal.span {C a * X i, C b * X i}).fiberIdeal p) := by
  have hab : algebraMap A p.asIdeal.ResidueField a ≠ 0 ∨
      algebraMap A p.asIdeal.ResidueField b ≠ 0 := by
    simpa [PrimeSpectrum.mem_zeroLocus, Set.insert_subset_iff,
      Ideal.algebraMap_residueField_eq_zero, or_iff_not_imp_left] using hp
  have hfib : (Ideal.span {C a * X i, C b * X i}).fiberIdeal p = Ideal.span {X i} := by
    rw [fiberIdeal_span_C_mul_X_pair]
    rcases hab with ha | hb
    · exact span_C_mul_X_pair_eq_span_X _ ha i
    · rw [Set.pair_comm]
      exact span_C_mul_X_pair_eq_span_X _ hb i
  rw [hfib]
  refine ⟨m.isGroebnerBasis_singleton ?_, by simp [X_ne_zero], by simp, by simp⟩
  rw [leadingCoeff_X]
  exact one_mem _

/-- **The fibres of `(a x, b x)` on `V(a, b)`.** At every prime `p` of `V(a, b)`, the fibre ideal
of `(a x, b x)` is zero, so its reduced Gröbner basis is empty. -/
theorem isReducedGroebnerBasis_empty_fiberIdeal_span_C_mul_X_pair_of_mem_zeroLocus
    {p : PrimeSpectrum A} (hp : p ∈ PrimeSpectrum.zeroLocus {a, b}) :
    m.IsReducedGroebnerBasis ∅ ((Ideal.span {C a * X i, C b * X i}).fiberIdeal p) := by
  simp only [PrimeSpectrum.mem_zeroLocus, Set.insert_subset_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, ← Ideal.algebraMap_residueField_eq_zero] at hp
  rw [fiberIdeal_span_C_mul_X_pair, hp.1, hp.2, C_0, zero_mul, Set.pair_eq_singleton,
    Ideal.span_singleton_zero]
  exact isReducedGroebnerBasis_empty m

/-- **No element of `(a x, b x)` specializes to `x` off `V(a, b)`.** Over the parameter ring
`k[a, b]` for a domain `k`, with `a = X 0` and `b = X 1`, no element of the ideal `(a x, b x)` of
`k[a, b][x]` specializes to `x` at every prime outside `V(a, b)`, although `{x}` is the reduced
Gröbner basis of the fibre ideal at each of these primes
(`TauCeti.isReducedGroebnerBasis_fiberIdeal_span_C_mul_X_pair_of_notMem_zeroLocus`). -/
theorem not_exists_mem_forall_map_residueField_eq_X {k : Type*} [CommRing k] [IsDomain k] :
    ¬ ∃ g ∈ Ideal.span {C (X 0) * X (), C (X 1) * X ()},
      ∀ p ∉ PrimeSpectrum.zeroLocus {(X 0 : MvPolynomial (Fin 2) k), X 1},
        map (algebraMap (MvPolynomial (Fin 2) k) p.asIdeal.ResidueField) g = X () := by
  rintro ⟨g, hg, hgX⟩
  set J : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0, X 1}
  -- Every coefficient of an element of `(a x, b x)` lies in `(a, b)`.
  have hle : Ideal.span {C (X 0) * X (), C (X 1) * X ()} ≤ Ideal.map C J := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl) <;>
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))
  have hcoeff := MvPolynomial.mem_map_C_iff.1 (hle hg) (Finsupp.single () 1)
  -- At the generic point the specialization map is injective, so the `x`-coefficient of `g` is
  -- `1`.
  have hη : (⊥ : PrimeSpectrum (MvPolynomial (Fin 2) k)) ∉ PrimeSpectrum.zeroLocus {X 0, X 1} :=
    fun h ↦ X_ne_zero (0 : Fin 2) ((PrimeSpectrum.mem_zeroLocus _ _).1 h (by simp))
  have hinj : Function.Injective
      (algebraMap _ (⊥ : PrimeSpectrum (MvPolynomial (Fin 2) k)).asIdeal.ResidueField) :=
    (RingHom.injective_iff_ker_eq_bot _).2 (Ideal.ker_algebraMap_residueField _)
  have h1 : g.coeff (Finsupp.single () 1) = 1 := hinj <| by
    simpa [coeff_map, coeff_X] using congrArg (·.coeff (Finsupp.single () 1)) (hgX ⊥ hη)
  -- But `1 ∉ (a, b)`, since the constant coefficient vanishes on `(a, b)`.
  have hJ : J ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k) :=
    Ideal.span_le.2 (by rintro _ (rfl | rfl) <;> simp)
  simpa [h1] using hJ hcoeff

end TauCeti
