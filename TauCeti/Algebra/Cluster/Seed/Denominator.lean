/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.Cluster.Seed.Expansion
public import TauCeti.Algebra.MvPolynomial.Laurent.Denominator

import TauCeti.Algebra.Order.Ring.PosPart.Int

/-!
# Denominator vectors of classical cluster seeds

At unit parameter one, every element `x` of the full-inversion chart algebra
`s.chartAlgebra Set.univ` of a seed `s` has a unique Laurent expansion
`s.laurentChartExpansion Set.univ x` in `LaurentRing R I`. Applying
`LaurentRing.denominatorVector` and `LaurentRing.reducedNumerator` to this expansion defines the
denominator vector `s.denominatorVector` and reduced numerator `s.reducedNumerator` of any element
in the initial chart algebra. The element is recovered in the chart as its reduced numerator times
the monomial at the negated denominator vector, and this normalized factorization is unique.

In particular, when `s.state.polynomial k` has degree one and `s.exchangeElement k ≠ 0`, the
denominator vector of `s.exchangeElement k` is the standard basis vector at `row k`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1 and §5.
-/

public section

noncomputable section

open AddMonoidAlgebra

namespace TauCeti.Seed

section ChartExpansion

variable {𝕂 R I K B C : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]

/-- The denominator vector of an element of the full-inversion chart algebra of a seed at unit
parameter one. -/
def denominatorVector (s : Seed c row 1 B) (x : s.chartAlgebra Set.univ) : I →₀ ℤ :=
  LaurentRing.denominatorVector (s.laurentChartExpansion Set.univ x)

/-- The reduced polynomial numerator of an element of the full-inversion chart algebra of a seed
at unit parameter one. -/
def reducedNumerator (s : Seed c row 1 B) (x : s.chartAlgebra Set.univ) : MvPolynomial I R :=
  LaurentRing.reducedNumerator (s.laurentChartExpansion Set.univ x)

@[simp]
theorem denominatorVector_laurentChart (s : Seed c row 1 B) {p : LaurentRing R I}
    (hp : s.laurentChart p ∈ s.chartAlgebra Set.univ) :
    s.denominatorVector ⟨s.laurentChart p, hp⟩ = LaurentRing.denominatorVector p := by
  rw [denominatorVector, laurentChartExpansion_laurentChart]

@[simp]
theorem reducedNumerator_laurentChart (s : Seed c row 1 B) {p : LaurentRing R I}
    (hp : s.laurentChart p ∈ s.chartAlgebra Set.univ) :
    s.reducedNumerator ⟨s.laurentChart p, hp⟩ = LaurentRing.reducedNumerator p := by
  rw [reducedNumerator, laurentChartExpansion_laurentChart]

@[simp]
theorem denominatorVector_zero (s : Seed c row 1 B) :
    s.denominatorVector 0 = 0 := by
  rw [denominatorVector, map_zero, LaurentRing.denominatorVector_zero]

@[simp]
theorem denominatorVector_coordinate [Nontrivial R] (s : Seed c row 1 B) (i : I) :
    s.denominatorVector
        ⟨s.chart.monomial (Finsupp.single i 1), s.coordinate_mem_chartAlgebra Set.univ i⟩ =
      -Finsupp.single i 1 := by
  rw [denominatorVector, laurentChartExpansion_coordinate, LaurentRing.denominatorVector_X]

/-- Transporting a seed along an injective ambient algebra map preserves denominator vectors. -/
@[simp]
theorem denominatorVector_map (s : Seed c row 1 B) (f : B →ₐ[R] C)
    (hf : Function.Injective f) (x : s.chartAlgebra Set.univ) :
    (s.map f hf).denominatorVector ⟨f x, s.map_mem_chartAlgebra f hf x.property⟩ =
      s.denominatorVector x := by
  rw [denominatorVector, denominatorVector, laurentChartExpansion_map]

@[simp]
theorem reducedNumerator_zero (s : Seed c row 1 B) :
    s.reducedNumerator 0 = 0 := by
  rw [reducedNumerator, map_zero, LaurentRing.reducedNumerator_zero]

@[simp]
theorem reducedNumerator_coordinate [Nontrivial R] (s : Seed c row 1 B) (i : I) :
    s.reducedNumerator
        ⟨s.chart.monomial (Finsupp.single i 1), s.coordinate_mem_chartAlgebra Set.univ i⟩ = 1 := by
  rw [reducedNumerator, laurentChartExpansion_coordinate, LaurentRing.reducedNumerator_X]

/-- Transporting a seed along an injective ambient algebra map preserves reduced numerators. -/
@[simp]
theorem reducedNumerator_map (s : Seed c row 1 B) (f : B →ₐ[R] C)
    (hf : Function.Injective f) (x : s.chartAlgebra Set.univ) :
    (s.map f hf).reducedNumerator ⟨f x, s.map_mem_chartAlgebra f hf x.property⟩ =
      s.reducedNumerator x := by
  rw [reducedNumerator, reducedNumerator, laurentChartExpansion_map]

/-- Clearing the denominator of a chart element: multiplying `x` by the seed monomial at its
denominator vector gives the chart evaluation of its reduced numerator. -/
theorem laurentChart_toLaurent_reducedNumerator (s : Seed c row 1 B)
    (x : s.chartAlgebra Set.univ) :
    s.laurentChart (MvPolynomial.toLaurent (s.reducedNumerator x)) =
      (x : B) * (s.chart.monomial (s.denominatorVector x) : B) := by
  rw [reducedNumerator, LaurentRing.toLaurent_reducedNumerator, map_mul,
    laurentChart_laurentChartExpansion, laurentChart_single, one_smul, denominatorVector]

/-- Every element of the full-inversion chart algebra factors in the Laurent chart as its reduced
numerator times the monomial `single (-s.denominatorVector x) 1`. -/
theorem eq_laurentChart_toLaurent_reducedNumerator_mul_single (s : Seed c row 1 B)
    (x : s.chartAlgebra Set.univ) :
    (x : B) = s.laurentChart (MvPolynomial.toLaurent (s.reducedNumerator x) *
      single (-s.denominatorVector x) (1 : R)) := by
  rw [reducedNumerator, denominatorVector,
    ← LaurentRing.eq_toLaurent_reducedNumerator_mul_single, laurentChart_laurentChartExpansion]

/-- Uniqueness of the factorization in the Laurent chart: if `x` is the chart evaluation of
`toLaurent N * single (-d) 1` with `N ≠ 0` divisible by no variable, then `d` and `N` are the
denominator vector and reduced numerator of `x`. -/
theorem eq_denominatorVector_and_reducedNumerator_of_eq_laurentChart (s : Seed c row 1 B)
    {x : s.chartAlgebra Set.univ} {d : I →₀ ℤ} {N : MvPolynomial I R} (hN : N ≠ 0)
    (hX : ∀ i, ¬ MvPolynomial.X i ∣ N)
    (hx : (x : B) = s.laurentChart (MvPolynomial.toLaurent N * single (-d) (1 : R))) :
    d = s.denominatorVector x ∧ N = s.reducedNumerator x :=
  LaurentRing.eq_denominatorVector_and_reducedNumerator_of_eq_toLaurent_mul_single hN hX
    ((s.laurentChartExpansion_eq_iff Set.univ).mpr hx.symm)

omit [Fintype I] [DecidableEq I] in
private theorem isUnit_ne_zero_of_add_single_ne_zero {r₀ r₁ : R} {e₀ e₁ : I →₀ ℤ}
    (hu : IsUnit r₀) (hp : single e₀ r₀ + single e₁ r₁ ≠ 0) : r₀ ≠ 0 := by
  intro h0
  apply hp
  have : Subsingleton R := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (h0 ▸ hu))
  exact Subsingleton.elim _ _

/-- For a degree-one exchange polynomial with nonzero exchange element, the denominator vector
of the exchange element is the standard basis vector at `row k`. -/
theorem denominatorVector_exchangeElement (s : Seed c row 1 B) {k : K}
    (hdeg : (s.state.polynomial k).degree = 1) (hne : s.exchangeElement k ≠ 0) :
    s.denominatorVector ⟨s.exchangeElement k, s.exchangeElement_mem_chartAlgebra Set.univ k⟩ =
      Finsupp.single (row k) 1 := by
  let H := s.state.polynomial k
  let h0 : R := c.toScalar (H.coeff 0)
  let h1 : R := c.toScalar (H.coeff 1)
  let e0 : I →₀ ℤ := s.state.exchangeExponent k 0
  let e1 : I →₀ ℤ := s.state.exchangeExponent k 1
  let p : LaurentRing R I := single e0 h0 + single e1 h1
  have hp_eq : s.laurentChart p = s.exchangeElement k := by
    rw [s.exchangeElement_eq_laurentChart k, ExchangeData.rename_exchangeNumerator_mul_inv_unitX,
      hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  have hp0 : p ≠ 0 := fun h ↦ hne (by rw [← hp_eq, h, map_zero])
  have hh0 : h0 ≠ 0 := isUnit_ne_zero_of_add_single_ne_zero (H.isUnit_coeff_zero.map c.toScalar) hp0
  have hh1 : h1 ≠ 0 := isUnit_ne_zero_of_add_single_ne_zero
    (by dsimp only [h1]; rw [← hdeg]; exact H.isUnit_coeff_degree.map c.toScalar)
    (by rwa [add_comm])
  rw [denominatorVector, (s.laurentChartExpansion_eq_iff Set.univ).mpr hp_eq]
  ext i
  by_cases he : e0 = e1
  · have hp' : p = single e0 (h0 + h1) := by simp only [p, he, ← single_add]
    have hsum : h0 + h1 ≠ 0 := fun hz ↦ hp0 (by simp [hp', hz])
    rw [hp', LaurentRing.denominatorVector_single hsum, Finsupp.neg_apply]
    by_cases hi : i = row k
    · subst hi; simp [e0]
    · have h10 : e1 = e0 + (1 : ℤ) • s.state.dividedColumnVector k :=
        s.state.exchangeExponent_eq_add_smul_dividedColumnVector k (l := 1) (by omega)
      have hdiv : s.state.dividedColumnVector k = 0 := by
        rw [← he, one_smul] at h10
        exact add_eq_left.mp h10.symm
      have hcol : s.state.dividedColumn k i = 0 := by
        simpa [ExchangeData.dividedColumnVector_apply] using
          congrArg (fun v : I →₀ ℤ ↦ v i) hdiv
      simp [e0, ExchangeData.exchangeExponent_apply_of_ne _ k 0 hi, hcol, hi]
  · rw [LaurentRing.denominatorVector_single_add_single_apply he hh0 hh1]
    by_cases hi : i = row k
    · subst hi; simp [e0, e1]
    · have he0 : e0 i = (s.state.dividedColumn k i)⁻ := by
        simp [e0, ExchangeData.exchangeExponent_apply_of_ne _ k 0 hi, hdeg]
      have he1 : e1 i = (s.state.dividedColumn k i)⁺ := by
        simp [e1, ExchangeData.exchangeExponent_apply_of_ne _ k 1 hi, hdeg]
      rw [he0, he1, Finsupp.single_eq_of_ne hi]
      simp only [posPart_def, negPart_def]
      omega

end ChartExpansion

section ClassicalExpansion

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
  [DivisionRing D] [Algebra R D]

/-- Over a division ring, the denominator vector of a reachable coordinate equals the
denominator vector of its `classicalLaurentExpansion`. -/
theorem denominatorVector_classicalLaurentExpansion (s : Seed c row 1 D) {t : Seed c row 1 D}
    (ht : s.Reachable t) (i : I) :
    s.denominatorVector
        ⟨t.chart.monomial (Finsupp.single i 1), ht.coordinate_mem_chartAlgebra i⟩ =
      LaurentRing.denominatorVector (s.classicalLaurentExpansion ht i) := by
  rw [denominatorVector, (s.laurentChartExpansion_eq_iff Set.univ).mpr
    (s.laurentChart_classicalLaurentExpansion ht i)]

/-- Over a division ring, the reduced numerator of a reachable coordinate equals the reduced
numerator of its `classicalLaurentExpansion`. -/
theorem reducedNumerator_classicalLaurentExpansion (s : Seed c row 1 D) {t : Seed c row 1 D}
    (ht : s.Reachable t) (i : I) :
    s.reducedNumerator
        ⟨t.chart.monomial (Finsupp.single i 1), ht.coordinate_mem_chartAlgebra i⟩ =
      LaurentRing.reducedNumerator (s.classicalLaurentExpansion ht i) := by
  rw [reducedNumerator, (s.laurentChartExpansion_eq_iff Set.univ).mpr
    (s.laurentChart_classicalLaurentExpansion ht i)]

end ClassicalExpansion

end TauCeti.Seed
