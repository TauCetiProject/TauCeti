/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.MvPolynomial.Laurent.Denominator

import TauCeti.Algebra.Order.Ring.PosPart.Int

/-!
# Denominator vectors of classical cluster seeds

At unit parameter one, the Laurent chart `s.laurentChart` of a seed `s` identifies
`LaurentRing R I` with the full-inversion chart algebra `s.chartAlgebra Set.univ`
(`TauCeti.Seed.laurentChartEquiv`). Pulling back `LaurentRing.denominatorVector` and
`LaurentRing.reducedNumerator` along this isomorphism defines the denominator vector
`s.denominatorVector` and reduced numerator `s.reducedNumerator` of any element in the initial
chart algebra.

In particular, when `s.state.polynomial k` has degree one and `s.exchangeElement k ≠ 0`, the
denominator vector of `s.exchangeElement k` at the mutable indices is the standard basis vector
`e_k`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1 and §5.
-/

public section

noncomputable section

open AddMonoidAlgebra

namespace TauCeti.Seed

section ChartEquiv

variable {𝕂 R I K B C : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C]

/-- The range of `s.laurentChart` is the full-inversion chart algebra. -/
theorem laurentChart_range (s : Seed c row 1 B) :
    s.laurentChart.range = s.chartAlgebra Set.univ := by
  rw [chartAlgebra_univ_eq_range, laurentChart_eq_untwistedEquiv, BasedChart.untwistedEquiv_apply]
  ext b
  simp only [AlgHom.mem_range, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    refine ⟨QuantumTorus.untwistedEquiv (1 : Rˣ) s.form (fun _ _ ↦ one_zpow _) q, ?_⟩
    simp only [AlgEquiv.symm_apply_apply]

/-- The `R`-algebra isomorphism between the Laurent ring and the full-inversion chart algebra of
a seed at unit parameter one. -/
def laurentChartEquiv (s : Seed c row 1 B) :
    LaurentRing R I ≃ₐ[R] s.chartAlgebra Set.univ :=
  (AlgEquiv.ofInjective s.laurentChart s.laurentChart_injective).trans
    (Subalgebra.equivOfEq _ _ s.laurentChart_range)

@[simp]
theorem coe_laurentChartEquiv_apply (s : Seed c row 1 B) (p : LaurentRing R I) :
    (s.laurentChartEquiv p : B) = s.laurentChart p :=
  (rfl)

@[simp]
theorem laurentChart_laurentChartEquiv_symm (s : Seed c row 1 B)
    (x : s.chartAlgebra Set.univ) :
    s.laurentChart (s.laurentChartEquiv.symm x) = (x : B) := by
  simpa only [← coe_laurentChartEquiv_apply] using
    congrArg Subtype.val (s.laurentChartEquiv.apply_symm_apply x)

/-- Unique characterization of `laurentChartEquiv.symm`: `p` is the preimage of `x` iff
`s.laurentChart p = x`. -/
theorem laurentChartEquiv_symm_eq_iff (s : Seed c row 1 B) {x : s.chartAlgebra Set.univ}
    {p : LaurentRing R I} :
    s.laurentChartEquiv.symm x = p ↔ s.laurentChart p = (x : B) := by
  constructor
  · rintro rfl
    exact s.laurentChart_laurentChartEquiv_symm x
  · intro hp
    apply s.laurentChart_injective
    rw [s.laurentChart_laurentChartEquiv_symm, hp]

/-- The denominator vector of an element of the full-inversion chart algebra of a seed at unit
parameter one. -/
def denominatorVector (s : Seed c row 1 B) (x : s.chartAlgebra Set.univ) : I →₀ ℤ :=
  LaurentRing.denominatorVector (s.laurentChartEquiv.symm x)

/-- The reduced polynomial numerator of an element of the full-inversion chart algebra of a seed
at unit parameter one. -/
def reducedNumerator (s : Seed c row 1 B) (x : s.chartAlgebra Set.univ) : MvPolynomial I R :=
  LaurentRing.reducedNumerator (s.laurentChartEquiv.symm x)

@[simp]
theorem denominatorVector_laurentChart (s : Seed c row 1 B) (p : LaurentRing R I) :
    s.denominatorVector (s.laurentChartEquiv p) = LaurentRing.denominatorVector p := by
  rw [denominatorVector, AlgEquiv.symm_apply_apply]

@[simp]
theorem reducedNumerator_laurentChart (s : Seed c row 1 B) (p : LaurentRing R I) :
    s.reducedNumerator (s.laurentChartEquiv p) = LaurentRing.reducedNumerator p := by
  rw [reducedNumerator, AlgEquiv.symm_apply_apply]

@[simp]
theorem denominatorVector_zero (s : Seed c row 1 B) :
    s.denominatorVector 0 = 0 := by
  rw [denominatorVector, map_zero, LaurentRing.denominatorVector_zero]

@[simp]
theorem denominatorVector_coordinate [Nontrivial R] (s : Seed c row 1 B) (i : I) :
    s.denominatorVector
        ⟨s.chart.monomial (Finsupp.single i 1), s.coordinate_mem_chartAlgebra Set.univ i⟩ =
      -Finsupp.single i 1 := by
  rw [denominatorVector, (s.laurentChartEquiv_symm_eq_iff).mpr (s.laurentChart_X i),
    LaurentRing.denominatorVector_X]

/-- Transporting a seed along an injective ambient algebra map preserves denominator vectors. -/
theorem denominatorVector_map (s : Seed c row 1 B) (f : B →ₐ[R] C)
    (hf : Function.Injective f) (x : s.chartAlgebra Set.univ) :
    (s.map f hf).denominatorVector ⟨f x, s.map_mem_chartAlgebra f hf x.property⟩ =
      s.denominatorVector x := by
  have heq : (s.map f hf).laurentChartEquiv.symm ⟨f x, s.map_mem_chartAlgebra f hf x.property⟩ =
      s.laurentChartEquiv.symm x := by
    rw [laurentChartEquiv_symm_eq_iff]
    have hcomp : (s.map f hf).laurentChart = f.comp s.laurentChart := by
      apply LaurentRing.algHom_ext
      intro i
      simp
    simp [hcomp]
  rw [denominatorVector, denominatorVector, heq]

/-- When the exchange polynomial in direction `k` has degree one, the exchange element is
represented in the Laurent chart by the two-term sum of its endpoint monomials. -/
theorem exchangeElement_eq_laurentChart_of_degree_one (s : Seed c row 1 B) {k : K}
    (hdeg : (s.state.polynomial k).degree = 1) :
    s.exchangeElement k = s.laurentChart
      (single (s.state.exchangeExponent k 0) (c.toScalar ((s.state.polynomial k).coeff 0)) +
        single (s.state.exchangeExponent k 1) (c.toScalar ((s.state.polynomial k).coeff 1))) := by
  rw [s.exchangeElement_def k, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [map_add, laurentChart_single]

omit [Fintype I] [DecidableEq I] in
private theorem isUnit_ne_zero_of_add_single_ne_zero {r₀ r₁ : R} {e₀ e₁ : I →₀ ℤ}
    (hu : IsUnit r₀) (hp : single e₀ r₀ + single e₁ r₁ ≠ 0) : r₀ ≠ 0 := by
  intro h0
  apply hp
  rw [h0] at hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h01 : (0 : R) = 1 := (zero_mul y).symm.trans hy
  have hzero (x : R) : x = 0 := (mul_one x).symm.trans (by rw [← h01, mul_zero])
  rw [hzero r₀, hzero r₁, single_zero, single_zero, add_zero]

omit [Fintype I] [DecidableEq I] in
private theorem denominatorVector_two_single_apply {e₀ e₁ : I →₀ ℤ} {r₀ r₁ : R}
    (he : e₀ ≠ e₁) (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) (i : I) :
    LaurentRing.denominatorVector (single e₀ r₀ + single e₁ r₁) i = -min (e₀ i) (e₁ i) := by
  classical
  let p : LaurentRing R I := single e₀ r₀ + single e₁ r₁
  have hsupp : p.coeff.support = {e₀, e₁} := by
    ext m
    simp only [p, Finsupp.mem_support_iff, coeff_add, coeff_single, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun hm ↦ by_contra fun hne_m ↦ by
      simp only [not_or] at hne_m
      exact hm (by simp [hne_m.1, hne_m.2]),
      by rintro (rfl | rfl) <;> simp [he, Ne.symm he, hr₀, hr₁]⟩
  have hp0 : p ≠ 0 := by
    intro hp
    have h0 : e₀ ∈ p.coeff.support := hsupp ▸ Finset.mem_insert_self e₀ {e₁}
    simp [hp] at h0
  rw [LaurentRing.denominatorVector_apply hp0]
  congr 1
  refine le_antisymm
    (le_min (Finset.inf'_le _ (by simp [hsupp])) (Finset.inf'_le _ (by simp [hsupp])))
    (Finset.le_inf' _ _ fun a ha ↦ by
      rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp)

/-- For a degree-one exchange polynomial with nonzero exchange element, the denominator vector
of the exchange element in the mutable coordinates is the standard basis vector at `k`. -/
theorem denominatorVector_exchangeElement_apply_row [DecidableEq K] (s : Seed c row 1 B) {k : K}
    (hdeg : (s.state.polynomial k).degree = 1) (hne : s.exchangeElement k ≠ 0) (j : K) :
    s.denominatorVector ⟨s.exchangeElement k, s.exchangeElement_mem_chartAlgebra Set.univ k⟩
        (row j) = if j = k then 1 else 0 := by
  let H := s.state.polynomial k
  let h0 : R := c.toScalar (H.coeff 0)
  let h1 : R := c.toScalar (H.coeff 1)
  let e0 : I →₀ ℤ := s.state.exchangeExponent k 0
  let e1 : I →₀ ℤ := s.state.exchangeExponent k 1
  let p : LaurentRing R I := single e0 h0 + single e1 h1
  have hp_eq : s.laurentChart p = s.exchangeElement k :=
    (s.exchangeElement_eq_laurentChart_of_degree_one hdeg).symm
  have hp0 : p ≠ 0 := fun h ↦ hne (by rw [← hp_eq, h, map_zero])
  have hh0 : h0 ≠ 0 := isUnit_ne_zero_of_add_single_ne_zero (H.isUnit_coeff_zero.map c.toScalar) hp0
  have hh1 : h1 ≠ 0 := isUnit_ne_zero_of_add_single_ne_zero
    (by dsimp only [h1]; rw [← hdeg]; exact H.isUnit_coeff_degree.map c.toScalar)
    (by rwa [add_comm])
  rw [denominatorVector, (s.laurentChartEquiv_symm_eq_iff).mpr hp_eq]
  by_cases he : e0 = e1
  · have hp' : p = single e0 (h0 + h1) := by simp only [p, he, ← single_add]
    have hsum : h0 + h1 ≠ 0 := fun hz ↦ hp0 (by simp [hp', hz])
    rw [hp', LaurentRing.denominatorVector_single hsum, Finsupp.neg_apply]
    by_cases hjk : j = k
    · subst hjk; simp [e0]
    · have h10 : e1 = e0 + (1 : ℤ) • s.state.dividedColumnVector k :=
        s.state.exchangeExponent_eq_add_smul_dividedColumnVector k (l := 1) (by omega)
      have hdiv : s.state.dividedColumnVector k = 0 := by
        rw [← he, one_smul] at h10
        exact add_eq_left.mp h10.symm
      have hcol : s.state.dividedColumn k (row j) = 0 := by
        simpa [ExchangeData.dividedColumnVector_apply] using
          congrArg (fun v : I →₀ ℤ ↦ v (row j)) hdiv
      simp [e0, ExchangeData.exchangeExponent_apply_of_ne _ k 0 (row.injective.ne hjk), hcol, hjk]
  · rw [denominatorVector_two_single_apply he hh0 hh1]
    by_cases hjk : j = k
    · subst hjk; simp [e0, e1]
    · have hjne : row j ≠ row k := row.injective.ne hjk
      have he0 : e0 (row j) = (s.state.dividedColumn k (row j))⁻ := by
        simp [e0, ExchangeData.exchangeExponent_apply_of_ne _ k 0 hjne, hdeg]
      have he1 : e1 (row j) = (s.state.dividedColumn k (row j))⁺ := by
        simp [e1, ExchangeData.exchangeExponent_apply_of_ne _ k 1 hjne, hdeg]
      have hmin : min (e0 (row j)) (e1 (row j)) = 0 := by
        rw [he0, he1]; simp only [posPart_def, negPart_def]; omega
      simp [hmin, hjk]

end ChartEquiv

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
  rw [denominatorVector, (s.laurentChartEquiv_symm_eq_iff).mpr
    (s.laurentChart_classicalLaurentExpansion ht i)]

end ClassicalExpansion

end TauCeti.Seed
