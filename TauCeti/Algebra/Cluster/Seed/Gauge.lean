/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra
public import TauCeti.Algebra.Cluster.Seed.Exchange

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Gauge equivalence of compatible seeds

Two compatible seeds over the same base scalars `(R, u)` in the same ambient algebra `B`,
possibly carrying different coefficient systems over `R`, are *gauge equivalent* when they share
the same extended exchange matrix and integral form, their chart coordinates are related by
`M'(a) = (∏ i, g i ^ a i) * M(a)` for units `g : I → Rˣ`, and their scalarized exchange
polynomials satisfy `φ'(H'_k)(T) = e_k * φ(H_k)((∏ i, g i ^ (-β_{ik})) * T)` for units
`e : K → Rˣ`.

Gauge equivalence rescales each exchange element by an explicit unit of `R`, preserves
invertibility of exchange elements, preserves admissibility and chart algebras, and is preserved
by seed mutation. Consequently, gauge-equivalent seeds have isomorphic mutation graphs along
arbitrary finite paths and the same chart rings, cluster algebras, and upper bounds over `R`.
Every seed is gauge equivalent (with trivial gauge `g = 1`, `e = 1`) to a seed in the scalar
coefficient system `CoefficientSystem.trivial R`, allowing results proved for the scalar system
to transfer directly to arbitrary coefficient systems over `R`.

## Main definitions

* `TauCeti.Seed.IsGaugeEquivBy`: explicit gauge equivalence witnessed by `(g, e)`.
* `TauCeti.Seed.IsGaugeEquiv`: existence of a witnessing gauge `(g, e)`.
* `TauCeti.Seed.toScalarSystem`: canonical reduction of any seed to `CoefficientSystem.trivial R`.
* `TauCeti.Seed.gauge`: explicit action of a gauge `(g, e)` on a scalar-system seed.

## Main results

* `TauCeti.Seed.IsGaugeEquivBy.exchangeElement_eq`: exchange elements scale by
  `gaugeExchangeFactor`.
* `TauCeti.Seed.IsGaugeEquivBy.admissible_iff`, `TauCeti.Seed.IsGaugeEquivBy.chartAlgebra_eq`:
  invariance of admissibility and chart algebras.
* `TauCeti.Seed.IsGaugeEquivBy.mutation`: mutation preserves gauge equivalence across arbitrary
  coefficient systems and normalizers.
* `TauCeti.Seed.IsGaugeEquiv.exists_reflTransGen_isMutation`: multi-step mutation paths
  correspond between gauge-equivalent seeds.
* `TauCeti.Seed.isGaugeEquivBy_toScalarSystem`: every seed is gauge equivalent to its scalar
  reduction.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  §2 and §5.
* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §4.
* L. Chekhov and M. Shapiro, *Teichmüller spaces of Riemann surfaces with orbifold points of
  arbitrary order and cluster variables*, Int. Math. Res. Not. 2014 (2014), §2.1.
* T. Nakanishi, *Structure of seeds in generalized cluster algebras*, Pacific Journal of
  Mathematics 277 (2015), §2.
-/

public section

namespace TauCeti.Seed

/-! ### Private algebraic helpers -/

private def gaugeChar {R I : Type*} [CommSemiring R] [Fintype I] (g : I → Rˣ) :
    Multiplicative (I →₀ ℤ) →* Rˣ where
  toFun a := ∏ i, g i ^ (Multiplicative.toAdd a) i
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Finsupp.add_apply, zpow_add, Finset.prod_mul_distrib]

@[simp]
private theorem gaugeChar_ofAdd {R I : Type*} [CommSemiring R] [Fintype I] (g : I → Rˣ)
    (a : I →₀ ℤ) : gaugeChar g (Multiplicative.ofAdd a) = ∏ i, g i ^ a i :=
  (rfl)

private theorem prod_update_zpow {α G : Type*} [Fintype α] [DecidableEq α] [CommGroup G]
    (g : α → G) (a : α) (y : G) (f : α → ℤ) :
    ∏ i, Function.update g a y i ^ f i = y ^ f a * (g a ^ f a)⁻¹ * ∏ i, g i ^ f i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update g a y i ^ f i)
      (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i ^ f i) (Finset.mem_univ a)]
  have hrest : ∏ i ∈ Finset.univ.erase a, Function.update g a y i ^ f i =
      ∏ i ∈ Finset.univ.erase a, g i ^ f i :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, hrest]
  group

private theorem mul_posPart_natCast (n : ℕ) (x : ℤ) :
    ((n : ℤ) * x)⁺ = (n : ℤ) * x⁺ := by
  simp only [posPart_def, mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero]

private theorem mul_negPart_natCast (n : ℕ) (x : ℤ) :
    ((n : ℤ) * x)⁻ = (n : ℤ) * x⁻ := by
  simp only [negPart_def, ← mul_neg, mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero]

private theorem gauge_exchange_exponent_prod {𝕂 R I K : Type*} [CommMonoidWithZero 𝕂]
    [CommSemiring R] [Fintype I] {row : K ↪ I} (d : ExchangeData 𝕂 row)
    (g : I → Rˣ) (e : K → Rˣ) (k : K) {l : ℕ} (hl : l ≤ (d.polynomial k).degree) :
    e k * (∏ i, g i ^ (-d.dividedColumn k i)) ^ l * (∏ i, g i ^ (d.exchangeExponent k l i)) =
      e k * (g (row k))⁻¹ * ∏ i, g i ^ (d.exchange.matrix i k)⁻ := by
  classical
  rw [← Finset.prod_pow]
  simp only [← zpow_natCast, ← zpow_mul]
  rw [mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (row k)),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i ^ (d.exchange.matrix i k)⁻)
      (Finset.mem_univ (row k))]
  simp only [d.dividedColumn_row_self, neg_zero, zero_mul, d.exchangeExponent_apply_row_self,
    zpow_neg_one, d.exchange.matrix_row_self, negPart_zero, zpow_zero, one_mul]
  have hrest : ∏ i ∈ Finset.univ.erase (row k),
      g i ^ (-d.dividedColumn k i * (l : ℤ)) * g i ^ d.exchangeExponent k l i =
      ∏ i ∈ Finset.univ.erase (row k), g i ^ (d.exchange.matrix i k)⁻ := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i ≠ row k := Finset.ne_of_mem_erase hi
    rw [← zpow_add, d.exchangeExponent_apply_of_ne k l hik, Nat.cast_sub hl]
    congr 1
    have hp := posPart_sub_negPart (d.dividedColumn k i)
    rw [← d.mul_dividedColumn k i, mul_negPart_natCast]
    linear_combination (l : ℤ) * hp
  rw [hrest]
  group

/-! ### Explicit gauge equivalence -/

section Definition

variable {𝕂 𝕂' 𝕂'' R I K B C : Type*} [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂']
  [CommMonoidWithZero 𝕂''] [CommSemiring R] [Fintype I] [DecidableEq I]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
  {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R} {c'' : CoefficientSystem 𝕂'' R}
  {row : K ↪ I} {u : Rˣ}

/-- Explicit gauge equivalence between seeds `s` and `s'` over `(R, u)` in `B`, witnessed by
coordinate units `g : I → Rˣ` and polynomial scaling units `e : K → Rˣ`. The two seeds may use
different coefficient systems over `R`. -/
structure IsGaugeEquivBy (g : I → Rˣ) (e : K → Rˣ)
    (s : Seed c row u B) (s' : Seed c' row u B) : Prop where
  /-- The extended exchange matrices coincide. -/
  matrix_eq : s'.state.exchange.matrix = s.state.exchange.matrix
  /-- The integral bilinear forms coincide. -/
  form_eq : s'.form = s.form
  /-- Each normalized monomial is rescaled by the corresponding character of `g`. -/
  monomial_eq : ∀ a : I →₀ ℤ,
    s'.chart.monomial a = Units.map (algebraMap R B) (∏ i, g i ^ a i) * s.chart.monomial a
  /-- Each scalarized exchange polynomial is dilated by `∏ i, g i ^ (-β_{ik})` and scaled by
  `e k`. -/
  polynomial_eq : ∀ k : K,
    (s'.state.polynomial k).map c'.toScalar =
      (((s.state.polynomial k).map c.toScalar).dilate
        (∏ i, g i ^ (-s.state.dividedColumn k i))).scale (e k)

/-- Coordinate-level constructor for `IsGaugeEquivBy`: equality of coordinates suffices to infer
equality on all normalized monomials. -/
theorem IsGaugeEquivBy.of_coordinate {g : I → Rˣ} {e : K → Rˣ}
    {s : Seed c row u B} {s' : Seed c' row u B}
    (hmat : s'.state.exchange.matrix = s.state.exchange.matrix)
    (hform : s'.form = s.form)
    (hcoord : ∀ i, s'.chart.monomial (Finsupp.single i 1) =
      Units.map (algebraMap R B) (g i) * s.chart.monomial (Finsupp.single i 1))
    (hpoly : ∀ k : K,
      (s'.state.polynomial k).map c'.toScalar =
        (((s.state.polynomial k).map c.toScalar).dilate
          (∏ i, g i ^ (-s.state.dividedColumn k i))).scale (e k)) :
    IsGaugeEquivBy g e s s' where
  matrix_eq := hmat
  form_eq := hform
  monomial_eq a := by
    let M' : BasedChart u s.form B :=
      s'.chart.comap LinearMap.id Function.injective_id (fun x y ↦ by simp [hform])
    have hM' : M' = s.chart.scale (gaugeChar g) := by
      apply BasedChart.ext_coordinate Finsupp.basisSingleOne
      intro i
      simp [M', BasedChart.coordinate_def, Finsupp.coe_basisSingleOne, hcoord i,
        Finsupp.single_apply]
    have ha := congrArg (fun M : BasedChart u s.form B ↦ M.monomial a) hM'
    simpa [M'] using ha
  polynomial_eq := hpoly

section API

variable {g : I → Rˣ} {e : K → Rˣ} {s : Seed c row u B} {s' : Seed c' row u B}

theorem IsGaugeEquivBy.formMatrix_eq (h : IsGaugeEquivBy g e s s') :
    s'.formMatrix = s.formMatrix := by
  simp [Seed.formMatrix_def, h.form_eq]

theorem IsGaugeEquivBy.weights_eq (h : IsGaugeEquivBy g e s s') :
    s'.weights = s.weights := by
  funext k
  rw [s'.weights_apply, s.weights_apply, h.matrix_eq, h.formMatrix_eq]

theorem IsGaugeEquivBy.coordinate_eq (h : IsGaugeEquivBy g e s s') (i : I) :
    s'.chart.monomial (Finsupp.single i 1) =
      Units.map (algebraMap R B) (g i) * s.chart.monomial (Finsupp.single i 1) := by
  simpa [Finsupp.single_apply] using h.monomial_eq (Finsupp.single i 1)

theorem IsGaugeEquivBy.val_monomial_eq (h : IsGaugeEquivBy g e s s') (a : I →₀ ℤ) :
    (s'.chart.monomial a : B) = ((∏ i, g i ^ a i : Rˣ) : R) • (s.chart.monomial a : B) := by
  rw [h.monomial_eq a, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Algebra.smul_def]

theorem IsGaugeEquivBy.val_coordinate_eq (h : IsGaugeEquivBy g e s s') (i : I) :
    (s'.chart.monomial (Finsupp.single i 1) : B) =
      (g i : R) • (s.chart.monomial (Finsupp.single i 1) : B) := by
  simpa [Finsupp.single_apply] using h.val_monomial_eq (Finsupp.single i 1)

theorem IsGaugeEquivBy.degree_eq (h : IsGaugeEquivBy g e s s') (k : K) :
    (s'.state.polynomial k).degree = (s.state.polynomial k).degree := by
  have hp := congrArg ExchangePolynomial.degree (h.polynomial_eq k)
  simpa using hp

theorem IsGaugeEquivBy.dividedColumn_eq (h : IsGaugeEquivBy g e s s') (k : K) (i : I) :
    s'.state.dividedColumn k i = s.state.dividedColumn k i := by
  rw [ExchangeData.dividedColumn_def, ExchangeData.dividedColumn_def, h.matrix_eq, h.degree_eq]

theorem IsGaugeEquivBy.exchangeExponent_eq (h : IsGaugeEquivBy g e s s') (k : K) (l : ℕ) :
    s'.state.exchangeExponent k l = s.state.exchangeExponent k l := by
  classical
  ext i
  simp [ExchangeData.exchangeExponent_apply, h.dividedColumn_eq, h.degree_eq]

theorem IsGaugeEquivBy.coeff_eq (h : IsGaugeEquivBy g e s s') (k : K) (l : ℕ) :
    c'.toScalar ((s'.state.polynomial k).coeff l) =
      (e k : R) * (((∏ i, g i ^ (-s.state.dividedColumn k i) : Rˣ) : R) ^ l *
        c.toScalar ((s.state.polynomial k).coeff l)) := by
  simpa using congrArg (fun H : ExchangePolynomial R ↦ H.coeff l) (h.polynomial_eq k)

/-- The coordinate gauge between two seeds is uniquely determined. -/
theorem IsGaugeEquivBy.eq_coordGauge {g₁ g₂ : I → Rˣ} {e₁ e₂ : K → Rˣ}
    (h₁ : IsGaugeEquivBy g₁ e₁ s s') (h₂ : IsGaugeEquivBy g₂ e₂ s s') : g₁ = g₂ := by
  funext i
  have hunit := (h₁.coordinate_eq i).symm.trans (h₂.coordinate_eq i)
  have hmap := mul_right_cancel hunit
  exact Units.ext (s.chart.algebraMap_injective (congrArg Units.val hmap))

/-- The polynomial scaling gauge between two seeds is uniquely determined. -/
theorem IsGaugeEquivBy.eq_polyGauge {g₁ g₂ : I → Rˣ} {e₁ e₂ : K → Rˣ}
    (h₁ : IsGaugeEquivBy g₁ e₁ s s') (h₂ : IsGaugeEquivBy g₂ e₂ s s') : e₁ = e₂ := by
  obtain rfl := h₁.eq_coordGauge h₂
  funext k
  have hconst := congrArg ExchangePolynomial.constantUnit
    ((h₁.polynomial_eq k).symm.trans (h₂.polynomial_eq k))
  simp only [ExchangePolynomial.constantUnit_scale] at hconst
  exact mul_right_cancel hconst

/-- Every seed is gauge equivalent to itself with trivial gauge `(1, 1)`. -/
theorem IsGaugeEquivBy.refl (s : Seed c row u B) : IsGaugeEquivBy 1 1 s s where
  matrix_eq := rfl
  form_eq := rfl
  monomial_eq a := by simp
  polynomial_eq k := by simp

/-- Symmetry of explicit gauge equivalence inverts the gauge units. -/
theorem IsGaugeEquivBy.symm (h : IsGaugeEquivBy g e s s') : IsGaugeEquivBy g⁻¹ e⁻¹ s' s where
  matrix_eq := h.matrix_eq.symm
  form_eq := h.form_eq.symm
  monomial_eq a := by
    rw [h.monomial_eq a, ← mul_assoc, ← map_mul]
    have hinv : (∏ i, g⁻¹ i ^ a i) * ∏ i, g i ^ a i = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ by simp
    rw [hinv, map_one, one_mul]
  polynomial_eq k := by
    have hdil : (∏ i, g⁻¹ i ^ (-s'.state.dividedColumn k i)) =
        (∏ i, g i ^ (-s.state.dividedColumn k i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [h.dividedColumn_eq]
    rw [h.polynomial_eq k, hdil, ExchangePolynomial.dilate_scale, ExchangePolynomial.dilate_dilate,
      ExchangePolynomial.scale_scale]
    simp

/-- Transitivity of explicit gauge equivalence multiplies the gauge units. -/
theorem IsGaugeEquivBy.trans {g₁ : I → Rˣ} {e₁ : K → Rˣ} {g₂ : I → Rˣ} {e₂ : K → Rˣ}
    {s'' : Seed c'' row u B} (h₁ : IsGaugeEquivBy g₁ e₁ s s')
    (h₂ : IsGaugeEquivBy g₂ e₂ s' s'') : IsGaugeEquivBy (g₂ * g₁) (e₂ * e₁) s s'' where
  matrix_eq := h₂.matrix_eq.trans h₁.matrix_eq
  form_eq := h₂.form_eq.trans h₁.form_eq
  monomial_eq a := by
    rw [h₂.monomial_eq a, h₁.monomial_eq a, ← mul_assoc, ← map_mul]
    congr 2
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [mul_zpow]
  polynomial_eq k := by
    rw [h₂.polynomial_eq k, h₁.polynomial_eq k, ExchangePolynomial.dilate_scale,
      ExchangePolynomial.dilate_dilate, ExchangePolynomial.scale_scale]
    congr 2
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp [h₁.dividedColumn_eq, mul_zpow, mul_comm]

end API

/-- Two seeds over `(R, u)` in `B` are gauge equivalent when there exist coordinate and
polynomial scaling gauges witnessing `IsGaugeEquivBy g e s s'`. -/
def IsGaugeEquiv (s : Seed c row u B) (s' : Seed c' row u B) : Prop :=
  ∃ g e, IsGaugeEquivBy g e s s'

theorem isGaugeEquiv_iff {s : Seed c row u B} {s' : Seed c' row u B} :
    s.IsGaugeEquiv s' ↔ ∃ g e, IsGaugeEquivBy g e s s' :=
  Iff.rfl

theorem IsGaugeEquivBy.isGaugeEquiv {g : I → Rˣ} {e : K → Rˣ} {s : Seed c row u B}
    {s' : Seed c' row u B} (h : IsGaugeEquivBy g e s s') : s.IsGaugeEquiv s' :=
  ⟨g, e, h⟩

theorem IsGaugeEquiv.refl (s : Seed c row u B) : s.IsGaugeEquiv s :=
  (IsGaugeEquivBy.refl s).isGaugeEquiv

theorem IsGaugeEquiv.symm {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') : s'.IsGaugeEquiv s :=
  let ⟨_, _, hge⟩ := h
  hge.symm.isGaugeEquiv

theorem IsGaugeEquiv.trans {s : Seed c row u B} {s' : Seed c' row u B}
    {s'' : Seed c'' row u B} (h₁ : s.IsGaugeEquiv s') (h₂ : s'.IsGaugeEquiv s'') :
    s.IsGaugeEquiv s'' :=
  let ⟨_, _, h₁'⟩ := h₁
  let ⟨_, _, h₂'⟩ := h₂
  (h₁'.trans h₂').isGaugeEquiv

theorem isGaugeEquiv_equivalence :
    Equivalence (IsGaugeEquiv (c := c) (c' := c) (row := row) (u := u) (B := B)) where
  refl := IsGaugeEquiv.refl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-! ### Exchange elements, admissibility, and chart algebras -/

/-- The scalar unit by which gauge `(g, e)` scales the exchange element in direction `k`:
`e k * (g (row k))⁻¹ * ∏ i, g i ^ (b_{ik})⁻`. -/
def gaugeExchangeFactor (s : Seed c row u B) (g : I → Rˣ) (e : K → Rˣ) (k : K) : Rˣ :=
  e k * (g (row k))⁻¹ * ∏ i, g i ^ (s.state.exchange.matrix i k)⁻

theorem gaugeExchangeFactor_def (s : Seed c row u B) (g : I → Rˣ) (e : K → Rˣ) (k : K) :
    gaugeExchangeFactor s g e k =
      e k * (g (row k))⁻¹ * ∏ i, g i ^ (s.state.exchange.matrix i k)⁻ :=
  (rfl)

section Invariants

variable {g : I → Rˣ} {e : K → Rˣ} {s : Seed c row u B} {s' : Seed c' row u B}

/-- Gauge-equivalent seeds have exchange elements differing by the scalar unit
`gaugeExchangeFactor`. -/
theorem IsGaugeEquivBy.exchangeElement_eq (h : IsGaugeEquivBy g e s s') (k : K) :
    s'.exchangeElement k = (gaugeExchangeFactor s g e k : R) • s.exchangeElement k := by
  rw [s'.exchangeElement_def, s.exchangeElement_def, h.degree_eq k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' : l ≤ (s.state.polynomial k).degree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hprod := congrArg (fun u : Rˣ ↦ (u : R)) (gauge_exchange_exponent_prod s.state g e k hl')
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hprod
  rw [h.exchangeExponent_eq k l, h.coeff_eq k l, h.val_monomial_eq, smul_smul, smul_smul]
  congr 1
  rw [gaugeExchangeFactor_def]
  simp only [Units.val_mul]
  rw [← hprod]
  ring

theorem IsGaugeEquivBy.isUnit_exchangeElement_iff (h : IsGaugeEquivBy g e s s') (k : K) :
    IsUnit (s'.exchangeElement k) ↔ IsUnit (s.exchangeElement k) := by
  rw [h.exchangeElement_eq k, Algebra.smul_def]
  exact ((Units.isUnit _).map (algebraMap R B)).mul_left_iff

theorem IsGaugeEquiv.isUnit_exchangeElement_iff (h : s.IsGaugeEquiv s') (k : K) :
    IsUnit (s'.exchangeElement k) ↔ IsUnit (s.exchangeElement k) :=
  let ⟨_, _, hge⟩ := h
  hge.isUnit_exchangeElement_iff k

/-- On a zero column, gauge equivalence scales `H_k(1)` by `e k`. -/
theorem IsGaugeEquivBy.valueAtOne_eq_of_column_eq_zero (h : IsGaugeEquivBy g e s s') {k : K}
    (h0 : ∀ i, s.state.exchange.matrix i k = 0) :
    s'.state.valueAtOne c' k = (e k : R) * s.state.valueAtOne c k := by
  rw [ExchangeData.valueAtOne_def, ExchangeData.valueAtOne_def, h.degree_eq k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hβ : (∏ i, g i ^ (-s.state.dividedColumn k i)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      simp [(s.state.dividedColumn_eq_zero_iff k i).mpr (h0 i)]
  rw [h.coeff_eq k l, hβ, Units.val_one, one_pow, one_mul]

/-- Gauge equivalence preserves and reflects admissibility. -/
theorem IsGaugeEquivBy.admissible_iff (h : IsGaugeEquivBy g e s s') :
    s'.Admissible ↔ s.Admissible := by
  rw [Seed.admissible_iff, Seed.admissible_iff]
  refine forall_congr' fun k ↦ ?_
  have hcol : (∀ i, s'.state.exchange.matrix i k = 0) ↔
      ∀ i, s.state.exchange.matrix i k = 0 := by simp [h.matrix_eq]
  rw [hcol]
  refine imp_congr_ctx Iff.rfl fun h0 ↦ ?_
  rw [h.valueAtOne_eq_of_column_eq_zero h0, map_mul]
  exact ((Units.isUnit _).map (algebraMap R B)).mul_left_iff

theorem IsGaugeEquiv.admissible_iff (h : s.IsGaugeEquiv s') : s'.Admissible ↔ s.Admissible :=
  let ⟨_, _, hge⟩ := h
  hge.admissible_iff

/-- Gauge-equivalent seeds generate the same chart algebra for every set of frozen inverses. -/
theorem IsGaugeEquivBy.chartAlgebra_eq (h : IsGaugeEquivBy g e s s')
    (S : Set {i : I // i ∉ Set.range row}) : s'.chartAlgebra S = s.chartAlgebra S := by
  rcases s' with ⟨state', norm', form', alt', weights', comp', chart'⟩
  have hform : form' = s.form := h.form_eq
  have hmon := h.monomial_eq
  clear h
  subst hform
  rw [Seed.chartAlgebra_eq_subalgebra, Seed.chartAlgebra_eq_subalgebra]
  have hchart : chart' = s.chart.scale (gaugeChar g) := by
    apply BasedChart.ext
    intro a
    simpa only [BasedChart.scale_monomial, gaugeChar_ofAdd] using hmon a
  rw [hchart]
  exact BasedChart.subalgebra_scale _ _ _

theorem IsGaugeEquiv.chartAlgebra_eq (h : s.IsGaugeEquiv s')
    (S : Set {i : I // i ∉ Set.range row}) : s'.chartAlgebra S = s.chartAlgebra S :=
  let ⟨_, _, hge⟩ := h
  hge.chartAlgebra_eq S

end Invariants

end Definition

/-! ### Mutation invariance -/

section Mutation

variable {𝕂 𝕂' R I K B : Type*} [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂']
  [CommSemiring R] [Fintype I] [DecidableEq I]
  [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R}
  {row : K ↪ I} {u : Rˣ}

/-- The coordinate gauge after mutating `s` at `k` replaces `g (row k)` by
`gaugeExchangeFactor s g e k`. -/
def mutatedCoordGauge (s : Seed c row u B) (g : I → Rˣ) (e : K → Rˣ) (k : K) : I → Rˣ :=
  Function.update g (row k) (gaugeExchangeFactor s g e k)

theorem mutatedCoordGauge_def (s : Seed c row u B) (g : I → Rˣ) (e : K → Rˣ) (k : K) :
    mutatedCoordGauge s g e k = Function.update g (row k) (gaugeExchangeFactor s g e k) :=
  (rfl)

@[simp]
theorem mutatedCoordGauge_self (s : Seed c row u B) (g : I → Rˣ) (e : K → Rˣ) (k : K) :
    mutatedCoordGauge s g e k (row k) = gaugeExchangeFactor s g e k :=
  Function.update_self ..

theorem mutatedCoordGauge_of_ne (s : Seed c row u B) (g : I → Rˣ) (e : K → Rˣ) (k : K)
    {i : I} (hi : i ≠ row k) : mutatedCoordGauge s g e k i = g i :=
  Function.update_of_ne hi ..

variable [DecidableEq K]

/-- The polynomial scaling gauge after mutating `s` and `s'` at `k`, including any difference
between the normalizers of `c` and `c'`. -/
noncomputable def mutatedPolyGauge (s : Seed c row u B) (s' : Seed c' row u B)
    (g : I → Rˣ) (e : K → Rˣ) (k j : K) : Rˣ :=
  if j = k then e k * ∏ i, g i ^ (-s.state.exchange.matrix i k)
  else
    Units.map c'.toScalar.toMonoidHom (c'.normalizer ((s'.state.polynomial j).dilate
      ((s'.state.polynomial k).dilationFactor (s'.state.dividedColumn j (row k))))) *
    e j *
    (Units.map c.toScalar.toMonoidHom (c.normalizer ((s.state.polynomial j).dilate
      ((s.state.polynomial k).dilationFactor (s.state.dividedColumn j (row k))))))⁻¹

@[simp]
theorem mutatedPolyGauge_self (s : Seed c row u B) (s' : Seed c' row u B)
    (g : I → Rˣ) (e : K → Rˣ) (k : K) :
    mutatedPolyGauge s s' g e k k = e k * ∏ i, g i ^ (-s.state.exchange.matrix i k) := by
  simp [mutatedPolyGauge]

theorem mutatedPolyGauge_of_ne (s : Seed c row u B) (s' : Seed c' row u B)
    (g : I → Rˣ) (e : K → Rˣ) {k j : K} (hj : j ≠ k) :
    mutatedPolyGauge s s' g e k j =
      Units.map c'.toScalar.toMonoidHom (c'.normalizer ((s'.state.polynomial j).dilate
        ((s'.state.polynomial k).dilationFactor (s'.state.dividedColumn j (row k))))) *
      e j *
      (Units.map c.toScalar.toMonoidHom (c.normalizer ((s.state.polynomial j).dilate
        ((s.state.polynomial k).dilationFactor (s.state.dividedColumn j (row k))))))⁻¹ := by
  simp [mutatedPolyGauge, hj]

private theorem mutated_dilation_prod_eq {g : I → Rˣ}
    (s : Seed c row u B) {k j : K} (hj : j ≠ k) :
    (g (row k) ^ s.state.dividedColumn j (row k))⁻¹ *
      (∏ i, (g i ^ (s.state.exchange.matrix i k)⁻) ^ s.state.dividedColumn j (row k)) *
      (g (row k) ^ s.state.dividedColumn j (row k))⁻¹ *
      ∏ i, g i ^ (-(s.state.mutation c k).dividedColumn j i) =
      (∏ i, g i ^ (-s.state.exchange.matrix i k)) ^ (s.state.dividedColumn j (row k))⁺ *
        ∏ i, g i ^ (-s.state.dividedColumn j i) := by
  set b := s.state.dividedColumn j (row k)
  rw [← Finset.prod_zpow, mul_assoc (_ * _) (_ ^ _)⁻¹ _]
  have hL :
      ((g (row k) ^ b)⁻¹ * ∏ i, (g i ^ (s.state.exchange.matrix i k)⁻) ^ b) *
        ((g (row k) ^ b)⁻¹ * ∏ i, g i ^ (-(s.state.mutation c k).dividedColumn j i)) =
      (g (row k) ^ b)⁻¹ * (g (row k) ^ b)⁻¹ *
        ∏ i, (g i ^ (s.state.exchange.matrix i k)⁻) ^ b *
          g i ^ (-(s.state.mutation c k).dividedColumn j i) := by
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  rw [hL, ← Finset.prod_mul_distrib]
  simp only [← zpow_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (row k)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (row k)), ← mul_assoc]
  have hrow : (g (row k) ^ b)⁻¹ * (g (row k) ^ b)⁻¹ *
      (g (row k) ^ ((s.state.exchange.matrix (row k) k)⁻ * b) *
        g (row k) ^ (-(s.state.mutation c k).dividedColumn j (row k))) =
      g (row k) ^ (-s.state.exchange.matrix (row k) k * (b⁺ : ℤ)) *
        g (row k) ^ (-s.state.dividedColumn j (row k)) := by
    simp [s.state.exchange.matrix_row_self, b]
  rw [hrow]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i ≠ row k := Finset.ne_of_mem_erase hi
  rw [← zpow_add, ← zpow_add, s.state.dividedColumn_mutation c k j i]
  simp only [hik, hj, or_self, ↓reduceIte, ← mul_posPart_natCast, ← mul_negPart_natCast,
    s.state.mul_dividedColumn]
  congr 1
  have hB := posPart_sub_negPart (s.state.exchange.matrix i k)
  have hb := posPart_sub_negPart (s.state.dividedColumn j (row k))
  linear_combination -(((s.state.dividedColumn j (row k))⁺ : ℤ) * hB +
    (s.state.exchange.matrix i k)⁻ * hb)

private theorem mutated_dilation_eq {g : I → Rˣ} {e : K → Rˣ}
    {s : Seed c row u B} {s' : Seed c' row u B} (h : IsGaugeEquivBy g e s s')
    {k j : K} (hj : j ≠ k) :
    ((s'.state.polynomial k).map c'.toScalar).dilationFactor (s'.state.dividedColumn j (row k)) *
        (∏ i, g i ^ (-s.state.dividedColumn j i)) =
      (∏ i, mutatedCoordGauge s g e k i ^ (-(s.state.mutation c k).dividedColumn j i)) *
        ((s.state.polynomial k).map c.toScalar).dilationFactor
          (s.state.dividedColumn j (row k)) := by
  set b := s.state.dividedColumn j (row k)
  rw [h.dividedColumn_eq j (row k), h.polynomial_eq k, ExchangePolynomial.dilationFactor_scale,
    ExchangePolynomial.dilationFactor_dilate]
  have hdeg : (∏ i, g i ^ (-s.state.dividedColumn k i)) ^
        ((s.state.polynomial k).map c.toScalar).degree =
      ∏ i, g i ^ (-s.state.exchange.matrix i k) := by
    rw [ExchangePolynomial.degree_map, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, neg_mul, mul_comm, s.state.mul_dividedColumn]
  rw [hdeg, mutatedCoordGauge_def, prod_update_zpow, ExchangeData.dividedColumn_mutation_row,
    neg_neg]
  have hy : (gaugeExchangeFactor s g e k) ^ b = e k ^ b * (g (row k) ^ b)⁻¹ *
      ∏ i, (g i ^ (s.state.exchange.matrix i k)⁻) ^ b := by
    simp [gaugeExchangeFactor_def, mul_zpow, inv_zpow', Finset.prod_zpow]
  rw [hy]
  have hprod : (g (row k) ^ b)⁻¹ *
      (∏ i, (g i ^ (s.state.exchange.matrix i k)⁻) ^ b) *
      (g (row k) ^ b)⁻¹ *
      ∏ i, g i ^ (-(s.state.mutation c k).dividedColumn j i) =
      (∏ i, g i ^ (-s.state.exchange.matrix i k)) ^ (b⁺ : ℤ) *
        ∏ i, g i ^ (-s.state.dividedColumn j i) :=
    mutated_dilation_prod_eq s hj
  calc
    e k ^ b *
          ((∏ i, g i ^ (-s.state.exchange.matrix i k)) ^ (b⁺ : ℤ) *
            ((s.state.polynomial k).map c.toScalar).dilationFactor b) *
        ∏ i, g i ^ (-s.state.dividedColumn j i) =
      e k ^ b *
          ((∏ i, g i ^ (-s.state.exchange.matrix i k)) ^ (b⁺ : ℤ) *
            ∏ i, g i ^ (-s.state.dividedColumn j i)) *
        ((s.state.polynomial k).map c.toScalar).dilationFactor b := by ac_rfl
    _ = e k ^ b *
          ((g (row k) ^ b)⁻¹ *
            (∏ i, (g i ^ (s.state.exchange.matrix i k)⁻) ^ b) *
            (g (row k) ^ b)⁻¹ *
            ∏ i, g i ^ (-(s.state.mutation c k).dividedColumn j i)) *
        ((s.state.polynomial k).map c.toScalar).dilationFactor b := by rw [hprod]
    _ = e k ^ b * (g (row k) ^ b)⁻¹ * (∏ i, (g i ^ (s.state.exchange.matrix i k)⁻) ^ b) *
          (g (row k) ^ b)⁻¹ * (∏ i, g i ^ (-(s.state.mutation c k).dividedColumn j i)) *
        ((s.state.polynomial k).map c.toScalar).dilationFactor b := by ac_rfl

private theorem mutated_polynomial_eq_self {g : I → Rˣ} {e : K → Rˣ}
    {s : Seed c row u B} {s' : Seed c' row u B} (h : IsGaugeEquivBy g e s s') (k : K) :
    ((s'.state.mutation c' k).polynomial k).map c'.toScalar =
      ((((s.state.mutation c k).polynomial k).map c.toScalar).dilate
          (∏ i, mutatedCoordGauge s g e k i ^ (-(s.state.mutation c k).dividedColumn k i))).scale
        (mutatedPolyGauge s s' g e k k) := by
  have hprod : (∏ i, mutatedCoordGauge s g e k i ^ (-(s.state.mutation c k).dividedColumn k i)) =
      (∏ i, g i ^ (-s.state.dividedColumn k i))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hik : i = row k
    · subst hik
      simp
    · simp [mutatedCoordGauge_of_ne _ _ _ _ hik]
  have hdeg : (∏ i, g i ^ (-s.state.dividedColumn k i)) ^
        ((s.state.polynomial k).map c.toScalar).degree =
      ∏ i, g i ^ (-s.state.exchange.matrix i k) := by
    rw [ExchangePolynomial.degree_map, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, neg_mul, mul_comm, s.state.mul_dividedColumn]
  simp only [ExchangeData.mutation_polynomial, ExchangeData.mutatedPolynomial_self,
    ExchangePolynomial.map_reverse, h.polynomial_eq k, ExchangePolynomial.reverse_scale,
    ExchangePolynomial.reverse_dilate, hprod, mutatedPolyGauge_self, hdeg,
    ExchangePolynomial.scale_scale]

private theorem mutated_polynomial_eq_ne {g : I → Rˣ} {e : K → Rˣ}
    {s : Seed c row u B} {s' : Seed c' row u B} (h : IsGaugeEquivBy g e s s')
    {k j : K} (hj : j ≠ k) :
    ((s'.state.mutation c' k).polynomial j).map c'.toScalar =
      ((((s.state.mutation c k).polynomial j).map c.toScalar).dilate
          (∏ i, mutatedCoordGauge s g e k i ^ (-(s.state.mutation c k).dividedColumn j i))).scale
        (mutatedPolyGauge s s' g e k j) := by
  simp only [ExchangeData.mutation_polynomial, ExchangeData.mutatedPolynomial_of_ne _ _ hj,
    CoefficientSystem.normalize_def, ExchangePolynomial.map_scale, ExchangePolynomial.map_dilate,
    ← ExchangePolynomial.dilationFactor_map]
  rw [h.polynomial_eq j, ExchangePolynomial.dilate_scale, ExchangePolynomial.dilate_dilate,
    ExchangePolynomial.scale_scale, ExchangePolynomial.dilate_scale,
    ExchangePolynomial.dilate_dilate, ExchangePolynomial.scale_scale, mutated_dilation_eq h hj,
    mutatedPolyGauge_of_ne s s' g e hj]
  have hscale :
      Units.map c'.toScalar.toMonoidHom (c'.normalizer ((s'.state.polynomial j).dilate
        ((s'.state.polynomial k).dilationFactor (s'.state.dividedColumn j (row k))))) *
        e j *
        (Units.map c.toScalar.toMonoidHom (c.normalizer ((s.state.polynomial j).dilate
          ((s.state.polynomial k).dilationFactor (s.state.dividedColumn j (row k))))))⁻¹ *
        Units.map c.toScalar.toMonoidHom (c.normalizer ((s.state.polynomial j).dilate
          ((s.state.polynomial k).dilationFactor (s.state.dividedColumn j (row k))))) =
      Units.map c'.toScalar.toMonoidHom (c'.normalizer ((s'.state.polynomial j).dilate
        ((s'.state.polynomial k).dilationFactor (s'.state.dividedColumn j (row k))))) * e j := by
    group
  rw [hscale]

/-- Seed mutation preserves gauge equivalence across arbitrary coefficient systems and
normalizers. -/
theorem IsGaugeEquivBy.mutation {g : I → Rˣ} {e : K → Rˣ}
    {s : Seed c row u B} {s' : Seed c' row u B} (h : IsGaugeEquivBy g e s s') (k : K)
    (hE : IsUnit (s.exchangeElement k)) (hE' : IsUnit (s'.exchangeElement k)) :
    IsGaugeEquivBy (mutatedCoordGauge s g e k) (mutatedPolyGauge s s' g e k)
      (s.mutation k hE) (s'.mutation k hE') := by
  refine IsGaugeEquivBy.of_coordinate ?_ ?_ ?_ ?_
  · simp [h.matrix_eq]
  · apply (LinearMap.BilinForm.toMatrix Finsupp.basisSingleOne).injective
    rw [← Seed.formMatrix_def, ← Seed.formMatrix_def, formMatrix_mutation, formMatrix_mutation,
      h.matrix_eq, h.formMatrix_eq]
  · intro i
    by_cases hi : i = row k
    · subst hi
      apply Units.ext
      simpa [Units.coe_map, Algebra.smul_def] using h.exchangeElement_eq k
    · rw [mutation_chart_monomial_of_apply_eq_zero _ _ _ (by simp [hi]),
        mutation_chart_monomial_of_apply_eq_zero _ _ _ (by simp [hi]),
        mutatedCoordGauge_of_ne _ _ _ _ hi, h.coordinate_eq i]
  · intro j
    rw [Seed.mutation_state, Seed.mutation_state]
    by_cases hj : j = k
    · subst hj
      exact mutated_polynomial_eq_self h j
    · exact mutated_polynomial_eq_ne h hj

/-- Any pair of mutations in the same direction from gauge-equivalent seeds remain gauge
equivalent. -/
theorem IsGaugeEquivBy.of_isMutation {g : I → Rˣ} {e : K → Rˣ}
    {s : Seed c row u B} {s' : Seed c' row u B} (h : IsGaugeEquivBy g e s s')
    {k : K} {t : Seed c row u B} {t' : Seed c' row u B}
    (ht : s.IsMutation k t) (ht' : s'.IsMutation k t') :
    IsGaugeEquivBy (mutatedCoordGauge s g e k) (mutatedPolyGauge s s' g e k) t t' := by
  rw [ht.eq_mutation, ht'.eq_mutation]
  exact h.mutation k ht.isUnit_exchangeElement ht'.isUnit_exchangeElement

theorem IsGaugeEquiv.exists_isMutation_iff {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') (k : K) :
    (∃ t', s'.IsMutation k t') ↔ ∃ t, s.IsMutation k t := by
  simp only [Seed.exists_isMutation_iff, h.isUnit_exchangeElement_iff]

theorem IsGaugeEquiv.mutation {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') (k : K)
    (hE : IsUnit (s.exchangeElement k)) (hE' : IsUnit (s'.exchangeElement k)) :
    (s.mutation k hE).IsGaugeEquiv (s'.mutation k hE') :=
  let ⟨_, _, hge⟩ := h
  (hge.mutation k hE hE').isGaugeEquiv

theorem IsGaugeEquiv.of_isMutation {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') {k : K} {t : Seed c row u B} {t' : Seed c' row u B}
    (ht : s.IsMutation k t) (ht' : s'.IsMutation k t') : t.IsGaugeEquiv t' :=
  let ⟨_, _, hge⟩ := h
  (hge.of_isMutation ht ht').isGaugeEquiv

theorem IsGaugeEquiv.exists_isMutation {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') {k : K} {t : Seed c row u B} (ht : s.IsMutation k t) :
    ∃ t' : Seed c' row u B, s'.IsMutation k t' ∧ t.IsGaugeEquiv t' := by
  have hE' : IsUnit (s'.exchangeElement k) :=
    (h.isUnit_exchangeElement_iff k).mpr ht.isUnit_exchangeElement
  exact ⟨_, s'.isMutation_mutation k hE', h.of_isMutation ht (s'.isMutation_mutation k hE')⟩

/-- Every finite mutation path from `s` is matched by a finite mutation path from any
gauge-equivalent seed `s'`, preserving gauge equivalence at the endpoints. -/
theorem IsGaugeEquiv.exists_reflTransGen_isMutation {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') {t : Seed c row u B}
    (ht : Relation.ReflTransGen (fun a b ↦ ∃ k, a.IsMutation k b) s t) :
    ∃ t' : Seed c' row u B,
      Relation.ReflTransGen (fun a b ↦ ∃ k, a.IsMutation k b) s' t' ∧ t.IsGaugeEquiv t' := by
  induction ht with
  | refl => exact ⟨s', .refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨u₁, hu₁, hgu₁⟩ := ih
    obtain ⟨k, hk⟩ := hstep
    obtain ⟨v₁, hv₁, hgv₁⟩ := hgu₁.exists_isMutation hk
    exact ⟨v₁, hu₁.tail ⟨k, hv₁⟩, hgv₁⟩

/-- Gauge-equivalent seeds have the same one-step chart intersection over `R`. -/
theorem IsGaugeEquiv.iInf_isMutation_chartAlgebra_eq {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') (S : Set {i : I // i ∉ Set.range row}) :
    (⨅ t' : {t' : Seed c' row u B // ∃ k, s'.IsMutation k t'}, t'.val.chartAlgebra S) =
      ⨅ t : {t : Seed c row u B // ∃ k, s.IsMutation k t}, t.val.chartAlgebra S := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨t, k, hk⟩ ↦ ?_
    obtain ⟨t', ht', hg⟩ := h.exists_isMutation hk
    rw [← hg.chartAlgebra_eq S]
    exact iInf_le (fun u : {t' : Seed c' row u B // ∃ k, s'.IsMutation k t'} ↦ u.val.chartAlgebra S)
      ⟨t', k, ht'⟩
  · refine le_iInf fun ⟨t', k, hk'⟩ ↦ ?_
    obtain ⟨t, ht, hg⟩ := h.symm.exists_isMutation hk'
    rw [← hg.chartAlgebra_eq S]
    exact iInf_le (fun u : {t : Seed c row u B // ∃ k, s.IsMutation k t} ↦ u.val.chartAlgebra S)
      ⟨t, k, ht⟩

private theorem iInf_reflTransGen_chartAlgebra_le {𝕂 𝕂' R I K B : Type*}
    [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂'] [CommSemiring R] [Fintype I]
    [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
    {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R} {row : K ↪ I} {u : Rˣ}
    {s : Seed c row u B} {s' : Seed c' row u B} (h : s.IsGaugeEquiv s')
    (S : Set {i : I // i ∉ Set.range row}) :
    (⨅ t' : {t' : Seed c' row u B //
        Relation.ReflTransGen (fun a b ↦ ∃ k, a.IsMutation k b) s' t'}, t'.val.chartAlgebra S) ≤
      ⨅ t : {t : Seed c row u B //
        Relation.ReflTransGen (fun a b ↦ ∃ k, a.IsMutation k b) s t}, t.val.chartAlgebra S := by
  refine le_iInf fun ⟨t, ht⟩ ↦ ?_
  obtain ⟨t', ht', hg⟩ := h.exists_reflTransGen_isMutation ht
  exact iInf_le_of_le ⟨t', ht'⟩ (hg.chartAlgebra_eq S).le

/-- Gauge-equivalent seeds have the same upper cluster algebra over `R`. -/
theorem IsGaugeEquiv.iInf_reflTransGen_chartAlgebra_eq {s : Seed c row u B}
    {s' : Seed c' row u B} (h : s.IsGaugeEquiv s') (S : Set {i : I // i ∉ Set.range row}) :
    (⨅ t' : {t' : Seed c' row u B //
        Relation.ReflTransGen (fun a b ↦ ∃ k, a.IsMutation k b) s' t'}, t'.val.chartAlgebra S) =
      ⨅ t : {t : Seed c row u B //
        Relation.ReflTransGen (fun a b ↦ ∃ k, a.IsMutation k b) s t}, t.val.chartAlgebra S :=
  le_antisymm (iInf_reflTransGen_chartAlgebra_le h S)
    (iInf_reflTransGen_chartAlgebra_le h.symm S)

private def reachableGenerators {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
    [Fintype I] [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
    {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
    (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row}) : Set B :=
  {v | ∃ t, Relation.ReflTransGen (fun a b ↦ ∃ k, a.IsMutation k b) s t ∧
      ∃ k, v = (t.chart.monomial (Finsupp.single (row k) 1) : B)} ∪
    {v | ∃ j : {i : I // i ∉ Set.range row},
      v = (s.chart.monomial (Finsupp.single j.val 1) : B) ∨
      (j ∈ S ∧ v = (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B))}

private theorem adjoin_reachableGenerators_le {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') (S : Set {i : I // i ∉ Set.range row}) :
    Algebra.adjoin R (reachableGenerators s' S) ≤ Algebra.adjoin R (reachableGenerators s S) := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨t', ht', k, rfl⟩ | ⟨j, rfl | ⟨hj, rfl⟩⟩)
  · obtain ⟨t, ht, hg⟩ := h.symm.exists_reflTransGen_isMutation ht'
    obtain ⟨g, _, hge⟩ := hg
    rw [hge.symm.val_coordinate_eq]
    exact Subalgebra.smul_mem _
      (Algebra.subset_adjoin (Or.inl ⟨t, ht, k, rfl⟩)) _
  · obtain ⟨g, _, hge⟩ := h
    rw [hge.val_coordinate_eq]
    exact Subalgebra.smul_mem _
      (Algebra.subset_adjoin (Or.inr ⟨j, Or.inl rfl⟩)) _
  · obtain ⟨g, _, hge⟩ := h
    have hinv : (((s'.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) =
        (((g j.val)⁻¹ : Rˣ) : R) •
          (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) := by
      have h' := congrArg (fun u : Bˣ ↦ ((u⁻¹ : Bˣ) : B)) (hge.coordinate_eq j.val)
      simpa [mul_inv_rev, Units.val_mul, Algebra.smul_def, Algebra.commutes] using h'
    rw [hinv]
    exact Subalgebra.smul_mem _
      (Algebra.subset_adjoin (Or.inr ⟨j, Or.inr ⟨hj, rfl⟩⟩)) _

/-- Gauge-equivalent seeds generate the same cluster algebra over `R`. -/
theorem IsGaugeEquiv.adjoin_reachable_eq {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') (S : Set {i : I // i ∉ Set.range row}) :
    Algebra.adjoin R
      ({v | ∃ t', Relation.ReflTransGen (fun a b ↦ ∃ k, a.IsMutation k b) s' t' ∧
          ∃ k, v = (t'.chart.monomial (Finsupp.single (row k) 1) : B)} ∪
        {v | ∃ j : {i : I // i ∉ Set.range row},
          v = (s'.chart.monomial (Finsupp.single j.val 1) : B) ∨
          (j ∈ S ∧ v = (((s'.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B))}) =
      Algebra.adjoin R
        ({v | ∃ t, Relation.ReflTransGen (fun a b ↦ ∃ k, a.IsMutation k b) s t ∧
            ∃ k, v = (t.chart.monomial (Finsupp.single (row k) 1) : B)} ∪
          {v | ∃ j : {i : I // i ∉ Set.range row},
            v = (s.chart.monomial (Finsupp.single j.val 1) : B) ∨
            (j ∈ S ∧ v = (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B))}) :=
  le_antisymm (adjoin_reachableGenerators_le h S) (adjoin_reachableGenerators_le h.symm S)

end Mutation

/-! ### Reduction to the scalar system and gauge action -/

section ScalarSystem

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I] [DecidableEq I]
  [Semiring B] [Algebra R B] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- View any seed `s` over `(R, u)` in `B` as a seed of the scalar system
`CoefficientSystem.trivial R`, keeping its chart, form, matrix, and scalarized polynomials. -/
noncomputable def toScalarSystem (s : Seed c row u B) :
    Seed (CoefficientSystem.trivial R) row u B where
  state := s.state.map c.toScalar
  isNormalized := ExchangeData.isNormalized_trivial _
  form := s.form
  isAlt := s.isAlt
  weights := s.weights
  compatibility := by simpa using s.compatibility
  chart := s.chart

@[simp]
theorem toScalarSystem_state (s : Seed c row u B) :
    s.toScalarSystem.state = s.state.map c.toScalar :=
  (rfl)

@[simp]
theorem toScalarSystem_form (s : Seed c row u B) : s.toScalarSystem.form = s.form :=
  (rfl)

@[simp]
theorem toScalarSystem_weights (s : Seed c row u B) : s.toScalarSystem.weights = s.weights :=
  (rfl)

@[simp]
theorem toScalarSystem_monomial (s : Seed c row u B) (a : I →₀ ℤ) :
    s.toScalarSystem.chart.monomial a = s.chart.monomial a :=
  (rfl)

@[simp]
theorem exchangeElement_toScalarSystem (s : Seed c row u B) (k : K) :
    s.toScalarSystem.exchangeElement k = s.exchangeElement k := by
  simp [Seed.exchangeElement_def]

@[simp]
theorem admissible_toScalarSystem_iff (s : Seed c row u B) :
    s.toScalarSystem.Admissible ↔ s.Admissible := by
  simp [Seed.admissible_iff, ExchangeData.valueAtOne_def]

@[simp]
theorem chartAlgebra_toScalarSystem (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.toScalarSystem.chartAlgebra S = s.chartAlgebra S := by
  simp [Seed.chartAlgebra_def]

/-- Every seed is gauge equivalent with trivial gauge `(1, 1)` to its scalar reduction
`toScalarSystem`. -/
theorem isGaugeEquivBy_toScalarSystem (s : Seed c row u B) :
    IsGaugeEquivBy (1 : I → Rˣ) (1 : K → Rˣ) s s.toScalarSystem where
  matrix_eq := by simp
  form_eq := toScalarSystem_form s
  monomial_eq a := by simp
  polynomial_eq k := by simp

theorem isGaugeEquiv_toScalarSystem (s : Seed c row u B) :
    s.IsGaugeEquiv s.toScalarSystem :=
  s.isGaugeEquivBy_toScalarSystem.isGaugeEquiv

/-- Apply an explicit gauge `(g, e)` to a seed of the scalar system `CoefficientSystem.trivial R`.
-/
noncomputable def gauge (s : Seed (CoefficientSystem.trivial R) row u B)
    (g : I → Rˣ) (e : K → Rˣ) : Seed (CoefficientSystem.trivial R) row u B where
  state :=
    { exchange := s.state.exchange
      polynomial := fun k ↦
        ((s.state.polynomial k).dilate
          (∏ i, g i ^ (-s.state.dividedColumn k i))).scale (e k)
      degree_dvd := fun i k ↦ by simpa using s.state.degree_dvd i k }
  isNormalized := ExchangeData.isNormalized_trivial _
  form := s.form
  isAlt := s.isAlt
  weights := s.weights
  compatibility := s.compatibility
  chart := s.chart.scale (gaugeChar g)

@[simp]
theorem gauge_exchange (s : Seed (CoefficientSystem.trivial R) row u B)
    (g : I → Rˣ) (e : K → Rˣ) : (s.gauge g e).state.exchange = s.state.exchange :=
  (rfl)

@[simp]
theorem gauge_polynomial (s : Seed (CoefficientSystem.trivial R) row u B)
    (g : I → Rˣ) (e : K → Rˣ) (k : K) :
    (s.gauge g e).state.polynomial k =
      ((s.state.polynomial k).dilate (∏ i, g i ^ (-s.state.dividedColumn k i))).scale (e k) :=
  (rfl)

@[simp]
theorem gauge_form (s : Seed (CoefficientSystem.trivial R) row u B)
    (g : I → Rˣ) (e : K → Rˣ) : (s.gauge g e).form = s.form :=
  (rfl)

@[simp]
theorem gauge_weights (s : Seed (CoefficientSystem.trivial R) row u B)
    (g : I → Rˣ) (e : K → Rˣ) : (s.gauge g e).weights = s.weights :=
  (rfl)

@[simp]
theorem gauge_monomial (s : Seed (CoefficientSystem.trivial R) row u B)
    (g : I → Rˣ) (e : K → Rˣ) (a : I →₀ ℤ) :
    (s.gauge g e).chart.monomial a =
      Units.map (algebraMap R B) (∏ i, g i ^ a i) * s.chart.monomial a := by
  simp [gauge]

@[simp]
theorem gauge_one_one (s : Seed (CoefficientSystem.trivial R) row u B) :
    s.gauge 1 1 = s := by
  apply Seed.ext
  · ext : 2 <;> simp
  · rfl
  · intro a; simp

@[simp]
theorem gauge_gauge (s : Seed (CoefficientSystem.trivial R) row u B)
    (g₁ g₂ : I → Rˣ) (e₁ e₂ : K → Rˣ) :
    (s.gauge g₁ e₁).gauge g₂ e₂ = s.gauge (g₂ * g₁) (e₂ * e₁) := by
  apply Seed.ext
  · ext : 1
    · rfl
    · funext k
      have hdiv : (s.gauge g₁ e₁).state.dividedColumn k = s.state.dividedColumn k := by
        funext i; simp [ExchangeData.dividedColumn_def]
      rw [gauge_polynomial, gauge_polynomial, gauge_polynomial, hdiv,
        ExchangePolynomial.dilate_scale, ExchangePolynomial.dilate_dilate,
        ExchangePolynomial.scale_scale]
      congr 2
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [mul_zpow, mul_comm]
  · rfl
  · intro a
    rw [gauge_monomial, gauge_monomial, gauge_monomial, ← mul_assoc, ← map_mul]
    congr 2
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [mul_zpow]

/-- Gauging a scalar-system seed produces an explicitly gauge-equivalent seed. -/
theorem isGaugeEquivBy_gauge (s : Seed (CoefficientSystem.trivial R) row u B)
    (g : I → Rˣ) (e : K → Rˣ) : IsGaugeEquivBy g e s (s.gauge g e) where
  matrix_eq := rfl
  form_eq := rfl
  monomial_eq a := by simp
  polynomial_eq k := by simp

theorem isGaugeEquiv_gauge (s : Seed (CoefficientSystem.trivial R) row u B)
    (g : I → Rˣ) (e : K → Rˣ) : s.IsGaugeEquiv (s.gauge g e) :=
  (s.isGaugeEquivBy_gauge g e).isGaugeEquiv

/-- In the scalar system, any gauge equivalence with the same symmetrizer is given by `gauge`. -/
theorem IsGaugeEquivBy.eq_gauge {g : I → Rˣ} {e : K → Rˣ}
    {s s' : Seed (CoefficientSystem.trivial R) row u B} (h : IsGaugeEquivBy g e s s')
    (hsym : s'.state.exchange.symmetrizer = s.state.exchange.symmetrizer) :
    s' = s.gauge g e := by
  apply Seed.ext
  · refine ExchangeData.ext (ExchangeMatrix.ext h.matrix_eq hsym) (funext fun k ↦ ?_)
    simpa using h.polynomial_eq k
  · exact h.form_eq
  · intro a
    simpa using h.monomial_eq a

end ScalarSystem

/-! ### Functoriality along ambient and coefficient maps -/

section Functoriality

variable {𝕂 𝕂' R I K B C : Type*} [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂']
  [CommSemiring R] [Fintype I] [DecidableEq I]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
  {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R}
  {row : K ↪ I} {u : Rˣ}

/-- Injective ambient algebra maps preserve explicit gauge equivalence. -/
theorem IsGaugeEquivBy.map {g : I → Rˣ} {e : K → Rˣ}
    {s : Seed c row u B} {s' : Seed c' row u B} (h : IsGaugeEquivBy g e s s')
    (f : B →ₐ[R] C) (hf : Function.Injective f) :
    IsGaugeEquivBy g e (s.map f hf) (s'.map f hf) where
  matrix_eq := by simpa using h.matrix_eq
  form_eq := by simpa using h.form_eq
  monomial_eq a := by
    apply Units.ext
    simpa [Units.coe_map, Algebra.smul_def] using congrArg f (h.val_monomial_eq a)
  polynomial_eq := by simpa using h.polynomial_eq

theorem IsGaugeEquiv.map {s : Seed c row u B} {s' : Seed c' row u B}
    (h : s.IsGaugeEquiv s') (f : B →ₐ[R] C) (hf : Function.Injective f) :
    (s.map f hf).IsGaugeEquiv (s'.map f hf) :=
  let ⟨_, _, hge⟩ := h
  (hge.map f hf).isGaugeEquiv

/-- Changing coefficient presentation along a coefficient-system homomorphism gives a
gauge-equivalent seed with trivial gauge `(1, 1)`. -/
theorem isGaugeEquivBy_mapCoefficients (s : Seed c row u B) (f : c.Hom c') :
    IsGaugeEquivBy (1 : I → Rˣ) (1 : K → Rˣ) s (s.mapCoefficients f) where
  matrix_eq := by simp
  form_eq := Seed.mapCoefficients_form s f
  monomial_eq a := by simp
  polynomial_eq k := by
    simp only [Seed.mapCoefficients_state, ExchangeData.map_polynomial,
      ExchangePolynomial.map_map, Pi.one_apply, one_zpow, Finset.prod_const_one,
      ExchangePolynomial.dilate_one, ExchangePolynomial.scale_one]
    congr 1
    exact f.toScalar_comp

theorem isGaugeEquiv_mapCoefficients (s : Seed c row u B) (f : c.Hom c') :
    s.IsGaugeEquiv (s.mapCoefficients f) :=
  (isGaugeEquivBy_mapCoefficients s f).isGaugeEquiv

end Functoriality

/-! ### Checks -/

section Check

/-- Over `ℚ` in rank one with zero exchange matrix, scaling `H = 1 + 2 T` by `1 / 3` produces
a gauge-equivalent seed whose exchange element scales from `3 X⁻¹` to `X⁻¹`, and mutating both
seeds preserves gauge equivalence. -/
example :
    let e : ℚˣ := Units.mk0 (1 / 3 : ℚ) (by norm_num)
    let H : ExchangePolynomial ℚ :=
      ExchangePolynomial.binomial (Units.mk0 (2 : ℚ) (by norm_num))
    let d : ExchangeData ℚ (Function.Embedding.refl Unit) :=
      { exchange := ⟨0, fun _ ↦ 1, ⟨by decide, by decide⟩⟩
        polynomial := fun _ ↦ H
        degree_dvd := fun _ _ ↦ dvd_zero _ }
    let s : Seed (CoefficientSystem.trivial ℚ) (Function.Embedding.refl Unit) (1 : ℚˣ)
        (QuantumTorus ℚ (Unit →₀ ℤ) (1 : ℚˣ) 0) :=
      { state := d
        isNormalized := ExchangeData.isNormalized_trivial d
        form := 0
        isAlt := fun _ ↦ rfl
        weights := 0
        compatibility := Matrix.isColumnCompatible_zero _ _
        chart := BasedChart.canonical 1 0 }
    let s' := s.gauge 1 (fun _ ↦ e)
    let hE : IsUnit (s.exchangeElement ()) := by
      have hex : s.exchangeElement () = (3 : ℚ) •
          ((BasedChart.canonical (1 : ℚˣ) (0 : LinearMap.BilinForm ℤ (Unit →₀ ℤ))).monomial
            (Finsupp.single () (-1)) : QuantumTorus ℚ (Unit →₀ ℤ) 1 0) := by
        rw [s.exchangeElement_of_column_eq_zero (fun _ ↦ rfl)]
        norm_num [s, d, H, ExchangeData.valueAtOne_of_binomial _ _ (Units.mk0 (2 : ℚ) _)]
      rw [hex, Algebra.smul_def]
      exact ((Units.mk0 (3 : ℚ) (by norm_num)).isUnit.map (algebraMap ℚ _)).mul
        (Units.isUnit _)
    let hE' : IsUnit (s'.exchangeElement ()) :=
      ((s.isGaugeEquivBy_gauge 1 (fun _ ↦ e)).isUnit_exchangeElement_iff ()).mpr hE
    IsGaugeEquivBy 1 (fun _ ↦ e) s s' ∧
      s'.exchangeElement () =
        ((BasedChart.canonical (1 : ℚˣ) (0 : LinearMap.BilinForm ℤ (Unit →₀ ℤ))).monomial
          (Finsupp.single () (-1)) : QuantumTorus ℚ (Unit →₀ ℤ) 1 0) ∧
      IsGaugeEquivBy (fun _ ↦ e) (fun _ ↦ e) (s.mutation () hE) (s'.mutation () hE') := by
  intro e H d s s' hE hE'
  have hg : IsGaugeEquivBy 1 (fun _ ↦ e) s s' := s.isGaugeEquivBy_gauge 1 (fun _ ↦ e)
  refine ⟨hg, ?_, ?_⟩
  · have hex : s.exchangeElement () = (3 : ℚ) •
        ((BasedChart.canonical (1 : ℚˣ) (0 : LinearMap.BilinForm ℤ (Unit →₀ ℤ))).monomial
          (Finsupp.single () (-1)) : QuantumTorus ℚ (Unit →₀ ℤ) 1 0) := by
      rw [s.exchangeElement_of_column_eq_zero (fun _ ↦ rfl)]
      norm_num [s, d, H, ExchangeData.valueAtOne_of_binomial _ _ (Units.mk0 (2 : ℚ) _)]
    rw [hg.exchangeElement_eq (), hex, smul_smul]
    simp [gaugeExchangeFactor, s, d, e]
  · have hcoord : s.mutatedCoordGauge 1 (fun _ ↦ e) () = fun _ ↦ e := by
      funext ⟨⟩
      simp [mutatedCoordGauge, gaugeExchangeFactor, s, d]
    have heq : s.mutatedPolyGauge s' 1 (fun _ ↦ e) () = fun _ ↦ e := by
      funext ⟨⟩
      simp [mutatedPolyGauge, s, d]
    have hgmut := hg.mutation () hE hE'
    rw [hcoord, heq] at hgmut
    exact hgmut

end Check

end TauCeti.Seed
