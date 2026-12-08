/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.UniversalCoefficients
public import TauCeti.Algebra.Cluster.Seed.Mutation
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The polynomial seed over universal coefficients

The universal polynomials define a classical seed in the fraction field of the Laurent
ring over the universal coefficient ring. The chart sends each monomial to its image
under the fraction-ring inclusion. Even on zero exchange columns, the coefficient sum
is nonzero, so the seed is admissible. This gives a domain model from which finite
Laurent representatives can be specialized to seeds over rings with zero divisors.
-/

public section

namespace TauCeti.UniversalCoefficientRing

variable {K I : Type*} {r : K → ℕ} [Fintype I] [DecidableEq I] {row : K ↪ I}

/-- The classical initial seed over the universal coefficient ring, in the fraction field of
its Laurent ring. The form and compatibility weights are zero. -/
noncomputable def seed (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) :
    Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I)) where
  state := exchangeData B r hr hd
  isNormalized := (exchangeData B r hr hd).isNormalized_trivial
  form := 0
  isAlt := LinearMap.BilinForm.isAlt_zero
  weights := 0
  compatibility := by simp
  chart :=
    let e := QuantumTorus.untwistedEquiv (R := UniversalCoefficientRing r)
      (L := I →₀ ℤ) 1 0 (by simp)
    let f := IsScalarTower.toAlgHom (UniversalCoefficientRing r)
      (LaurentRing (UniversalCoefficientRing r) I) (FractionRing
        (LaurentRing (UniversalCoefficientRing r) I))
    have hf : Function.Injective f := by
      dsimp only [f]
      rw [IsScalarTower.coe_toAlgHom']
      exact IsFractionRing.injective (LaurentRing (UniversalCoefficientRing r) I)
        (FractionRing (LaurentRing (UniversalCoefficientRing r) I))
    BasedChart.ofInjective (f.comp e.toAlgHom) (by
      rw [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
      exact hf.comp e.injective)

/-- The initial seed has the universal exchange data. -/
@[simp]
theorem seed_state (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) :
    (seed B r hr hd).state = exchangeData B r hr hd :=
  (rfl)

/-- The initial seed uses the zero form. -/
@[simp]
theorem seed_form (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) : (seed B r hr hd).form = 0 :=
  (rfl)

/-- The compatibility weights of the initial seed vanish. -/
@[simp]
theorem seed_weights (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) : (seed B r hr hd).weights = 0 :=
  (rfl)

/-- Normalized monomials of the universal seed are the images of the Laurent basis monomials
under the fraction-ring inclusion. -/
@[simp]
theorem val_seed_chart_monomial (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (a : I →₀ ℤ) :
    ((seed B r hr hd).chart.monomial a :
      FractionRing (LaurentRing (UniversalCoefficientRing r) I)) =
      algebraMap (LaurentRing (UniversalCoefficientRing r) I) _
        (AddMonoidAlgebra.single a 1) := by
  dsimp only [seed]
  rw [BasedChart.ofInjective_monomial]
  simp

/-- The universal source seed is admissible for every exchange matrix, including matrices with
zero columns. -/
theorem seed_admissible (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) : (seed B r hr hd).Admissible := by
  rw [Seed.admissible_iff]
  intro k _
  have h := valueAtOne_exchangeData_ne_zero B hr hd k
  exact ((map_ne_zero_iff _ (seed B r hr hd).chart.algebraMap_injective).2
    (by simpa using h)).isUnit

end TauCeti.UniversalCoefficientRing
