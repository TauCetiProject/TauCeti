/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra

/-!
# Laurent evaluation of classical seed charts

At parameter one the based chart of a seed evaluates ordinary Laurent polynomials
injectively in the ambient semiring, identifying the Laurent ring with the full-inversion chart
algebra (`TauCeti.Seed.laurentChartEquiv`). Clearing the old coordinate in an exchange evaluates
the formal exchange numerator in this chart.
-/

public section

namespace TauCeti.Seed

open LaurentRing

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I}

/-- At unit parameter one, a based seed chart evaluates the ordinary Laurent ring. -/
noncomputable def laurentChart (s : Seed c row 1 B) : LaurentRing R I →ₐ[R] B :=
  (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) s.chart).val

/-- The Laurent chart is the untwisting of the based seed chart at unit parameter one. -/
theorem laurentChart_eq_untwistedEquiv (s : Seed c row 1 B) :
    s.laurentChart = (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) s.chart).val :=
  (rfl)

/-- The Laurent chart evaluates after retwisting the monomials at parameter one. -/
theorem laurentChart_eq_eval_comp (s : Seed c row 1 B) :
    s.laurentChart = s.chart.eval.comp
      (QuantumTorus.untwistedEquiv (1 : Rˣ) s.form (fun _ _ ↦ one_zpow _)).symm.toAlgHom :=
  BasedChart.untwistedEquiv_apply _ _

/-- A Laurent term of exponent `a` and coefficient `r` evaluates to `r` times the based
monomial at `a`. -/
@[simp] theorem laurentChart_single (s : Seed c row 1 B) (a : I →₀ ℤ) (r : R) :
    s.laurentChart (AddMonoidAlgebra.single a r) = r • (s.chart.monomial a : B) :=
  BasedChart.untwistedEquiv_apply_single _ _ _ _

/-- The Laurent chart sends each variable to the corresponding seed coordinate. -/
@[simp] theorem laurentChart_X (s : Seed c row 1 B) (i : I) :
    s.laurentChart (X i) = (s.chart.monomial (Finsupp.single i 1) : B) := by
  simp [X_def]

/-- The Laurent chart sends an inverse Laurent variable to the inverse seed coordinate. -/
@[simp↓]
theorem laurentChart_inv_unitX (s : Seed c row 1 B) (i : I) :
    s.laurentChart (↑((unitX (R := R) i)⁻¹) : LaurentRing R I) =
      (↑((s.chart.monomial (Finsupp.single i 1))⁻¹) : B) := by
  rw [val_inv_unitX, laurentChart_single, one_smul, Finsupp.single_neg,
    ← s.chart.monomial_inv s.isAlt]

/-- The Laurent chart of a seed is injective. -/
theorem laurentChart_injective (s : Seed c row 1 B) : Function.Injective s.laurentChart :=
  (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) s.chart).property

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
noncomputable def laurentChartEquiv (s : Seed c row 1 B) :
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

/-- The classical exchange element evaluates the formal numerator times the inverse variable. -/
theorem exchangeElement_eq_laurentChart (s : Seed c row 1 B) (k : K) :
    s.exchangeElement k = s.laurentChart
      (rename Subtype.val (s.state.exchangeNumerator c k) *
        (↑((unitX (row k) : (LaurentRing R I)ˣ)⁻¹))) := by
  rw [ExchangeData.rename_exchangeNumerator_mul_inv_unitX, map_sum, exchangeElement_def]
  simp only [laurentChart_single]

/-- When the exchange polynomial in direction `k` has degree one, the exchange element is
represented in the Laurent chart by the two-term sum of its endpoint monomials. -/
theorem exchangeElement_eq_laurentChart_of_degree_one (s : Seed c row 1 B) {k : K}
    (hdeg : (s.state.polynomial k).degree = 1) :
    s.exchangeElement k = s.laurentChart
      (AddMonoidAlgebra.single (s.state.exchangeExponent k 0)
          (c.toScalar ((s.state.polynomial k).coeff 0)) +
        AddMonoidAlgebra.single (s.state.exchangeExponent k 1)
          (c.toScalar ((s.state.polynomial k).coeff 1))) := by
  rw [s.exchangeElement_def k, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [map_add, laurentChart_single]

/-- Multiplying the classical exchange element by the old coordinate evaluates the formal
exchange numerator in the chart. -/
theorem exchangeElement_mul_coordinate_eq_laurentChart (s : Seed c row 1 B) (k : K) :
    s.exchangeElement k * (s.chart.monomial (Finsupp.single (row k) 1) : B) =
      s.laurentChart (rename Subtype.val (s.state.exchangeNumerator c k)) := by
  rw [exchangeElement_eq_laurentChart, ← s.laurentChart_X, ← map_mul, ← val_unitX, mul_assoc,
    Units.inv_mul, mul_one]

/-- At parameter one, clearing the old coordinate gives the chart evaluation of the ordinary
multivariate exchange numerator. -/
theorem exchangeElement_mul_coordinate_eq_laurentChart_toLaurent (s : Seed c row 1 B) (k : K) :
    s.exchangeElement k * (s.chart.monomial (Finsupp.single (row k) 1) : B) =
      s.laurentChart (MvPolynomial.toLaurent (s.state.exchangeNumeratorPolynomial c k)) := by
  rw [ExchangeData.toLaurent_exchangeNumeratorPolynomial,
    exchangeElement_mul_coordinate_eq_laurentChart]

/-- Evaluating a polynomial at elements of a commutative `R`-algebra and applying `f` agrees
with evaluation in the seed chart when `f` sends those elements to the seed coordinates. -/
theorem map_aeval_eq_laurentChart_toLaurent {A : Type*} [CommSemiring A] [Algebra R A]
    (s : Seed c row 1 B) (f : A →ₐ[R] B) (x : I → A)
    (hx : ∀ i, f (x i) = (s.chart.monomial (Finsupp.single i 1) : B))
    (p : MvPolynomial I R) :
    f (MvPolynomial.aeval x p) = s.laurentChart (MvPolynomial.toLaurent p) := by
  have h : f.comp (MvPolynomial.aeval x) = s.laurentChart.comp MvPolynomial.toLaurent :=
    MvPolynomial.algHom_ext fun i ↦ by
      simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.toLaurent_X, laurentChart_X]
        using hx i
  exact DFunLike.congr_fun h p

/-- In a commutative ambient algebra, the Laurent chart evaluates at the seed coordinates. -/
theorem laurentChart_eq_aeval {A : Type*} [CommSemiring A] [Algebra R A]
    (s : Seed c row 1 A) :
    s.laurentChart = LaurentRing.aeval (fun i ↦ s.chart.monomial (Finsupp.single i 1)) :=
  LaurentRing.aeval_unique _ _ s.laurentChart_X

/-- In a commutative ambient algebra, the cleared exchange equals evaluation of the formal
exchange numerator at the other chart coordinates. -/
theorem exchangeElement_mul_coordinate {A : Type*} [CommSemiring A] [Algebra R A]
    (s : Seed c row 1 A) (k : K) :
    s.exchangeElement k * (s.chart.monomial (Finsupp.single (row k) 1) : A) =
      LaurentRing.aeval
        (fun i : {i : I // i ≠ row k} ↦ s.chart.monomial (Finsupp.single i.val 1))
        (s.state.exchangeNumerator c k) := by
  rw [exchangeElement_mul_coordinate_eq_laurentChart, s.laurentChart_eq_aeval,
    LaurentRing.aeval_rename, Function.comp_def]

end TauCeti.Seed
