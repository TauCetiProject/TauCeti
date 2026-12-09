/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.PositiveRational
public import TauCeti.Algebra.Cluster.Seed.Normalized
public import TauCeti.Algebra.Cluster.Seed.Regular

/-!
# Seeds in the positive rational-function semifield

Normalized exchange data over a coefficient semifield give an initial seed over the formal
natural-coefficient monoid semiring. Its chart sends the coordinates to the independent variables
of the positive rational-function semifield. The formal coefficient monomials realize the
multiplicative group of the coefficient semifield, so normalization still uses its own auxiliary
addition.

Because `PosZero P I` is a zero-sum-free semifield,
`TauCeti.Seed.isUnit_exchangeElement_of_subsingleton_addUnits` and
`TauCeti.Seed.existsUnique_isMutation_of_subsingleton_addUnits` apply to every seed in this
ambient semifield. The unique-mutation theorem is in `TauCeti.Algebra.Cluster.Seed.Exchange`.

The initial positive seed generates the ambient positive semifield. Evaluating coordinates
along mutation words recovers Y-seed point transport, and evaluating their Laurent charts
agrees with Laurent evaluation at the transported coordinates.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, §5, for normalized
  coefficients and the exchange relation.
-/

public section

noncomputable section

namespace TauCeti.Seed

variable {P I K : Type*} [CoefficientSemifield P] [Fintype I] [DecidableEq I] {row : K ↪ I}

/-- The initial positive seed with the given normalized data, zero form and
the canonical Laurent chart in the semifield of positive rational functions. -/
def positive (d : ExchangeData (WithZero P) row)
    (hd : d.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)) :
    Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)
      row 1 (PosZero P I) where
  state := d
  isNormalized := hd
  form := 0
  isAlt := fun _ ↦ by simp
  weights := 0
  compatibility := by simp [Matrix.isColumnCompatible_zero]
  chart := (BasedChart.untwistedEquiv (by simp)).symm
    ⟨PosZero.laurentChart, PosZero.laurentChart_injective⟩

variable (d : ExchangeData (WithZero P) row)
  (hd : d.IsNormalized (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits))

@[simp]
theorem positive_state : (positive d hd).state = d :=
  (rfl)

@[simp]
theorem positive_form : (positive d hd).form = 0 :=
  (rfl)

/-- The initial positive seed has zero weights. -/
@[simp]
theorem positive_weights : (positive d hd).weights = 0 :=
  (rfl)

/-- The normalized monomials in the initial positive seed are its formal Laurent monomials. -/
theorem val_positive_chart_monomial (a : I →₀ ℤ) :
    ((positive d hd).chart.monomial a : PosZero P I) =
      PosZero.laurentChart (AddMonoidAlgebra.single a 1) :=
  BasedChart.val_untwistedEquiv_symm_monomial _ _ _

/-- The initial coordinate units are the variables of the positive rational-function semifield. -/
@[simp]
theorem positive_chart_monomial_single (i : I) :
    (positive d hd).chart.monomial (Finsupp.single i 1) = PosZero.X i := by
  apply Units.ext
  rw [val_positive_chart_monomial, ← LaurentRing.X_def, PosZero.laurentChart_X]

section PositiveProperties

variable {P I K : Type*} [CoefficientSemifield P] [Fintype I] [DecidableEq I] {row : K ↪ I}

/-- The Laurent chart of the initial positive seed is the canonical chart of `PosZero`. -/
@[simp]
theorem laurentChart_positive (d : ExchangeData (WithZero P) row)
    (hd : d.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)) :
    (positive d hd).laurentChart = PosZero.laurentChart := by
  apply LaurentRing.algHom_ext
  intro i
  simp

/-- The initial positive seed generates its ambient semifield `PosZero P I`. -/
theorem isGenerating_positive (d : ExchangeData (WithZero P) row)
    (hd : d.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)) :
    (positive d hd).IsGenerating := by
  refine (isGenerating_iff _).mpr ⟨LaurentRing.totalQuotientEquiv, fun p ↦ ?_⟩
  rw [LaurentRing.totalQuotientEquiv_algebraMap, laurentChart_positive]
  apply AlgHom.congr_fun
  apply LaurentRing.algHom_ext
  intro i
  simp [PosZero.val_X, TotalQuotient.val_polynomialX]

/-- The generating equivalence of a positive seed sends each formal variable to its coordinate. -/
@[simp]
theorem IsGenerating.equivPolynomialTotalQuotient_posZero_X
    {c : CoefficientSystem (WithZero P) (MonoidAlgebra ℕ P)}
    {s : Seed c row 1 (PosZero P I)} (hs : s.IsGenerating) (i : I) :
    hs.equivPolynomialTotalQuotient (PosZero.X (P := P) i : PosZero P I) =
      (s.chart.monomial (Finsupp.single i 1) : PosZero P I) := by
  rw [PosZero.val_X, ← TotalQuotient.val_polynomialX,
    hs.equivPolynomialTotalQuotient_polynomialX]

/-- On `PosZero P I`, the polynomial total-quotient equivalence of any generating seed is
`PosZero.eval` at its coordinates. -/
theorem IsGenerating.equivPolynomialTotalQuotient_eq_posZeroEval
    {c : CoefficientSystem (WithZero P) (MonoidAlgebra ℕ P)}
    {s : Seed c row 1 (PosZero P I)} (hs : s.IsGenerating) :
    (hs.equivPolynomialTotalQuotient : PosZero P I →+* PosZero P I) =
      PosZero.eval (PosZero.coefficient I) (fun i ↦ s.chart.monomial (Finsupp.single i 1)) := by
  apply PosZero.hom_ext
  · intro p
    rw [PosZero.eval_coefficient, RingHom.coe_coe, PosZero.val_coefficient]
    exact hs.equivPolynomialTotalQuotient_algebraMap_scalar _
  · intro i
    rw [PosZero.eval_X, RingHom.coe_coe]
    exact hs.equivPolynomialTotalQuotient_posZero_X i

end PositiveProperties

section PositiveYSeed

variable {P K : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]

/-- In the initial positive seed of a Y-seed, the coordinates reached along a mutation word
agree with Y-seed word transport. -/
theorem positive_coordinate_eq_pointMutationWordEquiv (yseed : YSeed K P) {w : List K}
    {t : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)
      (Function.Embedding.refl K) 1 (PosZero P K)}
    (h : (positive (ExchangeData.ofNormalizedBinomials yseed.exchangeMatrix yseed.coefficient)
      (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)).IsMutationWord w t) (i : K) :
    t.chart.monomial (Finsupp.single i 1) =
      yseed.pointMutationWordEquiv (Q := Pos P K) (PosZero.coefficient K) w PosZero.X i := by
  have hφ : (Units.map (algebraMap (MonoidAlgebra ℕ P) (PosZero P K)).toMonoidHom).comp
      (MonoidAlgebra.of ℕ P).toHomUnits = (PosZero.coefficient K : P →* Pos P K) := by
    ext p
    simp [PosZero.val_coefficient]
  have hx : (fun j ↦ (positive (ExchangeData.ofNormalizedBinomials yseed.exchangeMatrix
      yseed.coefficient) (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)).chart.monomial
      (Finsupp.single j 1)) = PosZero.X := funext (positive_chart_monomial_single _ _)
  simpa only [hφ, hx, YSeed.mk] using h.coordinate_eq_pointMutationWordEquiv rfl i

/-- Evaluating the coordinates of a reachable positive seed in a coefficient semifield `Q`
recovers Y-seed word transport in `Q`. -/
theorem posEval_coordinate_eq_pointMutationWordEquiv {Q : Type*} [CoefficientSemifield Q]
    (yseed : YSeed K P) (φ : P →* Q) (x : K → Q) {w : List K}
    {t : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)
      (Function.Embedding.refl K) 1 (PosZero P K)}
    (h : (positive (ExchangeData.ofNormalizedBinomials yseed.exchangeMatrix yseed.coefficient)
      (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)).IsMutationWord w t) (i : K) :
    Pos.eval φ x (t.chart.monomial (Finsupp.single i 1)) =
      yseed.pointMutationWordEquiv φ w x i := by
  have h₁ : (Pos.eval φ x).toMonoidHom.comp (PosZero.coefficient K : P →* Pos P K) = φ := by
    ext p
    simp
  have h₂ : Pos.eval φ x ∘ (PosZero.X : K → Pos P K) = x := by
    funext j
    simp
  rw [positive_coordinate_eq_pointMutationWordEquiv yseed h i,
    ← Function.comp_apply (f := Pos.eval φ x), YSeed.map_pointMutationWordEquiv, h₁, h₂]

/-- Evaluating the coordinates of a reachable positive seed in a zero-sum-free semifield `S`
recovers Y-seed word transport in `Sˣ`. -/
theorem posZeroEval_coordinate_eq_pointMutationWordEquiv {S : Type*} [Semifield S]
    [Subsingleton (AddUnits S)] (yseed : YSeed K P) (φ : P →* Sˣ) (x : K → Sˣ) {w : List K}
    {t : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)
      (Function.Embedding.refl K) 1 (PosZero P K)}
    (h : (positive (ExchangeData.ofNormalizedBinomials yseed.exchangeMatrix yseed.coefficient)
      (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)).IsMutationWord w t) (i : K) :
    PosZero.eval φ x (t.chart.monomial (Finsupp.single i 1) : PosZero P K) =
      (yseed.pointMutationWordEquiv φ w x i : S) := by
  have hmap := h.map_coordinate_eq_pointMutationWordEquiv (PosZero.eval φ x) rfl i
  have hφ : (Units.map ((PosZero.eval φ x).comp
      (algebraMap (MonoidAlgebra ℕ P) (PosZero P K))).toMonoidHom).comp
      (MonoidAlgebra.of ℕ P).toHomUnits = φ := by
    ext p
    simp [MonoidAlgebra.of_apply]
  have hx : (fun j ↦ Units.map (PosZero.eval φ x).toMonoidHom
      ((positive (ExchangeData.ofNormalizedBinomials yseed.exchangeMatrix yseed.coefficient)
        (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)).chart.monomial
        (Finsupp.single j 1))) = x := by
    funext j
    ext
    simp
  rw [hφ, hx] at hmap
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using
    congrArg Units.val hmap

/-- Evaluating the Laurent chart of a reachable positive seed in a zero-sum-free semifield `S`
agrees with Laurent evaluation at the transported coordinates. -/
theorem posZeroEval_laurentChart_eq {S : Type*} [Semifield S] [Subsingleton (AddUnits S)]
    (yseed : YSeed K P) (φ : P →* Sˣ) (x : K → Sˣ) {w : List K}
    {t : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)
      (Function.Embedding.refl K) 1 (PosZero P K)}
    (h : (positive (ExchangeData.ofNormalizedBinomials yseed.exchangeMatrix yseed.coefficient)
      (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _)).IsMutationWord w t)
    (p : LaurentRing (MonoidAlgebra ℕ P) K) :
    letI : Algebra (MonoidAlgebra ℕ P) S :=
      (MonoidAlgebra.lift ℕ S P ((Units.coeHom S).comp φ)).toRingHom.toAlgebra
    PosZero.eval φ x (t.laurentChart p) =
      LaurentRing.aeval (yseed.pointMutationWordEquiv φ w x) p := by
  let : Algebra (MonoidAlgebra ℕ P) S :=
    (MonoidAlgebra.lift ℕ S P ((Units.coeHom S).comp φ)).toRingHom.toAlgebra
  let f : LaurentRing (MonoidAlgebra ℕ P) K →ₐ[MonoidAlgebra ℕ P] S :=
    { (PosZero.eval φ x).comp t.laurentChart.toRingHom with
      commutes' := fun c ↦ by
        have hcomp : (PosZero.eval φ x).comp (algebraMap (MonoidAlgebra ℕ P) (PosZero P K)) =
            (MonoidAlgebra.lift ℕ S P ((Units.coeHom S).comp φ)).toRingHom := by
          apply MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _)
          ext q
          simp [MonoidAlgebra.of_apply]
        exact (congrArg (PosZero.eval φ x) (t.laurentChart.commutes c)).trans
          (RingHom.congr_fun hcomp c) }
  exact AlgHom.congr_fun (LaurentRing.algHom_ext (f := f) fun i ↦ by
    simpa [f] using posZeroEval_coordinate_eq_pointMutationWordEquiv yseed φ x h i) p

end PositiveYSeed

end TauCeti.Seed
