/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.PositiveRational
public import TauCeti.Algebra.Cluster.CoefficientSystem.Normalized
public import TauCeti.Algebra.Cluster.ExchangeData.YSeed
public import TauCeti.Algebra.Cluster.Seed.Basic
public import TauCeti.Algebra.Cluster.Seed.Normalized
public import TauCeti.Algebra.Cluster.Seed.Regular
public import TauCeti.Algebra.Cluster.Seed.Word
public import TauCeti.Algebra.Cluster.YSeed.Points

import TauCeti.Algebra.Group.Units.Basic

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

/-- In a zero-sum-free semifield, all seeds of any coefficient system form a total class. -/
theorem isTotal_univ_of_subsingleton_addUnits {𝕂 R I K F : Type*} [CommMonoidWithZero 𝕂]
    [CommSemiring R] [Fintype I] [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R}
    {row : K ↪ I} {u : Rˣ} [Semifield F] [Subsingleton (AddUnits F)] [Algebra R F] :
    IsTotal (Set.univ : Set (Seed c row u F)) where
  isUnit_exchangeElement := fun {s} _ k ↦ s.isUnit_exchangeElement_of_subsingleton_addUnits k
  mem_of_isMutation := fun {_ _ _} _ _ ↦ Set.mem_univ _

section NormalizedBinomial

variable {P R K F : Type*} [CoefficientSemifield P] [CommSemiring R] [Fintype K] [DecidableEq K]
  {φ : P →* Rˣ}

/-- Along a mutation word from a normalized binomial seed, the exchange data evolve by matrix
mutation and Y-seed word mutation. -/
theorem IsMutationWord.state_eq_ofNormalizedBinomials [Semiring F] [Algebra R F]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 F}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P} {w : List K}
    (h : s.IsMutationWord w t) (hs : s.state = ExchangeData.ofNormalizedBinomials B y) :
    t.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      ((YSeed.mk y B).mutationWord w).coefficient := by
  rw [h.state_eq, hs, ExchangeData.mutationWord_ofNormalizedBinomials, B.principal_eq_self]

variable [Semifield F] [Subsingleton (AddUnits F)] [Algebra R F]

omit [Subsingleton (AddUnits F)] [Algebra R F] in
private theorem prod_subtype_ne_toNat {row : K ↪ K} (B : ExchangeMatrix row) (k : K)
    (x : K → Fˣ) (ε : ℤ) :
    (∏ i : {i : K // i ≠ row k}, (x i.val : F) ^ (ε * B.matrix i.val k)⁺.toNat) =
      ((∏ i : K, x i ^ (ε * B.matrix i k)⁺ : Fˣ) : F) := by
  have hdiag : B.matrix (row k) k = 0 := B.matrix_row_self k
  have hk0 : (ε * B.matrix (row k) k)⁺ = 0 := by rw [hdiag, mul_zero, posPart_zero]
  rw [Units.coe_prod, ← Finset.prod_subtype (Finset.univ.erase (row k)) (by simp)
    (fun i ↦ (x i : F) ^ (ε * B.matrix i k)⁺.toNat)]
  rw [Finset.prod_erase _ (by rw [hk0, Int.toNat_zero, pow_zero])]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Units.val_zpow_eq_pow_toNat _ (posPart_nonneg _)]

/-- Mutating a normalized binomial seed in a zero-sum-free semifield updates its coordinates by
the corresponding Y-seed point mutation. -/
theorem IsMutation.coordinate_eq_pointMutation
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 F}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P} {k : K}
    (h : s.IsMutation k t) (hs : s.state = ExchangeData.ofNormalizedBinomials B y) (i : K) :
    t.chart.monomial (Finsupp.single i 1) =
      (YSeed.mk y B).pointMutation ((Units.map (algebraMap R F).toMonoidHom).comp φ) k
        (fun j ↦ s.chart.monomial (Finsupp.single j 1)) i := by
  by_cases hi : i = k
  · subst hi
    rw [YSeed.pointMutation_self, YSeed.pointExchange_def]
    apply Units.ext
    apply ((s.chart.monomial (Finsupp.single i 1) : Fˣ).isUnit).mul_left_injective
    have hex := s.exchangeElement_mul_coordinate_ofNormalizedBinomials hs i
    rw [← h.coordinate_eq] at hex
    have hp1 := prod_subtype_ne_toNat B i (fun j ↦ s.chart.monomial (Finsupp.single j 1)) 1
    have hp2 := prod_subtype_ne_toNat B i (fun j ↦ s.chart.monomial (Finsupp.single j 1)) (-1)
    simp only [one_mul, neg_one_mul] at hp1 hp2
    simp_rw [← posPart_neg] at hex
    rw [hp1, hp2] at hex
    simp only [Function.Embedding.refl_apply, Algebra.smul_def] at hex
    dsimp only
    rw [hex]
    simp [Units.val_add_of_subsingleton_addUnits, mul_comm, div_eq_mul_inv]
  · rw [h.coordinate_eq_of_ne i hi, YSeed.pointMutation_of_ne _ _ hi]

/-- Along a mutation word from a normalized binomial seed in a zero-sum-free semifield, the
coordinates evolve by Y-seed word transport. -/
theorem IsMutationWord.coordinate_eq_pointMutationWordEquiv
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 F}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P} {w : List K}
    (h : s.IsMutationWord w t) (hs : s.state = ExchangeData.ofNormalizedBinomials B y) (i : K) :
    t.chart.monomial (Finsupp.single i 1) =
      (YSeed.mk y B).pointMutationWordEquiv ((Units.map (algebraMap R F).toMonoidHom).comp φ) w
        (fun j ↦ s.chart.monomial (Finsupp.single j 1)) i := by
  induction h generalizing B y with
  | nil => simp
  | @cons s t v k w hst _htv ih =>
    have htstate : t.state = ExchangeData.ofNormalizedBinomials
        ((YSeed.mk y B).mutation k).exchangeMatrix ((YSeed.mk y B).mutation k).coefficient := by
      rw [hst.state_eq, hs, ExchangeData.mutation_ofNormalizedBinomials, B.principal_eq_self,
        YSeed.mutation_exchangeMatrix]
    have hcoord : (fun j ↦ t.chart.monomial (Finsupp.single j 1)) =
        (YSeed.mk y B).pointMutation ((Units.map (algebraMap R F).toMonoidHom).comp φ) k
          (fun j ↦ s.chart.monomial (Finsupp.single j 1)) :=
      funext (hst.coordinate_eq_pointMutation hs)
    rw [YSeed.pointMutationWordEquiv_cons, Equiv.trans_apply, YSeed.pointMutationEquiv_apply,
      ← hcoord]
    exact ih htstate

/-- Specializing through a semiring map of zero-sum-free semifields intertwines word mutation
of normalized binomial coordinates with Y-seed word transport. -/
theorem IsMutationWord.map_coordinate_eq_pointMutationWordEquiv
    {S : Type*} [Semifield S] [Subsingleton (AddUnits S)] (f : F →+* S)
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 F}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P} {w : List K}
    (h : s.IsMutationWord w t) (hs : s.state = ExchangeData.ofNormalizedBinomials B y) (i : K) :
    Units.map f.toMonoidHom (t.chart.monomial (Finsupp.single i 1)) =
      (YSeed.mk y B).pointMutationWordEquiv
        ((Units.map (f.comp (algebraMap R F)).toMonoidHom).comp φ) w
        (fun j ↦ Units.map f.toMonoidHom (s.chart.monomial (Finsupp.single j 1))) i := by
  have hmu (u : Fˣ) : f.mapUnits u = Units.map f.toMonoidHom u :=
    Units.ext (f.val_mapUnits u)
  have hcoord := congrArg (fun u ↦ f.mapUnits u) (h.coordinate_eq_pointMutationWordEquiv hs i)
  have hmap : f.mapUnits.toMonoidHom.comp ((Units.map (algebraMap R F).toMonoidHom).comp φ) =
      (Units.map (f.comp (algebraMap R F)).toMonoidHom).comp φ := by
    ext p
    simp
  have hx : ⇑f.mapUnits ∘ (fun j ↦ s.chart.monomial (Finsupp.single j 1)) =
      fun j ↦ Units.map f.toMonoidHom (s.chart.monomial (Finsupp.single j 1)) :=
    funext fun j ↦ hmu _
  have h' := congrFun (YSeed.map_pointMutationWordEquiv (YSeed.mk y B)
    ((Units.map (algebraMap R F).toMonoidHom).comp φ) f.mapUnits w
    (fun j ↦ s.chart.monomial (Finsupp.single j 1))) i
  rw [hmap, hx] at h'
  simpa only [hmu] using hcoord.trans h'

end NormalizedBinomial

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

/-- On `PosZero P I`, the polynomial total-quotient equivalence of any generating seed is
`PosZero.eval` at its coordinates. -/
theorem IsGenerating.equivPolynomialTotalQuotient_eq_posZeroEval
    {c : CoefficientSystem (WithZero P) (MonoidAlgebra ℕ P)}
    {s : Seed c row 1 (PosZero P I)} (hs : s.IsGenerating) :
    (hs.equivPolynomialTotalQuotient : PosZero P I →+* PosZero P I) =
      PosZero.eval (PosZero.coefficient I) (fun i ↦ s.chart.monomial (Finsupp.single i 1)) := by
  apply PosZero.hom_ext
  · intro p
    rw [PosZero.eval_coefficient, PosZero.val_coefficient, RingHom.coe_coe,
      IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P) (MvPolynomial I (MonoidAlgebra ℕ P))
        (PosZero P I),
      hs.equivPolynomialTotalQuotient_algebraMap, AlgHom.commutes, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P)
      (MvPolynomial I (MonoidAlgebra ℕ P)) (PosZero P I) _).symm
  · intro i
    rw [PosZero.eval_X, RingHom.coe_coe, PosZero.val_X, ← TotalQuotient.val_polynomialX,
      hs.equivPolynomialTotalQuotient_polynomialX]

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
