/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.Basic

import Mathlib.Algebra.Tropical.BigOperators
import TauCeti.Algebra.Cluster.CoefficientSemifield.Order
import TauCeti.Algebra.MvPolynomial.Laurent.Sum

/-!
# Frozen orders over the universal polynomial coefficient ring

The universal polynomial seed over `UniversalCoefficientRing r` embeds into the fraction field
of the integral Laurent ring in both the cluster coordinates and the universal coefficient
variables. Every mutated coordinate in this ambient field is the image of a subtraction-free
rational function in `QsfZero`, constructed iteratively from the positive and negative exchange
monomials and the formal universal coefficients.

Evaluating `QsfZero` at the min-tropical valuation attached to any frozen variable sends every
universal coefficient variable—and hence every mutated polynomial coefficient—to tropical
exponent zero, and sends each exchange numerator to one because at least one endpoint monomial
omits that frozen variable. Consequently, every reachable coordinate has nonnegative order in
every frozen variable and therefore has a finite Laurent representative in
`LaurentRing (UniversalCoefficientRing r) I` with nonnegative frozen exponents.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math.
  154 (2003), Proposition 11.2.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007), §2.
* L. Chekhov and M. Shapiro, *Teichmüller spaces of Riemann surfaces with orbifold points of
  arbitrary order and cluster variables*, Int. Math. Res. Not. 2014 (2014), §2.1.
* T. Nakanishi, *Structure of seeds in generalized cluster algebras*, Pacific J. Math. 277 (2015),
  §2.
-/

public section

noncomputable section

namespace TauCeti.UniversalCoefficientRing

open LaurentRing

section UniversalEmbedding

variable {K I : Type*} {r : K → ℕ}

private noncomputable def laurentEmbedding (I : Type*) (r : K → ℕ) :
    LaurentRing (UniversalCoefficientRing r) I →ₐ[ℤ]
      LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1)) :=
  (partiallyLaurent ℤ (Set.range Sum.inl ∪ Sum.inr '' endpoints r)).val.comp
    (partiallyLaurentSumAlgEquiv ℤ I (endpoints r)).symm.toAlgHom

private theorem laurentEmbedding_injective : Function.Injective (laurentEmbedding I r) :=
  Subtype.val_injective.comp (AlgEquiv.injective _)

private theorem laurentEmbedding_apply (p : LaurentRing (UniversalCoefficientRing r) I) :
    laurentEmbedding I r p =
      (sumAlgEquiv ℤ I (Σ k : K, Fin (r k + 1))).symm
        (AddMonoidAlgebra.mapAlgHom (I →₀ ℤ) (partiallyLaurent ℤ (endpoints r)).val p) :=
  coe_partiallyLaurentSumAlgEquiv_symm p

@[simp]
private theorem laurentEmbedding_X (i : I) :
    laurentEmbedding I r (LaurentRing.X i) = LaurentRing.X (Sum.inl i) := by
  rw [laurentEmbedding_apply]
  apply (sumAlgEquiv ℤ I (Σ k : K, Fin (r k + 1))).injective
  rw [AlgEquiv.apply_symm_apply, sumAlgEquiv_X_inl]
  ext a b
  simp [LaurentRing.X_def]

private theorem laurentEmbedding_algebraMap_X (k : K) (l : Fin (r k + 1)) :
    laurentEmbedding I r (algebraMap (UniversalCoefficientRing r) _ (X k l)) =
      LaurentRing.X (Sum.inr ⟨k, l⟩) := by
  rw [laurentEmbedding_apply]
  apply (sumAlgEquiv ℤ I (Σ k : K, Fin (r k + 1))).injective
  rw [AlgEquiv.apply_symm_apply, sumAlgEquiv_X_inr]
  have hmap : AddMonoidAlgebra.mapAlgHom (I →₀ ℤ) (partiallyLaurent ℤ (endpoints r)).val
      (algebraMap (UniversalCoefficientRing r) (LaurentRing (UniversalCoefficientRing r) I)
        (X k l)) =
      algebraMap (LaurentRing ℤ (Σ k : K, Fin (r k + 1))) _ (LaurentRing.X ⟨k, l⟩) := by
    ext a b
    rw [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap]
    by_cases ha : a = 0
    · subst ha
      simp [coe_X]
    · simp [ha]
  exact hmap

private theorem mem_partiallyLaurent_of_laurentEmbedding {row : K ↪ I}
    {p : LaurentRing (UniversalCoefficientRing r) I}
    (h : ∀ j ∉ Set.range row,
      0 ≤ variableOrder (F := FractionRing (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1)))) ℤ
        (Sum.inl j : I ⊕ Σ k : K, Fin (r k + 1))
        (algebraMap (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1))) _ (laurentEmbedding I r p))) :
    p ∈ partiallyLaurent (UniversalCoefficientRing r) (Set.range row) := by
  classical
  rw [mem_partiallyLaurent_iff]
  intro a ha j hj
  have hne : p.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hval : (p.coeff a : LaurentRing ℤ (Σ k : K, Fin (r k + 1))).coeff ≠ 0 :=
    fun h0 ↦ hne (Subtype.ext (AddMonoidAlgebra.coeff_injective (by simpa using h0)))
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hval
  let m := Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)
  have hm_coeff : (laurentEmbedding I r p).coeff m = (p.coeff a : LaurentRing ℤ _).coeff b := by
    rw [laurentEmbedding_apply, coeff_sumAlgEquiv_symm]
    simp [m]
  have hm_supp : m ∈ (laurentEmbedding I r p).coeff.support :=
    Finsupp.mem_support_iff.mpr (hm_coeff ▸ Finsupp.mem_support_iff.mp hb)
  have hord := h j hj
  rw [variableOrder_algebraMap, Finset.le_inf_iff] at hord
  have hmj : (0 : WithTop ℤ) ≤ m (Sum.inl j) := hord m hm_supp
  have hm_inl : m (Sum.inl j) = a j := by
    have h1 := congrArg Prod.fst (Finsupp.sumFinsuppAddEquivProdFinsupp.apply_symm_apply (a, b))
    exact congrFun (congrArg DFunLike.coe h1) j
  simpa only [hm_inl] using WithTop.coe_le_coe.mp hmj

private noncomputable def fractionRingEmbedding (I : Type*) (r : K → ℕ) :
    FractionRing (LaurentRing (UniversalCoefficientRing r) I) →+*
      FractionRing (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1))) :=
  IsFractionRing.lift (A := LaurentRing (UniversalCoefficientRing r) I)
    (g := (algebraMap (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1)))
      (FractionRing (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1))))).comp
        (laurentEmbedding I r).toRingHom)
    ((IsFractionRing.injective (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1))) _).comp
      laurentEmbedding_injective)

private theorem fractionRingEmbedding_algebraMap
    (p : LaurentRing (UniversalCoefficientRing r) I) :
    fractionRingEmbedding I r (algebraMap (LaurentRing (UniversalCoefficientRing r) I) _ p) =
      algebraMap (LaurentRing ℤ _) _ (laurentEmbedding I r p) := by
  simp [fractionRingEmbedding]

private theorem fractionRingEmbedding_injective :
    Function.Injective (fractionRingEmbedding I r) :=
  RingHom.injective (fractionRingEmbedding I r)

end UniversalEmbedding

section SeedChart

variable {K I : Type*} {r : K → ℕ} [Fintype I] [DecidableEq I] {row : K ↪ I}

/-- The Laurent chart of the universal polynomial seed is the canonical embedding of the Laurent
ring into its fraction field. -/
@[simp]
theorem laurentChart_seed (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) :
    (seed B r hr hd).laurentChart =
      IsScalarTower.toAlgHom (UniversalCoefficientRing r)
        (LaurentRing (UniversalCoefficientRing r) I)
        (FractionRing (LaurentRing (UniversalCoefficientRing r) I)) := by
  apply LaurentRing.algHom_ext
  intro i
  rw [Seed.laurentChart_X, val_seed_chart_monomial, IsScalarTower.coe_toAlgHom',
    ← LaurentRing.X_def]

end SeedChart

section QsfMutation

variable {K I : Type*} {row : K ↪ I}

private noncomputable def qsfPolynomial (I : Type*) (r : K → ℕ) (hr : ∀ k, 0 < r k) (k : K) :
    ExchangePolynomial (QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) where
  degree := r k
  degree_pos := hr k
  coeff l := if h : l ≤ r k then
      (Qsf.X (Sum.inr ⟨k, ⟨l, Nat.lt_succ_of_le h⟩⟩ : I ⊕ Σ k : K, Fin (r k + 1)) : QsfZero _)
    else 0
  coeff_eq_zero l hl := by simp [Nat.not_le.mpr hl]
  isUnit_coeff_zero := by simp
  isUnit_coeff_degree := by simp

@[simp]
private theorem degree_qsfPolynomial {r : K → ℕ} (hr : ∀ k, 0 < r k) (k : K) :
    (qsfPolynomial I r hr k).degree = r k := by
  simp [qsfPolynomial]

@[simp]
private theorem coeff_qsfPolynomial {r : K → ℕ} (hr : ∀ k, 0 < r k) (k : K) (l : Fin (r k + 1)) :
    (qsfPolynomial I r hr k).coeff l =
      (Qsf.X (Sum.inr ⟨k, l⟩ : I ⊕ Σ k : K, Fin (r k + 1)) : QsfZero _) := by
  simp [qsfPolynomial, Nat.le_of_lt_succ l.isLt]

private noncomputable def qsfExchangeData (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) :
    ExchangeData (QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) row where
  exchange := B
  polynomial := qsfPolynomial I r hr
  degree_dvd i k := by simpa using hd i k

private noncomputable def coeffToFrac (I : Type*) (r : K → ℕ) :
    UniversalCoefficientRing r →+*
      FractionRing (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1))) :=
  (algebraMap (LaurentRing ℤ _) _).comp
    ((laurentEmbedding I r).toRingHom.comp
      (algebraMap (UniversalCoefficientRing r) (LaurentRing (UniversalCoefficientRing r) I)))

@[simp]
private theorem coeffToFrac_X {r : K → ℕ} (k : K) (l : Fin (r k + 1)) :
    coeffToFrac I r (X k l) =
      algebraMap (LaurentRing ℤ _) _
        (LaurentRing.X (Sum.inr ⟨k, l⟩ : I ⊕ Σ k : K, Fin (r k + 1))) := by
  rw [coeffToFrac, RingHom.comp_apply, RingHom.comp_apply]
  congr 1
  exact laurentEmbedding_algebraMap_X k l

private theorem map_qsfExchangeData_toLaurentFractionRing (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) :
    (qsfExchangeData B r hr hd).map QsfZero.toLaurentFractionRing.toMonoidWithZeroHom =
      (exchangeData B r hr hd).map (coeffToFrac I r).toMonoidWithZeroHom := by
  apply ExchangeData.ext
  · simp [qsfExchangeData]
  · funext k
    apply ExchangePolynomial.ext (by simp [qsfExchangeData])
    intro l hl
    have hl' : l < r k + 1 := Nat.lt_succ_of_le (by simpa [qsfExchangeData] using hl)
    rw [ExchangeData.map_polynomial, ExchangeData.map_polynomial, ExchangePolynomial.coeff_map,
      ExchangePolynomial.coeff_map]
    simp only [qsfExchangeData, exchangeData_polynomial, RingHom.coe_toMonoidWithZeroHom]
    rw [coeff_qsfPolynomial hr k ⟨l, hl'⟩, coeff_polynomial hr k ⟨l, hl'⟩,
      Qsf.val_X, QsfZero.toLaurentFractionRing_X, coeffToFrac_X]

private noncomputable def qsfExchangeNumerator [Fintype I] {Ω : Type*}
    (d : ExchangeData (QsfZero Ω) row) (k : K) (x : I → Qsf Ω) : QsfZero Ω :=
  ∑ l ∈ Finset.range ((d.polynomial k).degree + 1),
    (d.polynomial k).coeff l *
      ∏ a : I, (x a : QsfZero Ω) ^
        ((d.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) a).toNat

private theorem isUnit_qsfExchangeNumerator [Fintype I] {Ω : Type*}
    (d : ExchangeData (QsfZero Ω) row) (k : K) (x : I → Qsf Ω) :
    IsUnit (qsfExchangeNumerator d k x) := by
  classical
  rw [isUnit_iff_ne_zero, qsfExchangeNumerator]
  intro h
  have h0 := (Finset.sum_eq_zero_iff.mp h) 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  have hc0 : (d.polynomial k).coeff 0 ≠ 0 := (d.polynomial k).isUnit_coeff_zero.ne_zero
  have hp0 : (∏ a : I, (x a : QsfZero Ω) ^
      ((d.exchangeExponent k 0 + Finsupp.single (row k) (1 : ℤ)) a).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (x a).ne_zero
  exact mul_ne_zero hc0 hp0 h0

private noncomputable def qsfPointMutation [Fintype I] [DecidableEq I] {Ω : Type*}
    (d : ExchangeData (QsfZero Ω) row) (k : K) (x : I → Qsf Ω) : I → Qsf Ω :=
  Function.update x (row k) ((isUnit_qsfExchangeNumerator d k x).unit * (x (row k))⁻¹)

@[simp]
private theorem qsfPointMutation_self [Fintype I] [DecidableEq I] {Ω : Type*}
    (d : ExchangeData (QsfZero Ω) row) (k : K) (x : I → Qsf Ω) :
    (qsfPointMutation d k x (row k) : QsfZero Ω) =
      qsfExchangeNumerator d k x * ((x (row k))⁻¹ : Qsf Ω) := by
  simp [qsfPointMutation]

@[simp]
private theorem qsfPointMutation_of_ne [Fintype I] [DecidableEq I] {Ω : Type*}
    (d : ExchangeData (QsfZero Ω) row) (k : K) (x : I → Qsf Ω) {i : I} (hi : i ≠ row k) :
    qsfPointMutation d k x i = x i :=
  Function.update_of_ne hi _ x

private noncomputable def qsfStep [Fintype I] [DecidableEq I] {Ω : Type*} [DecidableEq K]
    (p : ExchangeData (QsfZero Ω) row × (I → Qsf Ω)) (k : K) :
    ExchangeData (QsfZero Ω) row × (I → Qsf Ω) :=
  (p.1.mutation (CoefficientSystem.trivial _) k, qsfPointMutation p.1 k p.2)

private noncomputable def qsfState [Fintype I] [DecidableEq I] (B : ExchangeMatrix row)
    (r : K → ℕ) (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k)
    [DecidableEq K] (w : List K) :
    ExchangeData (QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) row ×
      (I → Qsf (I ⊕ Σ k : K, Fin (r k + 1))) :=
  w.foldl qsfStep (qsfExchangeData B r hr hd, fun i ↦ Qsf.X (Sum.inl i))

private theorem qsfState_append_singleton [Fintype I] [DecidableEq I]
    (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) [DecidableEq K] (w : List K) (k : K) :
    qsfState B r hr hd (w ++ [k]) = qsfStep (qsfState B r hr hd w) k := by
  simp [qsfState]

private theorem qsfState_fst [Fintype I] [DecidableEq I] (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) [DecidableEq K] (w : List K) :
    (qsfState B r hr hd w).1 =
      (qsfExchangeData B r hr hd).mutationWord (CoefficientSystem.trivial _) w := by
  rw [qsfState, ExchangeData.mutationWord_eq_foldl]
  exact (List.foldl_hom Prod.fst (fun _ _ ↦ rfl)).symm

private theorem fractionRingEmbedding_coordinate_prod [Fintype I] [DecidableEq I] {r : K → ℕ}
    {t₁ : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    {x : I → Qsf (I ⊕ Σ k : K, Fin (r k + 1))}
    (ih : ∀ a : I, fractionRingEmbedding I r (t₁.chart.monomial (Finsupp.single a 1) : _) =
      QsfZero.toLaurentFractionRing (x a : QsfZero (I ⊕ Σ k : K, Fin (r k + 1))))
    (k : K) (l : ℕ) :
    fractionRingEmbedding I r
        ((t₁.chart.monomial (t₁.state.exchangeExponent k l) :
            FractionRing (LaurentRing (UniversalCoefficientRing r) I)) *
          t₁.chart.monomial (Finsupp.single (row k) 1)) =
      ∏ a : I, QsfZero.toLaurentFractionRing (x a : QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) ^
        ((t₁.state.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) a).toNat := by
  have hmul : (t₁.chart.monomial (t₁.state.exchangeExponent k l) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) *
      t₁.chart.monomial (Finsupp.single (row k) 1) =
      t₁.laurentChart (AddMonoidAlgebra.single
        (t₁.state.exchangeExponent k l + Finsupp.single (row k) 1) 1) := by
    rw [← one_mul (1 : UniversalCoefficientRing r), ← AddMonoidAlgebra.single_mul_single,
      map_mul, t₁.laurentChart_single, t₁.laurentChart_single, one_smul, one_smul]
  have hprod : (t₁.chart.monomial (t₁.state.exchangeExponent k l) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) *
      t₁.chart.monomial (Finsupp.single (row k) 1) =
      ∏ a : I, (t₁.chart.monomial (Finsupp.single a 1) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ^
        ((t₁.state.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) a).toNat := by
    rw [hmul, LaurentRing.single_eq_smul_prod, one_smul,
      Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _), Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    conv_lhs => rw [← Int.toNat_of_nonneg (t₁.state.exchangeExponent_add_single_nonneg k l a)]
    rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, LaurentRing.val_unitX,
      Seed.laurentChart_X]
  rw [hprod, map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [map_pow, ih a]

private theorem fractionRingEmbedding_coordinate_step [Fintype I] [DecidableEq I] [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {w : List K} {k : K}
    {t₁ t : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    (hw₁ : (seed B r hr hd).IsMutationWord w t₁) (hstep : t₁.IsMutation k t)
    (ih : ∀ a : I, fractionRingEmbedding I r (t₁.chart.monomial (Finsupp.single a 1) : _) =
      QsfZero.toLaurentFractionRing ((qsfState B r hr hd w).2 a :
        QsfZero (I ⊕ Σ k : K, Fin (r k + 1)))) :
    fractionRingEmbedding I r (t.chart.monomial (Finsupp.single (row k) 1) : _) =
      QsfZero.toLaurentFractionRing ((qsfState B r hr hd (w ++ [k])).2 (row k) :
        QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) := by
  let Ω := I ⊕ Σ k : K, Fin (r k + 1)
  have hstate : (qsfState B r hr hd w).1.map QsfZero.toLaurentFractionRing.toMonoidWithZeroHom =
      t₁.state.map (coeffToFrac I r).toMonoidWithZeroHom := by
    rw [qsfState_fst, hw₁.state_eq, seed_state, ExchangeData.map_mutationWord_trivial,
      ExchangeData.map_mutationWord_trivial, map_qsfExchangeData_toLaurentFractionRing]
  have hmat : (qsfState B r hr hd w).1.exchange.matrix = t₁.state.exchange.matrix := by
    simpa only [ExchangeData.map_exchange] using
      congrArg (fun d : ExchangeData (FractionRing (LaurentRing ℤ Ω)) row ↦ d.exchange.matrix)
        hstate
  have hdeg : ((qsfState B r hr hd w).1.polynomial k).degree = (t₁.state.polynomial k).degree := by
    simpa using congrArg (fun d : ExchangeData (FractionRing (LaurentRing ℤ Ω)) row ↦
      (d.polynomial k).degree) hstate
  have hexp (l : ℕ) : (qsfState B r hr hd w).1.exchangeExponent k l =
      t₁.state.exchangeExponent k l :=
    (qsfState B r hr hd w).1.exchangeExponent_congr hmat hdeg l
  have hcoeff (l : ℕ) :
      QsfZero.toLaurentFractionRing (((qsfState B r hr hd w).1.polynomial k).coeff l) =
        coeffToFrac I r ((t₁.state.polynomial k).coeff l) := by
    simpa using congrArg (fun d : ExchangeData (FractionRing (LaurentRing ℤ Ω)) row ↦
      (d.polynomial k).coeff l) hstate
  have hmul : fractionRingEmbedding I r ((t.chart.monomial (Finsupp.single (row k) 1) : _) *
      t₁.chart.monomial (Finsupp.single (row k) 1)) =
      QsfZero.toLaurentFractionRing
          ((qsfState B r hr hd (w ++ [k])).2 (row k) : QsfZero Ω) *
        fractionRingEmbedding I r (t₁.chart.monomial (Finsupp.single (row k) 1) : _) := by
    rw [hstep.coordinate_eq, t₁.exchangeElement_def, Finset.sum_mul, map_sum,
      qsfState_append_singleton, qsfStep, qsfPointMutation_self, Units.val_inv_eq_inv_val,
      map_mul, map_inv₀, ih (row k), mul_assoc, inv_mul_cancel₀
        ((map_ne_zero_iff _ QsfZero.toLaurentFractionRing_injective).mpr (Units.ne_zero _)),
      mul_one, qsfExchangeNumerator, hdeg, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.smul_def, mul_assoc, map_mul (f := fractionRingEmbedding I r),
      map_mul (f := QsfZero.toLaurentFractionRing), map_prod, hcoeff l, hexp l]
    simp_rw [map_pow]
    rw [← fractionRingEmbedding_coordinate_prod ih k l]
    congr 1
    rw [CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply, coeffToFrac,
      RingHom.comp_apply, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply (UniversalCoefficientRing r)
        (LaurentRing (UniversalCoefficientRing r) I)
        (FractionRing (LaurentRing (UniversalCoefficientRing r) I)),
      fractionRingEmbedding_algebraMap]
    rfl
  rw [map_mul] at hmul
  exact mul_right_cancel₀
    ((map_ne_zero_iff (fractionRingEmbedding I r) fractionRingEmbedding_injective).mpr
      (Units.ne_zero (t₁.chart.monomial (Finsupp.single (row k) 1)))) hmul

private theorem fractionRingEmbedding_coordinate_eq_qsfState [Fintype I] [DecidableEq I]
    [DecidableEq K] (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {w : List K}
    {t : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    (hw : (seed B r hr hd).IsMutationWord w t) (i : I) :
    fractionRingEmbedding I r (t.chart.monomial (Finsupp.single i 1) : _) =
      QsfZero.toLaurentFractionRing ((qsfState B r hr hd w).2 i :
        QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) := by
  induction w using List.reverseRecOn generalizing t i with
  | nil =>
    obtain rfl := Seed.isMutationWord_nil_iff.mp hw
    have hc : ((seed B r hr hd).chart.monomial (Finsupp.single i 1) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) =
        algebraMap (LaurentRing (UniversalCoefficientRing r) I) _ (LaurentRing.X i) := by
      rw [← Seed.laurentChart_X, laurentChart_seed]
      rfl
    rw [hc, fractionRingEmbedding_algebraMap, laurentEmbedding_X]
    simp [qsfState]
  | append_singleton w k ih =>
    obtain ⟨t₁, hw₁, hstep⟩ := Seed.isMutationWord_append_iff.mp hw
    rw [Seed.isMutationWord_singleton_iff] at hstep
    obtain rfl | hi := eq_or_ne i (row k)
    · exact fractionRingEmbedding_coordinate_step B r hr hd hw₁ hstep (ih hw₁)
    · rw [hstep.coordinate_eq_of_ne i hi, ih hw₁ i, qsfState_append_singleton, qsfStep]
      dsimp only
      rw [qsfPointMutation_of_ne _ _ _ hi]

end QsfMutation

section TropicalFrozenOrder

open MinTropical

variable {K I : Type*} {row : K ↪ I}

private theorem tropicalEvaluation_qsfExchangeData_mutation [DecidableEq I] [DecidableEq K]
    {r : K → ℕ} (j : I) {d : ExchangeData (QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) row}
    (hd : ∀ m, ∀ l ≤ (d.polynomial m).degree,
      QsfZero.tropicalEvaluation (Sum.inl j) ((d.polynomial m).coeff l) = 1) (k m : K) :
    ∀ l ≤ ((d.mutation (CoefficientSystem.trivial _) k).polynomial m).degree,
      QsfZero.tropicalEvaluation (Sum.inl j)
        (((d.mutation (CoefficientSystem.trivial _) k).polynomial m).coeff l) = 1 := by
  let τ := QsfZero.tropicalEvaluation (Sum.inl j : I ⊕ Σ k : K, Fin (r k + 1))
  intro l hl
  obtain rfl | hm := eq_or_ne m k
  · simp only [ExchangeData.mutation_polynomial, ExchangeData.mutatedPolynomial_self,
      ExchangePolynomial.degree_reverse, ExchangePolynomial.coeff_reverse] at hl ⊢
    simp only [hl, ↓reduceIte]
    exact hd m _ (Nat.sub_le _ _)
  · simp only [ExchangeData.mutation_polynomial, ExchangeData.degree_mutatedPolynomial,
      ExchangeData.coeff_mutatedPolynomial_of_ne _ _ hm, CoefficientSystem.trivial_normalizer,
      Units.val_one, one_mul] at hl ⊢
    have hκ : Units.map τ.toMonoidHom
        ((d.polynomial k).dilationFactor (d.dividedColumn m (row k))) = 1 := by
      have u0 : Units.map τ.toMonoidHom (d.polynomial k).constantUnit = 1 :=
        Units.ext (by simpa [τ] using hd k 0 (Nat.zero_le _))
      have u1 : Units.map τ.toMonoidHom (d.polynomial k).leadingUnit = 1 :=
        Units.ext (by simpa [τ] using hd k _ le_rfl)
      rw [ExchangePolynomial.dilationFactor_def, map_mul, map_inv, map_zpow, map_zpow, u0, u1]
      simp
    have hκval : τ (((d.polynomial k).dilationFactor (d.dividedColumn m (row k)) : _)) = 1 :=
      congrArg Units.val hκ
    rw [map_mul, map_pow, hκval, one_pow, one_mul]
    exact hd m l hl

private theorem tropicalEvaluation_qsfExchangeNumerator [Fintype I] {r : K → ℕ}
    {j : I} (hj : j ∉ Set.range row)
    {d : ExchangeData (QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) row}
    {k : K} (hc : ∀ l ≤ (d.polynomial k).degree,
      QsfZero.tropicalEvaluation (Sum.inl j) ((d.polynomial k).coeff l) = 1)
    {x : I → Qsf (I ⊕ Σ k : K, Fin (r k + 1))}
    (hx : ∀ a : I, QsfZero.tropicalEvaluation (Sum.inl j)
      (x a : QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) = trop (↑(Finsupp.single a (1 : ℤ) j))) :
    QsfZero.tropicalEvaluation (Sum.inl j) (qsfExchangeNumerator d k x) = 1 := by
  classical
  let τ := QsfZero.tropicalEvaluation (Sum.inl j : I ⊕ Σ k : K, Fin (r k + 1))
  have hterm (l : ℕ) (hl : l ∈ Finset.range ((d.polynomial k).degree + 1)) :
      τ ((d.polynomial k).coeff l * ∏ a : I,
        (x a : QsfZero _) ^ ((d.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) a).toNat) =
      trop (↑(((d.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) j).toNat : ℤ) :
        WithTop ℤ) := by
    rw [map_mul, hc l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)), one_mul, map_prod]
    rw [Finset.prod_eq_single j]
    · apply untrop_injective
      simp [-Int.ofNat_toNat, τ, hx]
    · intro a _ ha
      apply untrop_injective
      simp [τ, hx, Finsupp.single_eq_of_ne ha.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ j)).elim
  have hsum : untrop (τ (qsfExchangeNumerator d k x)) =
      (Finset.range ((d.polynomial k).degree + 1)).inf fun l ↦
        (↑(((d.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) j).toNat : ℤ) :
          WithTop ℤ) := by
    rw [qsfExchangeNumerator, map_sum, Finset.untrop_sum']
    refine Finset.inf_congr rfl fun l hl ↦ ?_
    rw [Function.comp_apply, hterm l hl, untrop_trop]
  have hne : j ≠ row k := fun h ↦ hj ⟨k, h.symm⟩
  have hinf : (Finset.range ((d.polynomial k).degree + 1)).inf (fun l ↦
      (↑(((d.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) j).toNat : ℤ) :
        WithTop ℤ)) = 0 := by
    refine le_antisymm ?_ (Finset.le_inf fun l _ ↦ by exact_mod_cast Int.natCast_nonneg _)
    rcases le_or_gt 0 (d.dividedColumn k j) with hpos | hneg
    · refine (Finset.inf_le (Finset.mem_range.mpr (Nat.zero_lt_succ _))).trans_eq ?_
      simp [d.exchangeExponent_apply_of_ne k 0 hne, Finsupp.single_eq_of_ne hne,
        negPart_eq_zero.mpr hpos]
    · refine (Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans_eq ?_
      simp [d.exchangeExponent_apply_of_ne k _ hne, Finsupp.single_eq_of_ne hne,
        posPart_eq_zero.mpr hneg.le]
  rw [← trop_untrop (τ (qsfExchangeNumerator d k x)), hsum, hinf]
  rfl

private theorem tropicalEvaluation_qsfState [Fintype I] [DecidableEq I] [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {j : I} (hj : j ∉ Set.range row) (w : List K) :
    (∀ m, ∀ l ≤ ((qsfState B r hr hd w).1.polynomial m).degree,
      QsfZero.tropicalEvaluation (Sum.inl j)
        (((qsfState B r hr hd w).1.polynomial m).coeff l) = 1) ∧
    ∀ a : I, QsfZero.tropicalEvaluation (Sum.inl j)
      ((qsfState B r hr hd w).2 a : QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) =
      trop (↑(Finsupp.single a (1 : ℤ) j)) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun m l hl ↦ ?_, fun a ↦ by simp [qsfState, Finsupp.single_apply]⟩
    have hl' : l < r m + 1 := Nat.lt_succ_of_le (by simpa [qsfState, qsfExchangeData] using hl)
    have hc : ((qsfExchangeData B r hr hd).polynomial m).coeff l =
        (Qsf.X (Sum.inr ⟨m, ⟨l, hl'⟩⟩ : I ⊕ Σ k : K, Fin (r k + 1)) : QsfZero _) :=
      coeff_qsfPolynomial hr m ⟨l, hl'⟩
    simp [qsfState, hc]
  | append_singleton w k ih =>
    obtain ⟨ihc, ihx⟩ := ih
    rw [qsfState_append_singleton, qsfStep]
    refine ⟨tropicalEvaluation_qsfExchangeData_mutation j ihc k, fun a ↦ ?_⟩
    obtain rfl | ha := eq_or_ne a (row k)
    · have hne : row k ≠ j := fun h ↦ hj ⟨k, h⟩
      have hu : IsUnit (QsfZero.tropicalEvaluation (Sum.inl j)
          ((qsfState B r hr hd w).2 (row k) : QsfZero (I ⊕ Σ k : K, Fin (r k + 1)))) :=
        (Units.isUnit _).map (QsfZero.tropicalEvaluation (Sum.inl j)).toMonoidHom
      have hinv : QsfZero.tropicalEvaluation (Sum.inl j)
          ((((qsfState B r hr hd w).2 (row k))⁻¹ : Qsf (I ⊕ Σ k : K, Fin (r k + 1))) :
            QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) = 1 := by
        apply hu.mul_left_cancel
        rw [← map_mul, Units.mul_inv, map_one, mul_one]
        simpa [Finsupp.single_eq_of_ne hne.symm, ← trop_zero] using (ihx (row k)).symm
      dsimp only
      rw [qsfPointMutation_self, map_mul,
        tropicalEvaluation_qsfExchangeNumerator hj (ihc k) ihx, hinv, mul_one]
      simp [← trop_zero, Finsupp.single_eq_of_ne hne.symm]
    · dsimp only
      rw [qsfPointMutation_of_ne _ _ _ ha]
      exact ihx a

end TropicalFrozenOrder

section PublicTheorems

variable {K I : Type*} {r : K → ℕ} [Fintype I] [DecidableEq I] {row : K ↪ I}

/-- Every reachable coordinate of the universal polynomial seed has a finite Laurent expansion
with nonnegative exponents in all frozen variables. -/
theorem classicalLaurentExpansion_mem_partiallyLaurent [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k)
    {t : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    (ht : (seed B r hr hd).Reachable t) (i : I) :
    (seed B r hr hd).classicalLaurentExpansion ht i ∈
      partiallyLaurent (UniversalCoefficientRing r) (Set.range row) := by
  obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht
  apply mem_partiallyLaurent_of_laurentEmbedding
  intro j hj
  have hchart : algebraMap (LaurentRing (UniversalCoefficientRing r) I)
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))
        ((seed B r hr hd).classicalLaurentExpansion ht i) =
      (seed B r hr hd).laurentChart ((seed B r hr hd).classicalLaurentExpansion ht i) := by
    rw [laurentChart_seed]
    rfl
  have heq : algebraMap (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1))) _
      (laurentEmbedding I r ((seed B r hr hd).classicalLaurentExpansion ht i)) =
      QsfZero.toLaurentFractionRing ((qsfState B r hr hd w).2 i :
        QsfZero (I ⊕ Σ k : K, Fin (r k + 1))) := by
    rw [← fractionRingEmbedding_algebraMap, hchart,
      (seed B r hr hd).laurentChart_classicalLaurentExpansion ht i,
      fractionRingEmbedding_coordinate_eq_qsfState B r hr hd hw i]
  rw [heq, QsfZero.variableOrder_eq_tropicalEvaluation,
    (tropicalEvaluation_qsfState B r hr hd hj w).2 i, MinTropical.untrop_trop]
  exact WithTop.coe_le_coe.mpr (by
    rw [Finsupp.single_apply]
    split <;> decide)

/-- Every coordinate of a reachable seed from the universal polynomial seed lies in the
initial chart algebra for every choice of inverted frozen coordinates. -/
theorem seed_reachable_coordinate_mem_chartAlgebra [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k)
    {t : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    (ht : (seed B r hr hd).Reachable t)
    (S : Set {i : I // i ∉ Set.range row}) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) :
      FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈
      (seed B r hr hd).chartAlgebra S := by
  let p := (seed B r hr hd).classicalLaurentExpansion ht i
  have hp : p ∈ partiallyLaurent (UniversalCoefficientRing r) (Set.range row) :=
    classicalLaurentExpansion_mem_partiallyLaurent B r hr hd ht i
  have hpc : (t.chart.monomial (Finsupp.single i 1) :
      FractionRing (LaurentRing (UniversalCoefficientRing r) I)) =
      (seed B r hr hd).laurentChart p :=
    ((seed B r hr hd).laurentChart_classicalLaurentExpansion ht i).symm
  rw [hpc, ← p.sum_coeff_single, Finsupp.sum, map_sum]
  refine Subalgebra.sum_mem _ fun m hm ↦ ?_
  rw [Seed.laurentChart_single]
  refine Subalgebra.smul_mem _
    ((seed B r hr hd).monomial_mem_chartAlgebra S fun a ha hneg ↦ ?_) _
  have hnonneg : 0 ≤ m a := (mem_partiallyLaurent_iff.mp hp) m hm a (by simpa using ha)
  exact (not_lt_of_ge hnonneg hneg).elim

end PublicTheorems

end TauCeti.UniversalCoefficientRing
