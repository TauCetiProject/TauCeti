/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.Basic
public import TauCeti.Algebra.Cluster.Seed.CommonLaurent
public import TauCeti.Algebra.Cluster.Seed.Regular

import Mathlib.Algebra.Tropical.BigOperators
import TauCeti.Algebra.Cluster.CoefficientSemifield.Order
import TauCeti.Algebra.MvPolynomial.Laurent.Sum

/-!
# Frozen orders for universal polynomial cluster seeds

For the classical polynomial seed over the universal coefficient ring
`TauCeti.UniversalCoefficientRing`, every coordinate of every seed reached along a finite
mutation word has a unique Laurent expansion in `LaurentRing (UniversalCoefficientRing r) I`.
Comparing this coordinate with the corresponding subtraction-free rational function in all
cluster and coefficient variables shows that each mutable coordinate has order zero in every frozen
variable. Each frozen coordinate has order one in itself and zero in the other frozen variables.
Consequently every universal
polynomial Laurent representative has only nonnegative frozen exponents
(`laurentCoord_mem_partiallyLaurent`).

The proof extends the geometric frozen-order argument of
`YSeed.variableOrder_subtractionFreeCoordinate` and
`YSeed.mem_partiallyLaurent_of_eq_subtractionFreeCoordinate` to polynomial exchanges using
their endpoint terms.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Invent. Math. 154 (2003), Proposition 11.2, for polynomial dependence on frozen variables.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §2, for subtraction-free universal expressions.
* L. Chekhov and M. Shapiro, *Teichmüller spaces of Riemann surfaces with orbifold points of
  arbitrary order and cluster variables*, Int. Math. Res. Not. 2014, §2, and T. Nakanishi,
  *Structure of seeds in generalized cluster algebras*, Pacific J. Math. 277 (2015), §2, for
  polynomial exchange patterns.
-/

public section

noncomputable section

namespace TauCeti.UniversalCoefficientRing

open LaurentRing MinTropical

section TotalLaurent

variable {K I : Type*}

private noncomputable def toTotalLaurent (r : K → ℕ) (I : Type*) :
    LaurentRing (UniversalCoefficientRing r) I →+*
      LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1)) :=
  (partiallyLaurent ℤ
    (Set.range (Sum.inl : I → I ⊕ _) ∪ Sum.inr '' endpoints r)).val.toRingHom.comp
    (partiallyLaurentSumAlgEquiv ℤ I (endpoints r)).symm.toRingEquiv.toRingHom

private theorem toTotalLaurent_injective (r : K → ℕ) (I : Type*) :
    Function.Injective (toTotalLaurent r I) :=
  Subtype.val_injective.comp (partiallyLaurentSumAlgEquiv ℤ I (endpoints r)).symm.injective

private theorem toTotalLaurent_apply (r : K → ℕ) (I : Type*)
    (p : LaurentRing (UniversalCoefficientRing r) I) :
    toTotalLaurent r I p = (sumAlgEquiv ℤ I (Σ k : K, Fin (r k + 1))).symm
      (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (partiallyLaurent ℤ (endpoints r)).val.toRingHom p) :=
  coe_partiallyLaurentSumAlgEquiv_symm p

private theorem toTotalLaurent_X (r : K → ℕ) (i : I) :
    toTotalLaurent r I (LaurentRing.X i) = LaurentRing.X (Sum.inl i) := by
  classical
  have h1 : toTotalLaurent r I (LaurentRing.X i) =
      (sumAlgEquiv ℤ I (Σ k : K, Fin (r k + 1))).symm
        (AddMonoidAlgebra.single (Finsupp.single i 1)
          (1 : LaurentRing ℤ (Σ k : K, Fin (r k + 1)))) := by
    rw [toTotalLaurent_apply, LaurentRing.X_def, AddMonoidAlgebra.mapRingHom_single,
      map_one]
  rw [h1]
  have hx : AddMonoidAlgebra.single (Finsupp.single i 1)
      (1 : LaurentRing ℤ (Σ k : K, Fin (r k + 1))) =
      LaurentRing.X i := (LaurentRing.X_def (R := LaurentRing ℤ _) i).symm
  rw [hx, ← sumAlgEquiv_X_inl (R := ℤ) (J := Σ k : K, Fin (r k + 1)) i,
    AlgEquiv.symm_apply_apply]

private theorem toTotalLaurent_algebraMap_X (r : K → ℕ) (I : Type*) (k : K) (l : Fin (r k + 1)) :
    toTotalLaurent r I (algebraMap (UniversalCoefficientRing r) _ (X k l)) =
      LaurentRing.X (Sum.inr ⟨k, l⟩) := by
  have hmap := RingHom.congr_fun (AddMonoidAlgebra.mapRingHom_comp_algebraMap
    (M := I →₀ ℤ) (partiallyLaurent ℤ (endpoints r)).val.toRingHom) (X k l)
  simp only [RingHom.comp_apply] at hmap
  rw [toTotalLaurent_apply, hmap]
  have hcoe := coe_X k l
  change (partiallyLaurent ℤ (endpoints r)).val.toRingHom (X k l) = _ at hcoe
  rw [hcoe, ← sumAlgEquiv_X_inr (R := ℤ) (K := I), AlgEquiv.symm_apply_apply]

private noncomputable def toTotalFractionRing (r : K → ℕ) (I : Type*) :
    FractionRing (LaurentRing (UniversalCoefficientRing r) I) →+*
      FractionRing (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1))) :=
  IsFractionRing.map (A := LaurentRing (UniversalCoefficientRing r) I)
    (B := LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1)))
    (K := FractionRing (LaurentRing (UniversalCoefficientRing r) I))
    (L := FractionRing (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1))))
    (j := toTotalLaurent r I) (toTotalLaurent_injective r I)

@[simp]
private theorem toTotalFractionRing_algebraMap (r : K → ℕ) (I : Type*)
    (p : LaurentRing (UniversalCoefficientRing r) I) :
    toTotalFractionRing r I (algebraMap _ _ p) = algebraMap _ _ (toTotalLaurent r I p) := by
  rw [toTotalFractionRing, IsFractionRing.map, IsLocalization.map_eq]

private theorem mem_partiallyLaurent_of_variableOrder_toTotalLaurent_nonneg
    {r : K → ℕ} {p : LaurentRing (UniversalCoefficientRing r) I} {S : Set I}
    (h : ∀ i ∉ S, 0 ≤ variableOrder ℤ (Sum.inl i : I ⊕ Σ k : K, Fin (r k + 1))
      (algebraMap (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1)))
        (FractionRing (LaurentRing ℤ (I ⊕ Σ k : K, Fin (r k + 1))))
        (toTotalLaurent r I p))) :
    p ∈ partiallyLaurent (UniversalCoefficientRing r) S := by
  classical
  rw [mem_partiallyLaurent_iff]
  intro m hm i hi
  have hord := h i hi
  rw [variableOrder_algebraMap, Finset.le_inf_iff] at hord
  have hm0 : (p.coeff m : LaurentRing ℤ (Σ k : K, Fin (r k + 1))).coeff ≠ 0 :=
    fun hc ↦ Finsupp.mem_support_iff.mp hm (Subtype.ext (AddMonoidAlgebra.coeff_injective hc))
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hm0
  let n : (I ⊕ Σ k : K, Fin (r k + 1)) →₀ ℤ :=
    Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m, b)
  have hcoeff : (toTotalLaurent r I p).coeff n =
      ((p.coeff m : LaurentRing ℤ (Σ k : K, Fin (r k + 1))).coeff b) := by
    simp [toTotalLaurent_apply, coeff_sumAlgEquiv_symm, n]
  have hn_mem : n ∈ (toTotalLaurent r I p).coeff.support := by
    rw [Finsupp.mem_support_iff, hcoeff]
    exact Finsupp.mem_support_iff.mp hb
  have hn0 := hord n hn_mem
  have hcoord : n (Sum.inl i) = m i := by simp [n]
  exact hcoord ▸ WithTop.coe_le_coe.mp hn0

end TotalLaurent

section PositivePattern

variable {K I : Type*} {row : K ↪ I}

private abbrev PosIdx (K I : Type*) (r : K → ℕ) := I ⊕ Σ k : K, Fin (r k + 1)

private noncomputable def posPolynomial (r : K → ℕ) (hr : ∀ k, 0 < r k) (k : K) :
    ExchangePolynomial (QsfZero (PosIdx K I r)) where
  degree := r k
  degree_pos := hr k
  coeff l := if h : l ≤ r k then QsfZero.X (Sum.inr ⟨k, ⟨l, Nat.lt_succ_of_le h⟩⟩) else 0
  coeff_eq_zero l hl := by simp [Nat.not_le.mpr hl]
  isUnit_coeff_zero := by simp
  isUnit_coeff_degree := by simp

@[simp]
private theorem degree_posPolynomial (hr : ∀ k, 0 < r k) (k : K) :
    (posPolynomial (I := I) r hr k).degree = r k :=
  (rfl)

@[simp]
private theorem coeff_posPolynomial (hr : ∀ k, 0 < r k) (k : K) {l : ℕ} (hl : l ≤ r k) :
    (posPolynomial (I := I) r hr k).coeff l =
      QsfZero.X (Sum.inr ⟨k, ⟨l, Nat.lt_succ_of_le hl⟩⟩) := by
  simp [posPolynomial, hl]

private noncomputable def posExchangeData (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) :
    ExchangeData (QsfZero (PosIdx K I r)) row where
  exchange := B
  polynomial := posPolynomial r hr
  degree_dvd i k := by simp [hd i k]

private noncomputable def posExchangeElement [Fintype I] {r : K → ℕ}
    (d : ExchangeData (QsfZero (PosIdx K I r)) row) (x : I → Qsf (PosIdx K I r)) (k : K) :
    QsfZero (PosIdx K I r) :=
  ∑ l ∈ Finset.range ((d.polynomial k).degree + 1),
    (d.polynomial k).coeff l *
      ((∏ i : I, x i ^ d.exchangeExponent k l i : Qsf (PosIdx K I r)) :
        QsfZero (PosIdx K I r))

private theorem isUnit_posExchangeElement [Fintype I] {r : K → ℕ}
    (d : ExchangeData (QsfZero (PosIdx K I r)) row) (x : I → Qsf (PosIdx K I r)) (k : K) :
    IsUnit (posExchangeElement d x k) := by
  rw [isUnit_iff_ne_zero, posExchangeElement]
  intro h
  have h0 := (Finset.sum_eq_zero_iff.mp h) 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  have hu := ((d.polynomial k).isUnit_coeff_zero).mul
    (∏ i : I, x i ^ d.exchangeExponent k 0 i).isUnit
  exact hu.ne_zero h0

private noncomputable def posStep [Fintype I] [DecidableEq I] [DecidableEq K] {r : K → ℕ}
    (st : ExchangeData (QsfZero (PosIdx K I r)) row × (I → Qsf (PosIdx K I r))) (k : K) :
    ExchangeData (QsfZero (PosIdx K I r)) row × (I → Qsf (PosIdx K I r)) :=
  (st.1.mutation (CoefficientSystem.trivial _) k,
    Function.update st.2 (row k) (isUnit_posExchangeElement st.1 st.2 k).unit)

private noncomputable def posWord [Fintype I] [DecidableEq I] [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) :
    ExchangeData (QsfZero (PosIdx K I r)) row × (I → Qsf (PosIdx K I r)) :=
  w.foldl posStep (posExchangeData B r hr hd, fun i ↦ Qsf.X (Sum.inl i))

@[simp]
private theorem posWord_fst [Fintype I] [DecidableEq I] [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) :
    (posWord B r hr hd w).1 =
      (posExchangeData B r hr hd).mutationWord (CoefficientSystem.trivial _) w := by
  simpa [posWord, ExchangeData.mutationWord_eq_foldl] using
    (List.foldl_hom Prod.fst (fun _ _ ↦ rfl)).symm

@[simp]
private theorem posWord_snd_append_singleton [Fintype I] [DecidableEq I] [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (k : K) :
    (posWord B r hr hd (w ++ [k])).2 =
      Function.update (posWord B r hr hd w).2 (row k)
        (isUnit_posExchangeElement (posWord B r hr hd w).1 (posWord B r hr hd w).2 k).unit := by
  simp [posWord, posStep]

private theorem map_exchangeData_eq_map_posExchangeData (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) :
    (exchangeData B r hr hd).map
        ((algebraMap (LaurentRing ℤ (PosIdx K I r)) _).comp
          ((toTotalLaurent r I).comp
            (algebraMap (UniversalCoefficientRing r) _))).toMonoidWithZeroHom =
      (posExchangeData B r hr hd).map QsfZero.toLaurentFractionRing.toMonoidWithZeroHom := by
  ext : 1
  · simp [posExchangeData]
  · funext k
    apply ExchangePolynomial.ext (by simp [posExchangeData])
    intro l hl
    have hl' : l ≤ r k := by simpa using hl
    simp only [ExchangeData.map_polynomial, ExchangePolynomial.coeff_map, exchangeData_polynomial,
      coeff_polynomial hr k ⟨l, Nat.lt_succ_of_le hl'⟩, posExchangeData,
      coeff_posPolynomial hr k hl', RingHom.coe_toMonoidWithZeroHom, RingHom.comp_apply,
      QsfZero.toLaurentFractionRing_X]
    rw [toTotalLaurent_algebraMap_X]

private theorem toTotalFractionRing_seed_monomial [Fintype I] [DecidableEq I] [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (a : I →₀ ℤ)
    (ih : ∀ i : I,
      toTotalFractionRing r I
        (((Seed.isTotal_admissible.mutationWord
            ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val.chart.monomial (Finsupp.single i 1) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I))) =
        QsfZero.toLaurentFractionRing ((posWord B r hr hd w).2 i : QsfZero (PosIdx K I r))) :
    toTotalFractionRing r I
      (((Seed.isTotal_admissible.mutationWord
          ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val.chart.monomial a :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I))) =
      QsfZero.toLaurentFractionRing
        ((∏ j : I, (posWord B r hr hd w).2 j ^ a j : Qsf (PosIdx K I r)) :
          QsfZero (PosIdx K I r)) := by
  rw [BasedChart.monomial_eq_prod_zpow _, Units.coe_prod, map_prod, Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ih j, Units.val_zpow_eq_zpow_val, map_zpow₀]

private theorem seed_coordinate_comparison_step [Fintype I] [DecidableEq I] [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (k : K)
    (ih : ∀ i : I,
      toTotalFractionRing r I
        (((Seed.isTotal_admissible.mutationWord
            ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val.chart.monomial (Finsupp.single i 1) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I))) =
        QsfZero.toLaurentFractionRing ((posWord B r hr hd w).2 i : QsfZero (PosIdx K I r))) :
    let t' := (Seed.isTotal_admissible.mutationWord
      ⟨seed B r hr hd, admissible_seed B hr hd⟩ (w ++ [k])).val
    toTotalFractionRing r I (t'.chart.monomial (Finsupp.single (row k) 1) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) =
      QsfZero.toLaurentFractionRing
        ((isUnit_posExchangeElement (posWord B r hr hd w).1 (posWord B r hr hd w).2 k).unit :
          QsfZero (PosIdx K I r)) := by
  let ιU : UniversalCoefficientRing r →*₀ FractionRing (LaurentRing ℤ (PosIdx K I r)) :=
    ((algebraMap (LaurentRing ℤ (PosIdx K I r)) _).comp
      ((toTotalLaurent r I).comp (algebraMap (UniversalCoefficientRing r) _))).toMonoidWithZeroHom
  let ιQ : QsfZero (PosIdx K I r) →*₀ FractionRing (LaurentRing ℤ (PosIdx K I r)) :=
    QsfZero.toLaurentFractionRing.toMonoidWithZeroHom
  have hstate :
      ((Seed.isTotal_admissible.mutationWord
          ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val.state).map ιU =
        (posWord B r hr hd w).1.map ιQ := by
    rw [Seed.IsTotal.mutationWord_state, seed_state, posWord_fst,
      ExchangeData.map_mutationWord_trivial, ExchangeData.map_mutationWord_trivial,
      map_exchangeData_eq_map_posExchangeData]
  let t := (Seed.isTotal_admissible.mutationWord
    ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val
  have hmut := Seed.isTotal_admissible.isMutation_mutationWord_append_singleton
    ⟨seed B r hr hd, admissible_seed B hr hd⟩ w k
  dsimp only
  rw [IsUnit.unit_spec, hmut.coordinate_eq, Seed.exchangeElement_def, map_sum,
    posExchangeElement, map_sum]
  have hdeg : (t.state.polynomial k).degree = ((posWord B r hr hd w).1.polynomial k).degree := by
    have hs := congrArg (fun d : ExchangeData _ row ↦ (d.polynomial k).degree) hstate
    simp only [ExchangeData.map_polynomial, ExchangePolynomial.degree_map] at hs
    exact hs
  rw [hdeg]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcoeff : ιU ((t.state.polynomial k).coeff l) =
      ιQ (((posWord B r hr hd w).1.polynomial k).coeff l) := by
    have hs := congrArg (fun d : ExchangeData _ row ↦ (d.polynomial k).coeff l) hstate
    simp only [ExchangeData.map_polynomial, ExchangePolynomial.coeff_map] at hs
    exact hs
  have hexp : t.state.exchangeExponent k l = (posWord B r hr hd w).1.exchangeExponent k l := by
    simpa only [ExchangeData.exchangeExponent_map] using
      congrArg (fun d : ExchangeData _ row ↦ d.exchangeExponent k l) hstate
  rw [Algebra.smul_def, map_mul, map_mul, toTotalFractionRing_seed_monomial B r hr hd w _ ih, hexp,
    CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply,
    IsScalarTower.algebraMap_apply (UniversalCoefficientRing r)
      (LaurentRing (UniversalCoefficientRing r) I) _, toTotalFractionRing_algebraMap]
  exact congrArg (· * _) hcoeff

private theorem seed_coordinate_comparison [Fintype I] [DecidableEq I] [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) :
    let t := (Seed.isTotal_admissible.mutationWord
      ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val
    ∀ i : I,
      toTotalFractionRing r I (t.chart.monomial (Finsupp.single i 1) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) =
        QsfZero.toLaurentFractionRing ((posWord B r hr hd w).2 i : QsfZero (PosIdx K I r)) := by
  induction w using List.reverseRecOn with
  | nil =>
    dsimp only
    intro i
    rw [Seed.IsTotal.mutationWord_nil]
    simp only [posWord, List.foldl_nil, Qsf.val_X, QsfZero.toLaurentFractionRing_X,
      val_seed_chart_monomial, toTotalFractionRing_algebraMap]
    rw [← LaurentRing.X_def, toTotalLaurent_X]
  | append_singleton w k ih =>
    dsimp only
    intro i
    rw [posWord_snd_append_singleton]
    by_cases hi : i = row k
    · subst hi
      rw [Function.update_self]
      exact seed_coordinate_comparison_step B r hr hd w k ih
    · have hcoord :=
        (Seed.isTotal_admissible.isMutation_mutationWord_append_singleton
    ⟨seed B r hr hd, admissible_seed B hr hd⟩ w k).coordinate_eq_of_ne i hi
      rw [Function.update_of_ne hi, congrArg Units.val hcoord]
      exact ih i

private theorem tropicalEvaluation_mutated_coeff [DecidableEq I] [DecidableEq K]
    {r : K → ℕ} (j₀ : I) (d : ExchangeData (QsfZero (PosIdx K I r)) row) (k : K)
    (ihc : ∀ j l, l ≤ (d.polynomial j).degree →
      QsfZero.tropicalEvaluation (Sum.inl j₀) ((d.polynomial j).coeff l) = 1)
    (j : K) (l : ℕ) (hl : l ≤ ((d.mutation (CoefficientSystem.trivial _) k).polynomial j).degree) :
    QsfZero.tropicalEvaluation (Sum.inl j₀)
      (((d.mutation (CoefficientSystem.trivial _) k).polynomial j).coeff l) = 1 := by
  let ev := QsfZero.tropicalEvaluation (K := PosIdx K I r) (Sum.inl j₀)
  by_cases hj : j = k
  · subst hj
    rw [ExchangeData.mutation_polynomial, ExchangeData.mutatedPolynomial_self,
      ExchangePolynomial.coeff_reverse]
    rw [ExchangeData.mutation_polynomial, ExchangeData.degree_mutatedPolynomial] at hl
    simp only [hl, ↓reduceIte]
    exact ihc j _ (Nat.sub_le _ _)
  · rw [ExchangeData.mutation_polynomial, ExchangeData.mutatedPolynomial_of_ne _ _ hj]
    rw [ExchangeData.mutation_polynomial, ExchangeData.degree_mutatedPolynomial] at hl
    simp only [CoefficientSystem.trivial_normalize, ExchangePolynomial.coeff_dilate, map_mul]
    have hu0 : Units.map ev.toMonoidHom (d.polynomial k).constantUnit = 1 :=
      Units.ext (by simpa [ev] using ihc k 0 (Nat.zero_le _))
    have hud : Units.map ev.toMonoidHom (d.polynomial k).leadingUnit = 1 :=
      Units.ext (by simpa [ev] using ihc k _ le_rfl)
    have hdiv : Units.map ev.toMonoidHom
        ((d.polynomial k).dilationFactor (d.dividedColumn j (row k))) = 1 := by
      rw [ExchangePolynomial.dilationFactor_def, map_mul, map_inv, map_zpow, map_zpow,
        hu0, hud, one_zpow, one_zpow, inv_one, mul_one]
    have hpow : ev ((((d.polynomial k).dilationFactor (d.dividedColumn j (row k)) :
        (QsfZero (PosIdx K I r))ˣ) ^ l : (QsfZero (PosIdx K I r))ˣ) :
        QsfZero (PosIdx K I r)) = 1 := by
      simpa [ev] using congrArg Units.val (by
        rw [map_pow, hdiv, one_pow] :
          Units.map ev.toMonoidHom
            (((d.polynomial k).dilationFactor (d.dividedColumn j (row k))) ^ l) = 1)
    rw [← Units.val_pow_eq_pow_val]
    dsimp only [ev] at hpow ⊢
    rw [hpow, ihc j l hl, one_mul]

private theorem untrop_tropicalEvaluation_prod_coord_zpow [Fintype I]
    {r : K → ℕ} {j₀ : I} (hne : ∀ k, row k ≠ j₀)
    (d : ExchangeData (QsfZero (PosIdx K I r)) row) (x : I → Qsf (PosIdx K I r))
    (ihx : ∀ i : I, QsfZero.tropicalEvaluation (Sum.inl j₀) (x i : QsfZero (PosIdx K I r)) =
      trop (↑(Finsupp.single i (1 : ℤ) j₀)))
    (k : K) (l : ℕ) :
    untrop (QsfZero.tropicalEvaluation (Sum.inl j₀)
      ((∏ j : I, x j ^ d.exchangeExponent k l j : Qsf (PosIdx K I r)) :
        QsfZero (PosIdx K I r))) =
      (d.exchangeExponent k l j₀ : WithTop ℤ) := by
  classical
  let ev := QsfZero.tropicalEvaluation (K := PosIdx K I r) (Sum.inl j₀)
  rw [Units.coe_prod, map_prod, untrop_prod]
  trans ∑ j : I, if j = j₀ then (d.exchangeExponent k l j₀ : WithTop ℤ) else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]
      exact QsfZero.untrop_tropicalEvaluation_zpow_of_eq_trop_one (x j) (by simpa using ihx j)
        (d.exchangeExponent_nonneg_of_ne k l (hne k).symm)
    · have hu : Units.map ev.toMonoidHom (x j) = 1 :=
        Units.ext (by simpa [ev, Finsupp.single_eq_of_ne (Ne.symm hj), ← trop_zero] using ihx j)
      have hevq : ev ((x j ^ d.exchangeExponent k l j : Qsf (PosIdx K I r)) :
          QsfZero (PosIdx K I r)) = 1 :=
        congrArg Units.val (by
          rw [map_zpow, hu, one_zpow] :
            Units.map ev.toMonoidHom (x j ^ d.exchangeExponent k l j) = 1)
      dsimp only [ev] at hevq
      rw [hevq, untrop_one]
      simp [hj]
  · simp

private theorem tropicalEvaluation_posExchangeElement [Fintype I]
    {r : K → ℕ} {j₀ : I} (hj₀ : j₀ ∉ Set.range row)
    (d : ExchangeData (QsfZero (PosIdx K I r)) row) (x : I → Qsf (PosIdx K I r))
    (ihc : ∀ l ≤ (d.polynomial k).degree,
      QsfZero.tropicalEvaluation (Sum.inl j₀) ((d.polynomial k).coeff l) = 1)
    (ihx : ∀ i : I, QsfZero.tropicalEvaluation (Sum.inl j₀) (x i : QsfZero (PosIdx K I r)) =
      trop (↑(Finsupp.single i (1 : ℤ) j₀))) :
    QsfZero.tropicalEvaluation (Sum.inl j₀) (posExchangeElement d x k) = 1 := by
  classical
  let ev := QsfZero.tropicalEvaluation (K := PosIdx K I r) (Sum.inl j₀)
  have hne (k' : K) : row k' ≠ j₀ := fun h ↦ hj₀ ⟨k', h⟩
  have hterm (l : ℕ) (hl : l ≤ (d.polynomial k).degree) :
      untrop (ev ((d.polynomial k).coeff l *
        ((∏ j : I, x j ^ d.exchangeExponent k l j : Qsf (PosIdx K I r)) :
          QsfZero (PosIdx K I r)))) = (d.exchangeExponent k l j₀ : WithTop ℤ) := by
    rw [map_mul, ihc l hl, one_mul]
    exact untrop_tropicalEvaluation_prod_coord_zpow hne d x ihx k l
  apply MinTropical.untrop_injective
  rw [posExchangeElement, map_sum, Finset.untrop_sum', untrop_one]
  refine le_antisymm ?_ (Finset.le_inf fun l hl ↦ ?_)
  · rcases le_total 0 (d.dividedColumn k j₀) with hcol | hcol
    · refine (Finset.inf_le (Finset.mem_range.mpr (Nat.zero_lt_succ _))).trans ?_
      dsimp only [Function.comp_apply]
      rw [hterm 0 (Nat.zero_le _), ExchangeData.exchangeExponent_apply_of_ne _ _ _ (hne k).symm]
      simp [negPart_eq_zero.mpr hcol]
    · refine (Finset.inf_le (Finset.mem_range.mpr
        (Nat.lt_succ_self (d.polynomial k).degree))).trans ?_
      dsimp only [Function.comp_apply]
      rw [hterm _ le_rfl, ExchangeData.exchangeExponent_apply_of_ne _ _ _ (hne k).symm]
      simp [posPart_eq_zero.mpr hcol]
  · dsimp only [Function.comp_apply]
    rw [hterm l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
    exact WithTop.coe_nonneg.mpr (d.exchangeExponent_nonneg_of_ne k l (hne k).symm)

private theorem tropicalEvaluation_posWord_invariant [Fintype I] [DecidableEq I] [DecidableEq K]
    (B : ExchangeMatrix row) (r : K → ℕ) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {j₀ : I} (hj₀ : j₀ ∉ Set.range row) (w : List K) :
    (∀ k l, l ≤ ((posWord B r hr hd w).1.polynomial k).degree →
      QsfZero.tropicalEvaluation (Sum.inl j₀) (((posWord B r hr hd w).1.polynomial k).coeff l) =
        1) ∧
    (∀ i : I, QsfZero.tropicalEvaluation (Sum.inl j₀)
      ((posWord B r hr hd w).2 i : QsfZero (PosIdx K I r)) =
        trop (↑(Finsupp.single i (1 : ℤ) j₀))) := by
  induction w using List.reverseRecOn with
  | nil =>
    constructor
    · intro k l hl
      have hl' : l ≤ r k := by simpa [posWord, posExchangeData] using hl
      simp [posWord, posExchangeData, hl']
    · intro i
      simp [posWord, Finsupp.single_apply]
  | append_singleton w k ih =>
    obtain ⟨ihc, ihx⟩ := ih
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [posWord_fst, ExchangeData.mutationWord_append, ExchangeData.mutationWord_cons,
        ExchangeData.mutationWord_nil, ← posWord_fst]
      exact tropicalEvaluation_mutated_coeff j₀ _ k ihc
    · rw [posWord_snd_append_singleton]
      by_cases hi : i = row k
      · subst hi
        rw [Function.update_self, IsUnit.unit_spec,
          Finsupp.single_eq_of_ne (fun h : j₀ = row k ↦ hj₀ ⟨k, h.symm⟩)]
        simpa [← trop_zero] using tropicalEvaluation_posExchangeElement hj₀ _ _ (ihc k) ihx
      · rw [Function.update_of_ne hi]
        exact ihx i

end PositivePattern

section PublicAPI

variable {K I : Type*} [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}

/-- The unique finite Laurent representative of the `i`-th coordinate of the universal
polynomial seed after mutating along `w`. -/
noncomputable def laurentCoord (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (i : I) :
    LaurentRing (UniversalCoefficientRing r) I :=
  let s₀ := seed B r hr hd
  let t := (Seed.isTotal_admissible.mutationWord ⟨s₀, admissible_seed B hr hd⟩ w).val
  let ht : s₀.Reachable t :=
    (Seed.isTotal_admissible.isMutationWord_mutationWord ⟨s₀, admissible_seed B hr hd⟩ w).reachable
  s₀.laurentChartExpansion Set.univ ⟨(t.chart.monomial (Finsupp.single i 1) : _),
    ht.coordinate_mem_chartAlgebra i⟩

/-- Evaluating `laurentCoord` in the universal seed chart recovers the mutated coordinate. -/
@[simp]
theorem laurentChart_laurentCoord (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (i : I) :
    (seed B r hr hd).laurentChart (laurentCoord B r hr hd w i) =
      ((Seed.isTotal_admissible.mutationWord
        ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val.chart.monomial (Finsupp.single i 1) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) :=
  (seed B r hr hd).laurentChart_laurentChartExpansion Set.univ _

/-- Along an explicit admitted mutation word from the universal seed, `laurentCoord` evaluates
to the reached coordinate. -/
theorem laurentChart_laurentCoord_of_isMutationWord (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {w : List K}
    {t : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    (h : (seed B r hr hd).IsMutationWord w t) (i : I) :
    (seed B r hr hd).laurentChart (laurentCoord B r hr hd w i) =
      (t.chart.monomial (Finsupp.single i 1) : _) := by
  rw [laurentChart_laurentCoord]
  have ht : (Seed.isTotal_admissible.mutationWord
      ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val = t :=
    (Seed.isTotal_admissible.isMutationWord_iff _ t w).mp h
  rw [ht]

omit [DecidableEq K] in
private theorem laurentChart_seed (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) :
    (seed B r hr hd).laurentChart = Algebra.algHom (UniversalCoefficientRing r)
      (LaurentRing (UniversalCoefficientRing r) I) _ := by
  apply LaurentRing.algHom_ext
  intro j
  rw [Seed.laurentChart_X, val_seed_chart_monomial, LaurentRing.X_def]
  rfl

/-- Every universal polynomial Laurent coordinate has only nonnegative exponents in the frozen
variables. -/
theorem laurentCoord_mem_partiallyLaurent (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (i : I) :
    laurentCoord B r hr hd w i ∈
      partiallyLaurent (UniversalCoefficientRing r) (Set.range row) := by
  apply mem_partiallyLaurent_of_variableOrder_toTotalLaurent_nonneg
  intro j₀ hj₀
  have hval : algebraMap (LaurentRing ℤ (PosIdx K I r))
      (FractionRing (LaurentRing ℤ (PosIdx K I r)))
      (toTotalLaurent r I (laurentCoord B r hr hd w i)) =
      QsfZero.toLaurentFractionRing ((posWord B r hr hd w).2 i : QsfZero (PosIdx K I r)) := by
    rw [← toTotalFractionRing_algebraMap, ← seed_coordinate_comparison B r hr hd w i]
    congr 1
    rw [← laurentChart_laurentCoord B r hr hd w i]
    exact (DFunLike.congr_fun (laurentChart_seed B r hr hd) _).symm
  rw [hval, QsfZero.variableOrder_eq_tropicalEvaluation,
    (tropicalEvaluation_posWord_invariant B r hr hd hj₀ w).2 i, untrop_trop]
  exact WithTop.coe_nonneg.mpr (Finsupp.single_nonneg.mpr (zero_le_one : (0 : ℤ) ≤ 1) j₀)

/-- At the empty word, `laurentCoord` is the initial Laurent variable. -/
@[simp]
theorem laurentCoord_nil (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (i : I) :
    laurentCoord B r hr hd [] i = LaurentRing.X i := by
  apply (seed B r hr hd).laurentChart_injective
  rw [laurentChart_laurentCoord, Seed.IsTotal.mutationWord_nil, Seed.laurentChart_X]

/-- Frozen universal Laurent coordinates remain unchanged along every mutation word. -/
@[simp]
theorem laurentCoord_of_notMem_range (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K)
    {i : I} (hi : i ∉ Set.range row) :
    laurentCoord B r hr hd w i = LaurentRing.X i := by
  apply (seed B r hr hd).laurentChart_injective
  rw [laurentChart_laurentCoord]
  have hrch : (seed B r hr hd).Reachable
      (Seed.isTotal_admissible.mutationWord ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val :=
    (Seed.isTotal_admissible.isMutationWord_mutationWord
      ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).reachable
  rw [hrch.frozen_coordinate_eq hi, Seed.laurentChart_X]

/-- Mutating in direction `k` leaves all other universal Laurent coordinates unchanged. -/
@[simp]
theorem laurentCoord_append_singleton_of_ne (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K)
    {k : K} {i : I} (hi : i ≠ row k) :
    laurentCoord B r hr hd (w ++ [k]) i = laurentCoord B r hr hd w i := by
  apply (seed B r hr hd).laurentChart_injective
  rw [laurentChart_laurentCoord, laurentChart_laurentCoord]
  exact congrArg Units.val
    ((Seed.isTotal_admissible.isMutation_mutationWord_append_singleton
    ⟨seed B r hr hd, admissible_seed B hr hd⟩ w k).coordinate_eq_of_ne i hi)

/-- Clearing the old coordinate in the mutated universal Laurent coordinate gives the universal
polynomial exchange sum in the preceding coordinates. -/
theorem laurentCoord_append_singleton_mul (B : ExchangeMatrix row) (r : K → ℕ)
    (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (w : List K) (k : K) :
    laurentCoord B r hr hd (w ++ [k]) (row k) * laurentCoord B r hr hd w (row k) =
      ∑ l ∈ Finset.range (r k + 1),
        (((exchangeData B r hr hd).mutationWord
          (CoefficientSystem.trivial _) w).polynomial k).coeff l •
          ∏ a : I, laurentCoord B r hr hd w a ^
            (((exchangeData B r hr hd).mutationWord
              (CoefficientSystem.trivial _) w).exchangeExponent
              k l a + Finsupp.single (row k) 1 a).toNat := by
  apply (seed B r hr hd).laurentChart_injective
  rw [map_mul, laurentChart_laurentCoord, laurentChart_laurentCoord]
  let t := (Seed.isTotal_admissible.mutationWord
    ⟨seed B r hr hd, admissible_seed B hr hd⟩ w).val
  have hmut := Seed.isTotal_admissible.isMutation_mutationWord_append_singleton
    ⟨seed B r hr hd, admissible_seed B hr hd⟩ w k
  have hstate :
      t.state = (exchangeData B r hr hd).mutationWord (CoefficientSystem.trivial _) w := by
    simp [t, seed_state]
  have hdeg : (t.state.polynomial k).degree = r k := by
    rw [hstate, ExchangeData.degree_mutationWord, exchangeData_polynomial, degree_polynomial]
  rw [hmut.coordinate_eq, Seed.exchangeElement_def, Finset.sum_mul, map_sum, hdeg]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_mul_assoc, CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply,
    hstate, map_prod, t.chart.val_monomial_mul]
  simp only [one_zpow, Units.val_one, one_smul]
  congr 1
  rw [t.chart.monomial_eq_prod_zpow, Units.coe_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hnonneg := ((exchangeData B r hr hd).mutationWord
    (CoefficientSystem.trivial _) w).exchangeExponent_add_single_nonneg k l a
  rw [Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg hnonneg, zpow_natCast, Finsupp.add_apply]
  dsimp only [t]
  rw [← laurentChart_laurentCoord B r hr hd w a, ← map_pow]

end PublicAPI

end TauCeti.UniversalCoefficientRing
