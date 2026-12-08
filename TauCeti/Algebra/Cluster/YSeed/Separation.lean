/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.YSeed.Points
public import TauCeti.Algebra.Cluster.YSeed.Principal
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal
import Mathlib.Tactic.Ring

/-!
# Hatted Y-seeds and separation of additions

Multiplying each realized coefficient by the coordinate monomial of its exchange column gives
a hatted Y-seed. Its mutation uses the addition of the coordinate semifield. The hatted
coefficients factor the exchange relation and determine a comparison between point mutations
with different coefficient semifield additions. Using tropical principal coefficients as the
reference gives the subtraction-free separation formula. Its denominator is the evaluation
of the principal coordinate at one in the coefficient semifield.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Proposition 3.9,
  Proposition 3.12 and Theorem 3.7.
-/

public section

namespace TauCeti.YSeed

variable {K P Q : Type*} [Fintype K] [CoefficientSemifield P] [CoefficientSemifield Q]

/-- Fomin–Zelevinsky's hatted Y-seed. Its coefficient in direction `j` is the realized
coefficient multiplied by the coordinate monomial of column `j`. -/
def hat (s : YSeed K P) (φ : P →* Q) (x : K → Q) : YSeed K Q where
  coefficient j := φ (s.coefficient j) * ∏ i, x i ^ s.exchangeMatrix.matrix i j
  exchangeMatrix := s.exchangeMatrix

/-- The hatted coefficient is the realized coefficient times the exchange-column monomial. -/
@[simp]
theorem hat_coefficient (s : YSeed K P) (φ : P →* Q) (x : K → Q) (j : K) :
    (s.hat φ x).coefficient j = φ (s.coefficient j) * ∏ i, x i ^ s.exchangeMatrix.matrix i j :=
  (rfl)

/-- Taking hatted coefficients retains the exchange matrix and its symmetrizer. -/
@[simp]
theorem hat_exchangeMatrix (s : YSeed K P) (φ : P →* Q) (x : K → Q) :
    (s.hat φ x).exchangeMatrix = s.exchangeMatrix :=
  (rfl)

/-- Factoring out the negative-part monomial expresses the exchange as one plus the hatted
coefficient, divided by the realized coefficient normalizer. -/
theorem pointExchange_eq_hat (s : YSeed K P) (φ : P →* Q) (x : K → Q) (k : K) :
    s.pointExchange φ x k =
      (((s.hat φ x).coefficient k + 1) * ∏ i, x i ^ (-s.exchangeMatrix.matrix i k)⁺) /
        φ (s.coefficient k + 1) := by
  have hexp (b : ℤ) : b + (-b)⁺ = b⁺ := by
    rw [posPart_neg]
    exact (sub_eq_iff_eq_add.mp (posPart_sub_negPart b)).symm
  rw [pointExchange_def, hat_coefficient, add_mul, one_mul, mul_assoc,
    ← Finset.prod_mul_distrib]
  simp only [← zpow_add, hexp]

variable {T : Type*} [CoefficientSemifield T]

/-- Re-evaluating the hatted coefficients of a point with divided coordinates cancels
the monomials of the dividing point. -/
private theorem hat_hat_div (s : YSeed K T) (ψ : T →* P) (φ : P →* Q) (d : K → P) (x : K → Q) :
    (s.hat ψ d).hat φ (fun i ↦ x i / φ (d i)) = s.hat (φ.comp ψ) x := by
  apply YSeed.ext
  · funext j
    simp only [hat_coefficient, hat_exchangeMatrix, MonoidHom.comp_apply, map_mul, map_prod,
      map_zpow, div_zpow, Finset.prod_div_distrib]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  · simp

variable [DecidableEq K]

/-- The coordinate monomial of an unmutated column changes by an exchange factor and the
positive power of the old pivot-column monomial. -/
private theorem prod_zpow_mutation (s : YSeed K P) (φ : P →* Q) (x : K → Q)
    {k j : K} (hj : j ≠ k) :
    (∏ i, s.pointMutation φ k x i ^ (s.mutation k).exchangeMatrix.matrix i j) =
      (∏ i, x i ^ s.exchangeMatrix.matrix i j) *
        (∏ i, x i ^ s.exchangeMatrix.matrix i k) ^ (s.exchangeMatrix.matrix k j)⁺ *
        ((∏ i, x i ^ (-s.exchangeMatrix.matrix i k)⁺) / s.pointExchange φ x k) ^
          s.exchangeMatrix.matrix k j := by
  let b := s.exchangeMatrix.matrix
  have hdiag : b k k = 0 := s.exchangeMatrix.matrix_row_self k
  have hexp (a d : ℤ) : a⁺ * d⁺ - a⁻ * d⁻ = a * d⁺ + a⁻ * d := by
    calc
      _ = (a⁺ - a⁻) * d⁺ + a⁻ * (d⁺ - d⁻) := by ring
      _ = _ := by rw [posPart_sub_negPart, posPart_sub_negPart]
  -- Split off the pivot row, the only row where the coordinate changes.
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [mutation_exchangeMatrix, ExchangeMatrix.mutation_matrix,
    matrixMutation_refl_apply_row, pointMutation_self]
  have hprod :
      (∏ i ∈ Finset.univ.erase k, s.pointMutation φ k x i ^
        matrixMutation (Function.Embedding.refl K) b k i j) =
      ∏ i ∈ Finset.univ.erase k,
        (x i ^ b i j * (x i ^ b i k) ^ (b k j)⁺) * (x i ^ (-b i k)⁺) ^ b k j := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik := (Finset.mem_erase.mp hi).1
    rw [pointMutation_of_ne _ _ hik, matrixMutation_refl_apply_of_ne hik hj]
    rw [add_sub_assoc, hexp, ← posPart_neg, zpow_add, zpow_add, zpow_mul, zpow_mul, ← mul_assoc]
  rw [hprod]
  simp only [Finset.prod_mul_distrib, Finset.prod_zpow]
  have hcol : (∏ i ∈ Finset.univ.erase k, x i ^ b i k) = ∏ i, x i ^ b i k :=
    Finset.prod_erase _ (by simp [hdiag])
  have hneg : (∏ i ∈ Finset.univ.erase k, x i ^ (-b i k)⁺) = ∏ i, x i ^ (-b i k)⁺ :=
    Finset.prod_erase _ (by simp [hdiag])
  -- The diagonal zero permits the two pivot-column products to use all rows.
  rw [hcol, hneg]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ b i j) (Finset.mem_univ k)]
  simp only [b, div_zpow, zpow_neg]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Hatted coefficients obey the Y-mutation rule in the coordinate semifield. The realization
map of the original coefficients need only preserve multiplication. -/
theorem hat_mutation (s : YSeed K P) (φ : P →* Q) (x : K → Q) (k : K) :
    (s.mutation k).hat φ (s.pointMutation φ k x) = (s.hat φ x).mutation k := by
  apply YSeed.ext
  · funext j
    by_cases hj : j = k
    · subst j
      have hprod : (∏ i, s.pointMutation φ k x i ^ s.exchangeMatrix.matrix i k) =
          ∏ i, x i ^ s.exchangeMatrix.matrix i k := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = k
        · subst i
          have hdiag : s.exchangeMatrix.matrix k k = 0 := s.exchangeMatrix.matrix_row_self k
          simp [hdiag]
        · rw [pointMutation_of_ne _ _ hi]
      simp only [hat_coefficient, mutation_coefficient_self, map_inv, mutation_exchangeMatrix,
        ExchangeMatrix.mutation_matrix, matrixMutation_apply_col, zpow_neg,
        Finset.prod_inv_distrib, hprod, mul_inv_rev, mul_comm]
    · rw [hat_coefficient, mutation_coefficient_of_ne _ hj, mutation_coefficient_of_ne _ hj,
        prod_zpow_mutation s φ x hj, pointExchange_eq_hat]
      simp only [hat_exchangeMatrix, map_mul, map_zpow, hat_coefficient, div_zpow, mul_zpow]
      simp [div_eq_mul_inv, zpow_neg, mul_comm, mul_left_comm, mul_assoc]
  · simp

/-- Taking hatted coefficients after point transport agrees with Y-mutation along the same
word, starting from the initial hatted coefficients. -/
theorem hat_mutationWord (s : YSeed K P) (φ : P →* Q) (x : K → Q) (w : List K) :
    (s.mutationWord w).hat φ (s.pointMutationWordEquiv φ w x) = (s.hat φ x).mutationWord w := by
  induction w generalizing s x with
  | nil => simp
  | cons k w ih =>
    simp only [mutationWord_cons, pointMutationWordEquiv_cons, Equiv.trans_apply,
      pointMutationEquiv_apply, ih, hat_mutation]

/-- The normalized exchange after a word, factored into one plus the hatted Y-pattern,
the negative-part coordinate monomial and the coefficient normalizer. -/
theorem pointMutationWordEquiv_append_singleton_mul (s : YSeed K P) (φ : P →* Q)
    (x : K → Q) (w : List K) (k : K) :
    s.pointMutationWordEquiv φ (w ++ [k]) x k * s.pointMutationWordEquiv φ w x k =
      ((((s.hat φ x).mutationWord w).coefficient k + 1) *
        ∏ i, s.pointMutationWordEquiv φ w x i ^ (-(s.mutationWord w).exchangeMatrix.matrix i k)⁺) /
        φ ((s.mutationWord w).coefficient k + 1) := by
  rw [pointMutationWordEquiv_append, ← mutationWord_eq_foldl]
  simp only [Equiv.trans_apply, pointMutationWordEquiv_cons, pointMutationEquiv_apply,
    pointMutationWordEquiv_nil, Equiv.refl_apply, pointMutation_self, div_mul_cancel,
    pointExchange_eq_hat, hat_mutationWord]

/-- The quotient of two point exchanges uses the hatted coefficients of the dividing point.
The coefficient realization maps need only preserve multiplication. -/
theorem pointMutation_div (s : YSeed K T) (ψ : T →* P) (φ : P →* Q)
    (d : K → P) (x : K → Q) (k : K) :
    (s.hat ψ d).pointMutation φ k (fun i ↦ x i / φ (d i)) =
      fun i ↦ s.pointMutation (φ.comp ψ) k x i / φ (s.pointMutation ψ k d i) := by
  funext j
  by_cases hj : j = k
  · subst j
    simp only [pointMutation_self, pointExchange_eq_hat, hat_hat_div, hat_exchangeMatrix,
      MonoidHom.comp_apply, map_div, map_mul, map_prod, map_zpow, div_zpow,
      Finset.prod_div_distrib]
    simp only [hat_coefficient, MonoidHom.coe_comp, Function.comp_apply, posPart_neg,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, mul_inv_rev, inv_inv]
    rw [mul_left_comm (φ (ψ (s.coefficient k + 1))), mul_inv_cancel_left]
  · simp [hj]

/-- Point transport of a quotient along a mutation word is the quotient of the two transports
from the same reference Y-seed. -/
theorem pointMutationWordEquiv_div (s : YSeed K T) (ψ : T →* P) (φ : P →* Q)
    (d : K → P) (x : K → Q) (w : List K) :
    (s.hat ψ d).pointMutationWordEquiv φ w (fun i ↦ x i / φ (d i)) =
      fun i ↦ s.pointMutationWordEquiv (φ.comp ψ) w x i / φ (s.pointMutationWordEquiv ψ w d i) := by
  induction w generalizing s d x with
  | nil => simp only [pointMutationWordEquiv_nil, Equiv.refl_apply]
  | cons k w ih =>
    simp only [pointMutationWordEquiv_cons, Equiv.trans_apply, pointMutationEquiv_apply,
      ← hat_mutation, pointMutation_div, ih]

end TauCeti.YSeed

namespace TauCeti.ExchangeMatrix

variable {K P Q : Type*} [CoefficientSemifield P] [CoefficientSemifield Q]

/-- The universal Y-seed with independent subtraction-free coefficient variables. -/
noncomputable def universalYSeed (B : ExchangeMatrix (Function.Embedding.refl K)) :
    YSeed K (Qsf K) where
  coefficient := Qsf.X
  exchangeMatrix := B

/-- The initial coefficient in each direction is its independent variable. -/
@[simp]
theorem universalYSeed_coefficient (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.universalYSeed.coefficient j = Qsf.X j :=
  (rfl)

/-- The universal seed retains the given matrix and its symmetrizer. -/
@[simp]
theorem universalYSeed_exchangeMatrix (B : ExchangeMatrix (Function.Embedding.refl K)) :
    B.universalYSeed.exchangeMatrix = B :=
  (rfl)

/-- Evaluating the independent coefficients in the universal seed recovers any seed
with the same matrix. By naturality this also evaluates the whole Y-pattern. -/
@[simp]
theorem map_universalYSeed (s : YSeed K P) :
    s.exchangeMatrix.universalYSeed.map (Qsf.eval s.coefficient) = s := by
  apply YSeed.ext
  · funext i
    simp
  · simp

variable [Fintype K] [DecidableEq K]

/-- The subtraction-free coordinate of the principal pattern, with initial coordinates
in the left summand and principal coefficient variables in the right summand. -/
noncomputable def principalPoint (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) :
    K → Qsf (K ⊕ K) :=
  B.principalYSeed.pointMutationWordEquiv (Trop.eval (Qsf.X ∘ Sum.inr)) w (Qsf.X ∘ Sum.inl)

/-- The subtraction-free principal coordinate with all initial mutable coordinates set to one. -/
noncomputable def principalPointAtOne (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) : K → Qsf K :=
  B.principalYSeed.pointMutationWordEquiv (Trop.eval Qsf.X) w (fun _ ↦ 1)

/-- Before any exchanges, the principal coordinates are the initial mutable variables. -/
@[simp]
theorem principalPoint_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.principalPoint [] j = Qsf.X (Sum.inl j) := by
  simp [principalPoint]

/-- At the initial principal seed, setting its mutable coordinate to one gives one. -/
@[simp]
theorem principalPointAtOne_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.principalPointAtOne [] j = 1 := by
  simp [principalPointAtOne]

/-- Evaluating the subtraction-free principal coordinate specializes the entire point word. -/
@[simp]
theorem eval_principalPoint (B : ExchangeMatrix (Function.Embedding.refl K))
    (x y : K → Q) (w : List K) (j : K) :
    Qsf.eval (Sum.elim x y) (B.principalPoint w j) =
      B.principalYSeed.pointMutationWordEquiv (Trop.eval y) w x j := by
  have h := congrFun (B.principalYSeed.map_pointMutationWordEquiv (Trop.eval (Qsf.X ∘ Sum.inr))
    (Qsf.eval (Sum.elim x y)) w (Qsf.X ∘ Sum.inl)) j
  simpa [principalPoint, Trop.comp_eval, Function.comp_def] using h

/-- Evaluating a principal coordinate with mutable coordinates set to one only requires
the values of the principal coefficient variables. -/
@[simp]
theorem eval_principalPointAtOne (B : ExchangeMatrix (Function.Embedding.refl K))
    (y : K → Q) (w : List K) (j : K) :
    Qsf.eval y (B.principalPointAtOne w j) =
      B.principalYSeed.pointMutationWordEquiv (Trop.eval y) w (fun _ ↦ 1) j := by
  have h := congrFun (B.principalYSeed.map_pointMutationWordEquiv (Trop.eval Qsf.X)
    (Qsf.eval y) w (fun _ ↦ 1)) j
  simpa [principalPointAtOne, Trop.comp_eval, Function.comp_def] using h

/-- The principal coordinate at one is obtained by setting just the mutable variables
of the subtraction-free principal coordinate to one. -/
theorem eval_one_principalPoint (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) :
    Qsf.eval (Sum.elim (fun _ ↦ 1) Qsf.X) (B.principalPoint w j) = B.principalPointAtOne w j :=
  B.eval_principalPoint (fun _ ↦ 1) Qsf.X w j

/-- The normalization identity for principal coordinates. Evaluate the universal Y-pattern
at the initial hatted coefficients and evaluate the tropical normalizer multiplicatively.
The same identity applies with all initial mutable coordinates set to one. -/
theorem eval_principalPoint_append_singleton_mul
    (B : ExchangeMatrix (Function.Embedding.refl K)) (x y : K → Q) (w : List K) (k : K) :
    Qsf.eval (Sum.elim x y) (B.principalPoint (w ++ [k]) k) *
        Qsf.eval (Sum.elim x y) (B.principalPoint w k) =
      ((Qsf.eval (fun j ↦ y j * ∏ i, x i ^ B.matrix i j)
          ((B.universalYSeed.mutationWord w).coefficient k) + 1) *
        ∏ i, Qsf.eval (Sum.elim x y) (B.principalPoint w i) ^ (-(B.mutationWord w).matrix i k)⁺) /
        Trop.eval y ((B.principalYSeed.mutationWord w).coefficient k + 1) := by
  let s := B.principalYSeed.hat (Trop.eval y) x
  have h := (YSeed.map_mutationWord s.exchangeMatrix.universalYSeed (Qsf.eval s.coefficient) w).symm
  rw [map_universalYSeed] at h
  have hs : s.coefficient = fun j ↦ y j * ∏ i, x i ^ B.matrix i j := by
    funext j
    simp [s]
  have hc : ((B.principalYSeed.hat (Trop.eval y) x).mutationWord w).coefficient k =
      Qsf.eval (fun j ↦ y j * ∏ i, x i ^ B.matrix i j)
        ((B.universalYSeed.mutationWord w).coefficient k) := by
    rw [← hs]
    simpa only [s, YSeed.map_coefficient, YSeed.hat_exchangeMatrix, principalYSeed_exchangeMatrix]
      using congrArg (fun t : YSeed K Q ↦ t.coefficient k) h
  simp only [eval_principalPoint, B.principalYSeed.pointMutationWordEquiv_append_singleton_mul,
    hc, YSeed.mutationWord_exchangeMatrix, principalYSeed_exchangeMatrix]

end TauCeti.ExchangeMatrix

namespace TauCeti.YSeed

variable {K P Q : Type*} [Fintype K] [DecidableEq K]
  [CoefficientSemifield P] [CoefficientSemifield Q]

/-- The subtraction-free separation formula. Evaluate the principal coordinate at
the initial point and the realized coefficient values. Divide by the realized value
of the principal coordinate with the initial mutable coordinates set to one,
evaluated using the coefficient semifield addition. -/
theorem pointMutationWordEquiv_eq_eval_principalPoint_div (s : YSeed K P) (φ : P →* Q)
    (x : K → Q) (w : List K) (j : K) :
    s.pointMutationWordEquiv φ w x j =
      Qsf.eval (Sum.elim x (φ ∘ s.coefficient)) (s.exchangeMatrix.principalPoint w j) /
        φ (Qsf.eval s.coefficient (s.exchangeMatrix.principalPointAtOne w j)) := by
  simp only [ExchangeMatrix.eval_principalPoint, ExchangeMatrix.eval_principalPointAtOne]
  have hs : s.exchangeMatrix.principalYSeed.hat (Trop.eval s.coefficient) (fun _ ↦ 1) = s := by
    apply YSeed.ext
    · funext i
      simp
    · simp
  have h := s.exchangeMatrix.principalYSeed.pointMutationWordEquiv_div
    (Trop.eval s.coefficient) φ (fun _ ↦ 1) x w
  simpa only [hs, map_one, div_one, Trop.comp_eval] using congrFun h j

end TauCeti.YSeed
