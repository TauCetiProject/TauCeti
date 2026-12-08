/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.YSeed.PrincipalPoint
public import TauCeti.Algebra.Cluster.YSeed.Universal

/-!
# Normalization and separation of additions

Hatted Y-coefficients factor the exchange relation and give the normalization identity
for principal coordinates. Using tropical principal coefficients as a reference gives
the subtraction-free separation formula. Its denominator is the evaluation of the
principal coordinate at one in the coefficient semifield.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Proposition 3.12 and
  Theorem 3.7.
-/

public section

namespace TauCeti.ExchangeMatrix

variable {K Q : Type*} [Fintype K] [DecidableEq K] [CoefficientSemifield Q]

/-- The normalization identity for principal coordinates. Evaluate the universal Y-pattern
at the initial hatted coefficients and evaluate the tropical normalizer multiplicatively. -/
theorem eval_principalPoint_append_singleton_mul
    (B : ExchangeMatrix (Function.Embedding.refl K)) (x y : K → Q) (w : List K) (k : K) :
    Qsf.eval (Sum.elim x y) (B.principalPoint (w ++ [k]) k) *
        Qsf.eval (Sum.elim x y) (B.principalPoint w k) =
      ((Qsf.eval (fun j ↦ y j * ∏ i, x i ^ B.matrix i j)
          ((B.universalYSeed.mutationWord w).coefficient k) + 1) *
        ∏ i, Qsf.eval (Sum.elim x y) (B.principalPoint w i) ^ (-(B.mutationWord w).matrix i k)⁺) /
        Trop.eval y ((B.principalYSeed.mutationWord w).coefficient k + 1) := by
  let s := B.principalYSeed.hat (Trop.eval y) x
  have hs : s.coefficient = fun j ↦ y j * ∏ i, x i ^ B.matrix i j := by
    funext j
    simp [s]
  have hseed : ({ coefficient := s.coefficient, exchangeMatrix := B } : YSeed K Q) = s :=
    YSeed.ext rfl (by simp [s])
  have hc : ((B.principalYSeed.hat (Trop.eval y) x).mutationWord w).coefficient k =
      Qsf.eval (fun j ↦ y j * ∏ i, x i ^ B.matrix i j)
        ((B.universalYSeed.mutationWord w).coefficient k) := by
    have h := B.eval_universalYSeed_mutationWord_coefficient s.coefficient w k
    rw [hseed] at h
    rw [← hs]
    exact h.symm
  simp only [eval_principalPoint, B.principalYSeed.pointMutationWordEquiv_append_singleton_mul,
    hc, YSeed.mutationWord_exchangeMatrix, principalYSeed_exchangeMatrix]

/-- The normalization identity in the subtraction-free semifield on mutable and
principal coefficient variables. -/
theorem principalPoint_append_singleton_mul (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (k : K) :
    B.principalPoint (w ++ [k]) k * B.principalPoint w k =
      ((Qsf.eval (fun j ↦ Qsf.X (Sum.inr j) * ∏ i, Qsf.X (Sum.inl i) ^ B.matrix i j)
          ((B.universalYSeed.mutationWord w).coefficient k) + 1) *
        ∏ i, B.principalPoint w i ^ (-(B.mutationWord w).matrix i k)⁺) /
        Trop.eval (Qsf.X ∘ Sum.inr) ((B.principalYSeed.mutationWord w).coefficient k + 1) := by
  have h : Sum.elim (Qsf.X ∘ Sum.inl) (Qsf.X ∘ Sum.inr) = (Qsf.X : K ⊕ K → Qsf (K ⊕ K)) := by
    funext i
    cases i <;> rfl
  simpa only [h, Qsf.eval_X_left, CoefficientSemifieldHom.id_apply, Function.comp_apply] using
    B.eval_principalPoint_append_singleton_mul (Qsf.X ∘ Sum.inl) (Qsf.X ∘ Sum.inr) w k

/-- The normalization identity with the initial mutable coordinates set to one. -/
theorem principalPointAtOne_append_singleton_mul
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (k : K) :
    B.principalPointAtOne (w ++ [k]) k * B.principalPointAtOne w k =
      (((B.universalYSeed.mutationWord w).coefficient k + 1) *
        ∏ i, B.principalPointAtOne w i ^ (-(B.mutationWord w).matrix i k)⁺) /
        Trop.eval Qsf.X ((B.principalYSeed.mutationWord w).coefficient k + 1) := by
  simpa only [eval_one_principalPoint, one_zpow, Finset.prod_const_one, mul_one,
    Qsf.eval_X_left, CoefficientSemifieldHom.id_apply] using
    B.eval_principalPoint_append_singleton_mul (fun _ ↦ 1) Qsf.X w k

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
  have h := s.exchangeMatrix.principalYSeed.hat_pointMutationWordEquiv_div
    (Trop.eval s.coefficient) φ (fun _ ↦ 1) x w
  simpa only [hs, map_one, div_one, Trop.comp_eval] using congrFun h j

end TauCeti.YSeed
