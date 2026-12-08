/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.Order
public import TauCeti.Algebra.Cluster.YSeed.Geometric

/-!
# Frozen orders in geometric cluster patterns

A geometric coefficient pattern has a canonical subtraction-free coordinate in each
mutable direction after each finite mutation word. Its order at any frozen variable is
zero. Consequently any Laurent polynomial representing that coordinate has only
nonnegative frozen exponents, and in each frozen direction its support meets exponent
zero. The results hold for arbitrary frozen index sets and do not assume Laurentness of
the coordinates.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Proposition 11.2, for polynomial dependence on frozen variables.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, §2, for the
  normalized geometric exchange and the subtraction-free semifield.
-/

public section

noncomputable section

namespace TauCeti.YSeed

open MinTropical

variable {K J : Type*} [Fintype K] [DecidableEq K]

/-- The subtraction-free coordinate obtained by iterating normalized geometric exchange
from the mutable and frozen generators of the universal coefficient semifield. -/
def subtractionFreeCoordinate (s : YSeed K (Trop J)) (w : List K) (k : K) : Qsf (K ⊕ J) :=
  s.pointMutationWordEquiv (Trop.eval fun j ↦ Qsf.X (Sum.inr j)) w
    (fun i ↦ Qsf.X (Sum.inl i)) k

/-- The subtraction-free coordinate is computed by the geometric Y-seed word action. -/
theorem subtractionFreeCoordinate_def (s : YSeed K (Trop J)) (w : List K) (k : K) :
    s.subtractionFreeCoordinate w k =
      s.pointMutationWordEquiv (Trop.eval fun j ↦ Qsf.X (Sum.inr j)) w
        (fun i ↦ Qsf.X (Sum.inl i)) k :=
  (rfl)

/-- The empty word gives the original mutable generator. -/
@[simp]
theorem subtractionFreeCoordinate_nil (s : YSeed K (Trop J)) (k : K) :
    s.subtractionFreeCoordinate [] k = Qsf.X (Sum.inl k) := by
  simp [subtractionFreeCoordinate_def]

/-- Appending a mutation applies normalized exchange at the Y-seed reached by the word. -/
theorem subtractionFreeCoordinate_append_singleton (s : YSeed K (Trop J)) (w : List K) (k : K) :
    s.subtractionFreeCoordinate (w ++ [k]) =
      (s.mutationWord w).pointMutation (Trop.eval fun j ↦ Qsf.X (Sum.inr j)) k
        (s.subtractionFreeCoordinate w) := by
  have coordinate (v : List K) :
      s.subtractionFreeCoordinate v =
        s.pointMutationWordEquiv (Trop.eval fun j ↦ Qsf.X (Sum.inr j)) v
          (fun i ↦ Qsf.X (Sum.inl i)) :=
    funext (s.subtractionFreeCoordinate_def v)
  simp [coordinate, pointMutationWordEquiv_append, mutationWord_eq_foldl]

/-- If all mutable tropical coordinates are one, each exchange leaves them one when the
coefficient map reads just one frozen exponent. -/
private theorem pointMutation_one_frozen (s : YSeed K (Trop J)) (f : J) (k : K) :
    s.pointMutation (Trop.eval fun j ↦ trop (Finsupp.single j (1 : ℤ) f)) k (fun _ ↦ 1) =
      (fun _ ↦ 1) := by
  funext i
  obtain rfl | hi := eq_or_ne i k
  · apply untrop_injective
    simp only [pointMutation_self, pointExchange_def, one_zpow, Finset.prod_const_one, mul_one,
      div_one, untrop_div, untrop_add, untrop_one, Trop.untrop_eval_single, Int.zsmul_eq_mul,
      InfTropical.toAdd_add, InfTropical.toAdd_one, Finsupp.inf_apply, Finsupp.zero_apply, sub_self]
  · simp [pointMutation_of_ne _ _ hi]

private theorem pointMutationWordEquiv_one_frozen (s : YSeed K (Trop J)) (f : J) (w : List K) :
    s.pointMutationWordEquiv (Trop.eval fun j ↦ trop (Finsupp.single j (1 : ℤ) f)) w
      (fun _ ↦ 1) = (fun _ ↦ 1) := by
  induction w generalizing s with
  | nil => simp
  | cons k w ih => simp [pointMutation_one_frozen, ih]

/-- The order at any frozen variable of a subtraction-free mutable coordinate is zero,
for every mutation word. -/
theorem variableOrder_subtractionFreeCoordinate (s : YSeed K (Trop J))
    (w : List K) (k : K) (f : J) :
    LaurentRing.variableOrder ℤ (Sum.inr f : K ⊕ J)
      (QsfZero.toLaurentFractionRing (s.subtractionFreeCoordinate w k : QsfZero (K ⊕ J))) = 0 := by
  rw [Qsf.variableOrder_toLaurentFractionRing, subtractionFreeCoordinate_def]
  let evalOrder : CoefficientSemifieldHom (Qsf (K ⊕ J)) (MinTropical ℤ) :=
    Qsf.eval fun i ↦ trop (Finsupp.single i (1 : ℤ) (Sum.inr f))
  have h := congrFun (s.map_pointMutationWordEquiv (Trop.eval fun j ↦ Qsf.X (Sum.inr j))
    evalOrder w (fun i ↦ Qsf.X (Sum.inl i))) k
  have hcoeff : evalOrder.toMonoidHom.comp (Trop.eval fun j ↦ Qsf.X (Sum.inr j)) =
      Trop.eval (fun j ↦ trop (Finsupp.single j (1 : ℤ) f)) := by
    apply Trop.monoidHom_ext
    classical
    intro j
    simp [evalOrder, Finsupp.single_apply]
  have hinit : evalOrder ∘ (fun i : K ↦ Qsf.X (Sum.inl i : K ⊕ J)) = fun _ ↦ 1 := by
    funext i
    classical
    simp [evalOrder, Finsupp.single_apply]
  rw [hcoeff, hinit, pointMutationWordEquiv_one_frozen] at h
  simpa [evalOrder] using
    congrArg (fun a : MinTropical ℤ ↦ (↑(untrop a) : WithTop ℤ)) h

/-- Every Laurent representative of a geometric mutable coordinate is polynomial in the
frozen variables. -/
theorem mem_partiallyLaurent_of_eq_subtractionFreeCoordinate (s : YSeed K (Trop J))
    (w : List K) (k : K) {p : LaurentRing ℤ (K ⊕ J)}
    (hp : algebraMap (LaurentRing ℤ (K ⊕ J)) _ p =
      QsfZero.toLaurentFractionRing (s.subtractionFreeCoordinate w k : QsfZero (K ⊕ J))) :
    p ∈ LaurentRing.partiallyLaurent ℤ (Set.range Sum.inl) := by
  rw [LaurentRing.mem_partiallyLaurent_iff_variableOrder_nonneg
    (F := FractionRing (LaurentRing ℤ (K ⊕ J)))]
  intro i hi
  cases i with
  | inl i => exact (hi ⟨i, rfl⟩).elim
  | inr j => rw [hp, variableOrder_subtractionFreeCoordinate]

/-- The support of a Laurent representative attains exponent zero in each frozen variable. -/
theorem exists_mem_support_subtractionFreeCoordinate_frozen_eq_zero (s : YSeed K (Trop J))
    (w : List K) (k : K) (f : J) {p : LaurentRing ℤ (K ⊕ J)}
    (hp : algebraMap (LaurentRing ℤ (K ⊕ J)) _ p =
      QsfZero.toLaurentFractionRing (s.subtractionFreeCoordinate w k : QsfZero (K ⊕ J))) :
    ∃ m ∈ p.coeff.support, m (Sum.inr f) = 0 := by
  have horder := s.variableOrder_subtractionFreeCoordinate w k f
  rw [← hp, LaurentRing.variableOrder_algebraMap] at horder
  have hne : p.coeff.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.inf_empty] at horder
    exact WithTop.top_ne_coe horder
  obtain ⟨m, hm, hv⟩ := p.coeff.support.exists_mem_eq_inf hne (fun m ↦ (m (Sum.inr f) : WithTop ℤ))
  exact ⟨m, hm, WithTop.coe_eq_coe.mp (hv.symm.trans horder)⟩

end TauCeti.YSeed
