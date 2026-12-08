/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.Tropical
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal
public import TauCeti.Algebra.MvPolynomial.Laurent.Order
import Mathlib.Algebra.Tropical.BigOperators
import TauCeti.Algebra.Tropical.WithZero

/-!
# Orders of subtraction-free rational functions

The order of a subtraction-free rational function in one variable is the min-tropical
specialization sending that variable to exponent one and all others to exponent zero.
On nonzero functions, addition therefore takes the minimum of the two orders, even when
the orders coincide. The comparison takes place in the fraction field of the integral
Laurent ring, so it also reads off the least exponent in any finite Laurent representative.
-/

public section

noncomputable section

namespace TauCeti

open MinTropical CoefficientSemifield

variable {K : Type*}

namespace QsfZero

/-- The embedding of subtraction-free rational functions into the fraction field of the
integral Laurent ring. -/
def toLaurentFractionRing : QsfZero K →+* FractionRing (LaurentRing ℤ K) :=
  (IsFractionRing.lift
    (g := (algebraMap (LaurentRing ℤ K) _).comp MvPolynomial.toLaurent.toRingHom)
    ((IsFractionRing.injective _ _).comp MvPolynomial.toLaurent_injective)).comp (toFractionRing K)

/-- Natural polynomials enter the Laurent fraction field with the same coefficients and
exponents read as integers. -/
@[simp]
theorem toLaurentFractionRing_algebraMap (p : MvPolynomial K ℕ) :
    toLaurentFractionRing (algebraMap _ (QsfZero K) p) =
      algebraMap (LaurentRing ℤ K) _
        (MvPolynomial.toLaurent (MvPolynomial.map (Nat.castRingHom ℤ) p)) := by
  simp [toLaurentFractionRing]

/-- The embedding sends each subtraction-free generator to the corresponding Laurent variable. -/
@[simp]
theorem toLaurentFractionRing_X (i : K) :
    toLaurentFractionRing (X i) = algebraMap (LaurentRing ℤ K) _ (LaurentRing.X i) := by
  simp [← algebraMap_X]

/-- Subtraction-free functions have faithful images in the Laurent fraction field. -/
theorem toLaurentFractionRing_injective : Function.Injective (toLaurentFractionRing (K := K)) := by
  rw [toLaurentFractionRing, RingHom.coe_comp]
  exact (RingHom.injective _).comp toFractionRing_injective

/-- Semiring evaluation at the tropical units recording the exponent in one variable. -/
private def tropicalEvaluation (f : K) : QsfZero K →+* MinTropical (WithTop ℤ) :=
  withZeroEquiv.toRingHom.comp <|
    eval (fun i ↦ unitsWithZeroRingEquiv.symm (trop (Finsupp.single i (1 : ℤ) f)))

private theorem tropicalEvaluation_comp_algebraMap (f : K) :
    (tropicalEvaluation f).comp (algebraMap (MvPolynomial K ℕ) (QsfZero K)) =
      MvPolynomial.eval₂Hom (Nat.castRingHom _) (fun i ↦ trop (↑(Finsupp.single i (1 : ℤ) f))) := by
  apply MvPolynomial.ringHom_ext <;> simp [tropicalEvaluation]

private theorem variableOrder_natPolynomial (f : K) (p : MvPolynomial K ℕ) :
    LaurentRing.variableOrder ℤ f (toLaurentFractionRing (algebraMap _ (QsfZero K) p)) =
      untrop (tropicalEvaluation f (algebraMap _ (QsfZero K) p)) := by
  classical
  have hsupport : ((MvPolynomial.map (Nat.castRingHom ℤ) p).coeff.support) = p.support :=
    MvPolynomial.support_map_of_injective p Nat.cast_injective
  rw [toLaurentFractionRing_algebraMap, LaurentRing.variableOrder_algebraMap,
    MvPolynomial.toLaurent_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_support_of_injective
      (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective), Finset.inf_image,
    hsupport, ← RingHom.comp_apply,
    tropicalEvaluation_comp_algebraMap]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.untrop_sum']
  apply Finset.inf_congr rfl
  intro m hm
  have hcast (n : ℕ) (hn : n ≠ 0) : (n : MinTropical (WithTop ℤ)) = 1 := by
    induction n with
    | zero => contradiction
    | succ n ih =>
      rw [Nat.cast_succ]
      obtain rfl | hn := eq_or_ne n 0
      · simp
      · rw [ih hn]
        apply untrop_injective
        simp
  simp only [Function.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Nat.coe_castRingHom, hcast _ (MvPolynomial.mem_support_iff.mp hm), one_mul,
    Finsupp.mapRange_apply]
  rw [Finsupp.prod_eq_single f]
  · simp [untrop_pow]
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne' hj]
  · exact fun _ ↦ pow_zero _

private theorem variableOrder_eq_tropicalEvaluation (f : K) (p : QsfZero K) :
    LaurentRing.variableOrder ℤ f (toLaurentFractionRing p) = untrop (tropicalEvaluation f p) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (regulars (MvPolynomial K ℕ)) p
  have hb : (b : MvPolynomial K ℕ) ≠ 0 := mem_regulars_iff_ne_zero.mp b.property
  have hspec := IsLocalization.mk'_spec (QsfZero K) a b
  have horder := congrArg (fun z ↦ LaurentRing.variableOrder ℤ f (toLaurentFractionRing z)) hspec
  have htrop := congrArg (fun z ↦ untrop (tropicalEvaluation f z)) hspec
  simp only [map_mul, AddValuation.map_mul] at horder
  simp only [map_mul, untrop_mul] at htrop
  rw [variableOrder_natPolynomial, variableOrder_natPolynomial] at horder
  apply WithTop.add_right_cancel
    (z := untrop (tropicalEvaluation f (algebraMap (MvPolynomial K ℕ) _ (b : MvPolynomial K ℕ))))
  · rw [← variableOrder_natPolynomial, AddValuation.ne_top_iff, ne_eq,
      map_eq_zero_iff _ toLaurentFractionRing_injective,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)]
    exact hb
  · exact horder.trans htrop.symm

end QsfZero

namespace Qsf

/-- Order in one variable agrees with evaluation in the min-tropical coefficient semifield. -/
theorem variableOrder_toLaurentFractionRing (f : K) (p : Qsf K) :
    LaurentRing.variableOrder ℤ f (QsfZero.toLaurentFractionRing (p : QsfZero K)) =
      ↑(untrop (eval (fun i ↦ trop (Finsupp.single i (1 : ℤ) f)) p)) := by
  rw [QsfZero.variableOrder_eq_tropicalEvaluation, QsfZero.tropicalEvaluation, RingHom.comp_apply,
    ← coe_eval_apply]
  exact congrArg untrop (withZeroEquiv_coe _)

/-- Addition of nonzero subtraction-free functions takes the minimum of their orders. -/
theorem variableOrder_toLaurentFractionRing_add (f : K) (p q : Qsf K) :
    LaurentRing.variableOrder ℤ f
        (QsfZero.toLaurentFractionRing ((p : QsfZero K) + (q : QsfZero K))) =
      min (LaurentRing.variableOrder ℤ f (QsfZero.toLaurentFractionRing (p : QsfZero K)))
        (LaurentRing.variableOrder ℤ f (QsfZero.toLaurentFractionRing (q : QsfZero K))) := by
  rw [QsfZero.variableOrder_eq_tropicalEvaluation, map_add, untrop_add,
    QsfZero.variableOrder_eq_tropicalEvaluation, QsfZero.variableOrder_eq_tropicalEvaluation]

end Qsf

end TauCeti
