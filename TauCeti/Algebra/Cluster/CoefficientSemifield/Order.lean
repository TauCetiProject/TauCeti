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

/-!
# Orders of subtraction-free rational functions

The order of a subtraction-free rational function in one variable is the min-tropical
specialization sending that variable to exponent one and all others to exponent zero.
Addition therefore takes the minimum of the two orders, with zero having order infinity.
The comparison takes place in the fraction field of the integral Laurent ring, so it also
reads off the least exponent in any finite Laurent representative.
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

/-- Semiring evaluation sending the variable indexed by `f` to tropical exponent one
and every other variable to exponent zero. -/
def tropicalEvaluation (f : K) : QsfZero K →+* MinTropical (WithTop ℤ) :=
  withZeroEquiv.toRingHom.comp <|
    eval (fun i ↦ unitsWithZeroRingEquiv.symm (trop (Finsupp.single i (1 : ℤ) f)))

/-- A generator evaluates to the tropical exponent recording its degree in the chosen variable. -/
@[simp]
theorem tropicalEvaluation_X (f i : K) :
    tropicalEvaluation f (X i) = trop (↑(Finsupp.single i (1 : ℤ) f)) := by
  simp [tropicalEvaluation]

/-- Integer powers of a subtraction-free unit multiply its finite tropical order by
the exponent. -/
theorem untrop_tropicalEvaluation_zpow {f : K} (x : Qsf K) {a : ℤ}
    (hx : tropicalEvaluation f (x : QsfZero K) = trop (a : WithTop ℤ)) (e : ℤ) :
    untrop (tropicalEvaluation f ((x ^ e : Qsf K) : QsfZero K)) =
      ((e * a : ℤ) : WithTop ℤ) := by
  let g := (withZeroEquiv (Γ := ℤ)).symm.toRingHom.comp (tropicalEvaluation f)
  let f := WithZero.unitsWithZeroEquiv.toMonoidHom.comp (Units.map g.toMonoidHom)
  have hf (y : Qsf K) : (f y : WithZero (MinTropical ℤ)) = g (y : QsfZero K) :=
    WithZero.coe_unitsWithZeroEquiv_eq_units_val _
  have hx' : f x = trop a := WithZero.coe_inj.mp (by
    simp only [hf, g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, hx, withZeroEquiv_symm_trop])
  have he := congrArg (withZeroEquiv (Γ := ℤ)) (hf (x ^ e))
  simp only [g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, withZeroEquiv_coe, map_zpow, hx'] at he
  rw [← he, untrop_trop, untrop_zpow, untrop_trop, Int.zsmul_eq_mul]

private theorem tropicalEvaluation_comp_algebraMap (f : K) :
    (tropicalEvaluation f).comp (algebraMap (MvPolynomial K ℕ) (QsfZero K)) =
      MvPolynomial.eval₂Hom (Nat.castRingHom _) (fun i ↦ trop (↑(Finsupp.single i (1 : ℤ) f))) := by
  apply MvPolynomial.ringHom_ext <;> simp [tropicalEvaluation]

private theorem variableOrder_natPolynomial (f : K) (p : MvPolynomial K ℕ) :
    LaurentRing.variableOrder ℤ f (toLaurentFractionRing (algebraMap _ (QsfZero K) p)) =
      untrop (tropicalEvaluation f (algebraMap _ (QsfZero K) p)) := by
  rw [toLaurentFractionRing_algebraMap, LaurentRing.variableOrder_algebraMap_toLaurent,
    MvPolynomial.support_map_of_injective p Nat.cast_injective, ← RingHom.comp_apply,
    tropicalEvaluation_comp_algebraMap]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.untrop_sum']
  refine Finset.inf_congr rfl fun m hm ↦ ?_
  simp only [Function.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Nat.coe_castRingHom, MinTropical.natCast_eq_one (MvPolynomial.mem_support_iff.mp hm), one_mul]
  rw [Finsupp.prod_eq_single f]
  · simp [untrop_pow]
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne' hj]
  · exact fun _ ↦ pow_zero _

/-- The order of a subtraction-free function is its tropical evaluation in the chosen variable. -/
theorem variableOrder_eq_tropicalEvaluation (f : K) (p : QsfZero K) :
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

/-- Addition of subtraction-free functions takes the minimum of their orders. -/
theorem variableOrder_toLaurentFractionRing_add (f : K) (p q : QsfZero K) :
    LaurentRing.variableOrder ℤ f (toLaurentFractionRing (p + q)) =
      min (LaurentRing.variableOrder ℤ f (toLaurentFractionRing p))
        (LaurentRing.variableOrder ℤ f (toLaurentFractionRing q)) := by
  rw [variableOrder_eq_tropicalEvaluation]
  simp only [map_add, untrop_add, variableOrder_eq_tropicalEvaluation]

end QsfZero

namespace Qsf

/-- Order in one variable agrees with evaluation in the min-tropical coefficient semifield. -/
theorem variableOrder_toLaurentFractionRing (f : K) (p : Qsf K) :
    LaurentRing.variableOrder ℤ f (QsfZero.toLaurentFractionRing (p : QsfZero K)) =
      ↑(untrop (eval (fun i ↦ trop (Finsupp.single i (1 : ℤ) f)) p)) := by
  rw [QsfZero.variableOrder_eq_tropicalEvaluation, QsfZero.tropicalEvaluation, RingHom.comp_apply,
    ← coe_eval_apply]
  exact congrArg untrop (withZeroEquiv_coe _)

end Qsf

end TauCeti
