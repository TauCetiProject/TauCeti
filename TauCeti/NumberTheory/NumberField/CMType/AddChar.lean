/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar

/-!
# The standard additive character in CM-type coordinates

The product of archimedean phases over a CM type is the conjugate of the finite adelic
character on a diagonal point. This allows archimedean characters to be evaluated on
rational points using finite adelic coordinates.
-/

public section

open NumberField Complex
open scoped BigOperators ComplexConjugate

namespace TauCeti.CMType

/-- At a diagonal point `z`, the product of the waves with arguments `−2πi φ(z)` over the
embeddings of a CM type is the conjugate of the standard finite adelic character of `z`. -/
theorem prod_exp_sub_conj_mul_eq_conj_finiteAdeleAddChar {E : Type*} [Field E] [NumberField E]
    (Φ : CMType E) (z : E) :
    ∏ φ ∈ (Φ : Set (E →+* ℂ)).toFinite.toFinset,
      exp ((-(2 * (Real.pi : ℂ) * I) * φ z) - conj (-(2 * (Real.pi : ℂ) * I) * φ z)) =
      conj (GlobalNumberFields.finiteAdeleAddChar E (algebraMap E _ z) : ℂ) := by
  classical
  rw [← exp_sum, GlobalNumberFields.finiteAdeleAddChar_algebraMap, ← Circle.coe_inv_eq_conj,
    numberFieldTraceChar_apply, ← AddChar.map_neg_eq_inv, Real.fourierChar_apply]
  have htrace : ∑ φ ∈ (Φ : Set (E →+* ℂ)).toFinite.toFinset, φ z = Φ.typeTrace z := by
    rw [typeTrace_apply, finsum_mem_eq_toFinset_sum]
    congr 1
    ext φ
    simp
  congr 1
  -- Conjugation negates the imaginary coefficient, so the two type traces add.
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_neg, neg_neg, ← Finset.mul_sum,
    ← map_sum, htrace, ← typeTrace_star]
  calc
    _ = -(2 * (Real.pi : ℂ) * I) * (Φ.typeTrace z + (star Φ).typeTrace z) := by ring
    _ = _ := by
      rw [typeTrace_add_typeTrace_star_eq_trace]
      have hcast (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := by simp
      simp only [hcast, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ratCast,
        Complex.ofReal_ofNat]
      ring

end TauCeti.CMType
