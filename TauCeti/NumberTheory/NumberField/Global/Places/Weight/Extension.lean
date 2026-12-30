/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Pullback
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Reduction

/-!
# Extension of global weights

For a field extension `L/K` with `L` a number field, `globalWeightPullback` extends
a global weight by multiplying each slope by the local degree (`globalWeightPullback_apply`).
It is injective (`globalWeightPullback_injective`) and agrees with integral pullback
(`globalWeightPullback_integralWeight`). For a tower with number fields at the top and
middle, `globalWeightPullback_globalWeightPullback` identifies successive extensions
with direct extension. For a number field, `globalWeightPullback_self` gives the identity.

## References

* R. E. Kottwitz, *B(G) for all local and global fields* (2014), (10.3), p. 48.
* `TauCeti.GlobalNumberFields.Place.degreeZeroPullback` for the integral construction.
-/

public section

open Filter.TendstoCofinite NumberField

namespace TauCeti.GlobalNumberFields

open Place

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [NumberField L]

/-- Extend global weights along a field extension with number field target. -/
noncomputable def globalWeightPullback : globalWeight K →+ globalWeight L :=
  AddMonoidHom.restrict (M' := (globalWeight K).toAddSubmonoid)
    (N' := (globalWeight L).toAddSubmonoid)
    (f := (weightedPullback ℚ (under K : Place L → Place K) (localDegree K)).toAddMonoidHom)
    fun x hx ↦ by
      simp only [SetLike.mem_coe, AddSubgroup.mem_toAddSubmonoid, mem_globalWeight,
        LinearMap.toAddMonoidHom_coe] at hx ⊢
      refine ⟨by rw [degree_weightedPullback, hx.1, mul_zero], fun w ↦ ?_⟩
      obtain ⟨n, hn, en⟩ := hx.2 (w.comap (algebraMap K L))
      refine ⟨(localDegree K (.inr w) : ℤ) * n, ?_, fun hw ↦ ?_⟩
      · rw [weightedPullback_apply, under_inr, hn]
        simp only [Int.cast_mul, Int.cast_natCast, mul_div_assoc]
      · by_cases h : (w.comap (algebraMap K L)).IsComplex
        · exact (en h).mul_left _
        · have hd := mult_mul_localDegree_inr K w
          rw [(InfinitePlace.not_isComplex_iff_isReal.mp h).mult_eq_one, one_mul,
            hw.mult_eq_two] at hd
          rw [hd, Nat.cast_ofNat]
          exact even_two.mul_right n

/-- At each place upstairs the slope scales by the local degree. -/
@[simp] theorem globalWeightPullback_apply (x : globalWeight K) (w : Place L) :
    (globalWeightPullback K L x).val w = (localDegree K w : ℚ) * x.val (under K w) := by
  exact weightedPullback_apply ℚ (under K : Place L → Place K) (localDegree K) x.val w

/-- Extension of global weights is injective. -/
theorem globalWeightPullback_injective : Function.Injective (globalWeightPullback K L) := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  unfold globalWeightPullback
  apply AddMonoidHom.restrict_injective
  exact weightedPullback_injective ℚ (under K : Place L → Place K) (localDegree K)
    (fun v ↦ by rw [mapDomain_localDegree]; exact Module.finrank_pos)

/-- Extension commutes with the inclusion of integral families of degree zero. -/
@[simp] theorem globalWeightPullback_integralWeight
    (x : (Finsupp.degree : (Place K →₀ ℤ) →+ ℤ).ker) :
    globalWeightPullback K L (integralWeight K x) =
      integralWeight L (degreeZeroPullback K L x) := by
  ext w
  simp

/-- In a tower of fields with number fields at the top and middle, extensions compose. -/
@[simp] theorem globalWeightPullback_globalWeightPullback
    (F : Type*) [Field F] [Algebra F K] [Algebra F L] [IsScalarTower F K L] [NumberField K]
    (x : globalWeight F) :
    globalWeightPullback K L (globalWeightPullback F K x) = globalWeightPullback F L x := by
  ext w
  simp only [globalWeightPullback_apply, under_under]
  rw [localDegree_tower F K w, Nat.cast_mul, mul_assoc, mul_left_comm]

/-- Extending a global weight over the same number field leaves it unchanged. -/
@[simp] theorem globalWeightPullback_self (x : globalWeight L) :
    globalWeightPullback L L x = x :=
  globalWeightPullback_injective L L (globalWeightPullback_globalWeightPullback L L L x)

end TauCeti.GlobalNumberFields
