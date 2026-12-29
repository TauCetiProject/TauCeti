/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
import TauCeti.AlgebraicGeometry.WeilDivisor.Content
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# The sum of a degree-zero divisor as a point

A degree-zero divisor of `F(W)` has a divisor class, and `Divisor/Class.lean` identifies the
degree-zero classes with the points of `W`. Composing the two gives the sum map `σ`, which reads a
degree-zero divisor as a point, and the principal divisors are exactly those it sends to `O`.

That last statement is the principal-divisor characterisation: `Σ nᵢ (Pᵢ)` is the divisor of a
function exactly when `Σ nᵢ = 0` and `Σ [nᵢ] Pᵢ = O`. It is where the divisor calculus meets the
group law, and it is the existence criterion the divisor construction of the Weil pairing uses to
produce its functions.

## Main definitions

* `WeierstrassCurve.Affine.divisorSum`: **the sum of a degree-zero divisor**, as a point of `W`.
  It is `TauCeti.Divisor.degreeZeroClassHom` followed by the identification of the degree-zero
  classes with the points.

## Main results

* `WeierstrassCurve.Affine.divisorSum_pointPlace_sub_infinity`: `σ((P) - (O)) = P`, the computation
  rule that fixes `divisorSum` on the divisors it is read off from.
* `WeierstrassCurve.Affine.divisorSum_ofPoint_sub_ofPoint`: `σ((P) - (Q)) = P - Q`, read through
  the point--place dictionary.
* `WeierstrassCurve.Affine.divisorSum_eq_zero_iff`: **a degree-zero divisor is principal exactly
  when its sum is `O`.**
* `WeierstrassCurve.Affine.exists_principal_eq_sum_zsmul_iff`: a divisor `∑ nᵢ ((Pᵢ) - (O))` on
  rational points is principal exactly when `∑ nᵢ Pᵢ = O`.
* `WeierstrassCurve.Affine.exists_principal_eq_ofPoint_sub_ofPoint_iff`: `(P) - (Q)` is principal
  exactly when `P = Q`.
* `WeierstrassCurve.Affine.exists_principal_eq_ofPoint_sub_infinity_iff`: `(P) - (O)` is principal
  exactly when `P = O`.
* `WeierstrassCurve.Affine.exists_zsmul_eq_sum_zsmul_of_dvd`: if the divisor of a function is
  congruent to `∑ mᵢ ((Pᵢ) - (O))` modulo `n`, then `∑ mᵢ Pᵢ` is divisible by `n`.
* `WeierstrassCurve.Affine.exists_principal_eq_ofPoint_add_sub`: the divisor
  `(P + Q) - (P) - ((Q) - (O))` is principal; a function with this divisor is the reciprocal of
  Miller's addition function for `P` and `Q`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3.4 and III.3.5.
* [H. Stichtenoth, *Algebraic Function Fields and Codes*][stichtenoth2009], I.4.

## Provenance

The principality criterion was previously formalized in the AINTLIB `HasseWeil` project
(Chris Birkbeck), Apache-2.0, at commit `a302aeacd86053f9d5f991fbbf664e1cc1051d08`, as
`projIsPrincipal_of_degZero_of_sigma_eq_zero` and its torsion specialization
`weilFunction_exists`, both in
`projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/WeilFunction.lean`. Those are stated for the
projective divisors of a smooth plane curve and are derived from a linear-equivalence reduction
`D ∼ (σD) - (O)`; `divisorSum_eq_zero_iff` below is the function-field statement, obtained from
the degree-zero class group instead.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry IsDedekindDomain

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

section Dedekind

variable [IsDedekindDomain W.CoordinateRing] [DecidableEq F]

/-- **The sum of a degree-zero divisor**, as a point of `W`: the point whose class is the class of
the divisor. On `(P) - (O)` it is `P`, and it is additive, so on `Σ nᵢ (Pᵢ)` it is `Σ [nᵢ] Pᵢ`. -/
noncomputable def divisorSum :
    (Divisor.degree (k := F) (F := W.FunctionField)).ker →+ W.Point :=
  (W.pointEquivDegreeZeroDivisorClass.symm.toAddMonoidHom).comp
    (Divisor.degreeZeroClassHom W.isFunctionField)

/-- The defining formula for `divisorSum`: the degree-zero class map, read back as a point.

Not `@[simp]`: the characterisation `divisorSum_eq_zero_iff` below is the `simp` form, and
unfolding the composite first would keep it from firing. -/
theorem divisorSum_apply (D : (Divisor.degree (k := F) (F := W.FunctionField)).ker) :
    W.divisorSum D =
      W.pointEquivDegreeZeroDivisorClass.symm (Divisor.degreeZeroClassHom W.isFunctionField D) :=
  (rfl)

/-- **`σ((P) - (O)) = P`.** -/
@[simp]
theorem divisorSum_pointPlace_sub_infinity {x y : F} (h : W.Nonsingular x y) :
    W.divisorSum ⟨WeilDivisor.ofPoint
          (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h.left)) -
        WeilDivisor.ofPoint (Place.infinity W), by
      simpa only [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] using
        W.degreeClass_divisorClass_pointPlace_sub_infinity h.left⟩ = Point.some x y h := by
  rw [divisorSum_apply, AddEquiv.symm_apply_eq]
  exact Subtype.ext (by
    rw [Divisor.coe_degreeZeroClassHom_apply]
    exact (W.val_pointEquivDegreeZeroDivisorClass_some h).symm)

/-- **A degree-zero divisor is principal exactly when its sum is `O`** (Silverman III.3.5). -/
@[simp]
theorem divisorSum_eq_zero_iff {D : (Divisor.degree (k := F) (F := W.FunctionField)).ker} :
    W.divisorSum D = 0 ↔ ∃ z : W.FunctionFieldˣ,
      Divisor.principal W.isFunctionField z = (D : Divisor F W.FunctionField) := by
  rw [divisorSum_apply, AddEquiv.map_eq_zero_iff]
  exact Divisor.degreeZeroClassHom_eq_zero_iff W.isFunctionField

end Dedekind

section Dictionary

variable [W.IsElliptic]

/-- The divisor `(P) - (Q)` of two points has degree zero. -/
theorem ofPoint_sub_ofPoint_mem_ker_degree (P Q : W.Point) :
    WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).val -
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace Q).val ∈
      (Divisor.degree (k := F) (F := W.FunctionField)).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
    (W.pointEquivDegreeOnePlace P).property, (W.pointEquivDegreeOnePlace Q).property, sub_self]

variable [DecidableEq F]

/-- **`σ((P) - (Q)) = P - Q`**, for the places the point--place dictionary attaches to `P`
and `Q`. -/
@[simp]
theorem divisorSum_ofPoint_sub_ofPoint (P Q : W.Point) :
    W.divisorSum ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P Q⟩ = P - Q := by
  have hO (R : W.Point) : W.divisorSum ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree R 0⟩ = R := by
    rcases R with _ | ⟨x, y, h⟩
    · exact (congrArg _ (Subtype.ext (sub_self _))).trans (map_zero _)
    · convert W.divisorSum_pointPlace_sub_infinity h using 3
      rw [coe_pointEquivDegreeOnePlace_some, Point.zero_def, coe_pointEquivDegreeOnePlace_zero]
  have hsplit : (⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P Q⟩ :
      (Divisor.degree (k := F) (F := W.FunctionField)).ker) =
      ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P 0⟩ -
        ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree Q 0⟩ :=
    Subtype.ext (sub_sub_sub_cancel_right _ _ _).symm
  rw [hsplit, map_sub, hO, hO]

/-- **The principal-divisor criterion on rational points** (Silverman III.3.5): the divisor
`∑ nᵢ ((Pᵢ) - (O))` is the divisor of a function exactly when `∑ nᵢ Pᵢ = O`. -/
theorem exists_principal_eq_sum_zsmul_iff {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (P : ι → W.Point) :
    (∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      ∑ i ∈ s, n i • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (P i)).val -
        WeilDivisor.ofPoint (Place.infinity W))) ↔ ∑ i ∈ s, n i • P i = 0 := by
  rw [← coe_pointEquivDegreeOnePlace_zero]
  have h := W.divisorSum_eq_zero_iff
    (D := ∑ i ∈ s, n i • ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree (P i) .zero⟩)
  simp only [map_sum, map_zsmul, divisorSum_ofPoint_sub_ofPoint, ← Point.zero_def, sub_zero,
    AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul] at h
  exact h.symm

omit [DecidableEq F] in
/-- **Abel's criterion for two points** (Silverman III.3.5): the divisor `(P) - (Q)` is the
divisor of a function exactly when `P = Q`. -/
theorem exists_principal_eq_ofPoint_sub_ofPoint_iff (P Q : W.Point) :
    (∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).val -
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace Q).val) ↔ P = Q := by
  classical
  rw [← W.divisorSum_eq_zero_iff (D := ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree P Q⟩),
    divisorSum_ofPoint_sub_ofPoint, sub_eq_zero]

omit [DecidableEq F] in
/-- **Abel's criterion for a single point** (Silverman III.3.5): the divisor `(P) - (O)` is the
divisor of a function exactly when `P = O`. -/
theorem exists_principal_eq_ofPoint_sub_infinity_iff (P : W.Point) :
    (∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).val -
        WeilDivisor.ofPoint (Place.infinity W)) ↔ P = 0 := by
  simpa only [Point.zero_def, coe_pointEquivDegreeOnePlace_zero] using
    W.exists_principal_eq_ofPoint_sub_ofPoint_iff P 0

/-- **Congruences between divisors give divisibility in `W(F)`**: if every coefficient of the
divisor of a function `z` is congruent modulo `n` to the coefficient of `∑ mᵢ ((Pᵢ) - (O))`, then
`∑ mᵢ Pᵢ` is `n` times a point of `W(F)`. -/
theorem exists_zsmul_eq_sum_zsmul_of_dvd {ι : Type*} (s : Finset ι) (m : ι → ℤ) (P : ι → W.Point)
    {n : ℤ} {z : W.FunctionFieldˣ}
    (h : ∀ Q : Place F W.FunctionField, n ∣ Q.ord (z : W.FunctionField) -
      (∑ i ∈ s, m i • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (P i)).val -
        WeilDivisor.ofPoint (Place.infinity W))).coeff Q) :
    ∃ R : W.Point, n • R = ∑ i ∈ s, m i • P i := by
  rw [← coe_pointEquivDegreeOnePlace_zero] at h
  set G : (Divisor.degree (k := F) (F := W.FunctionField)).ker :=
    ∑ i ∈ s, m i • ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree (P i) .zero⟩ with hG
  have hGsum : W.divisorSum G = ∑ i ∈ s, m i • P i := by
    simp only [hG, map_sum, map_zsmul, divisorSum_ofPoint_sub_ofPoint, ← Point.zero_def, sub_zero]
  have hGcoe : (G : Divisor F W.FunctionField) = ∑ i ∈ s, m i •
      (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (P i)).val -
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace .zero).val) := by
    simp only [hG, AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul]
  rw [← hGcoe] at h
  rw [← hGsum]
  -- `n` divides the content of `G - div z`, so `G - div z = n • E` for a divisor `E`
  obtain ⟨E, hE⟩ : ∃ E : Divisor F W.FunctionField,
      n • E = G - Divisor.principal W.isFunctionField z := by
    obtain ⟨k, hk⟩ : n ∣ WeilDivisor.content
        (G - Divisor.principal W.isFunctionField z : Divisor F W.FunctionField) :=
      WeilDivisor.dvd_content_iff.2 fun Q ↦ by
        rw [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_sub, Divisor.coeff_principal,
          dvd_sub_comm]
        exact h Q
    exact ⟨k • WeilDivisor.primPart _, by rw [smul_smul, ← hk, WeilDivisor.content_smul_primPart]⟩
  have hdeg : n * Divisor.degree E = 0 := by
    rw [← smul_eq_mul, ← map_zsmul, hE, map_sub, AddMonoidHom.mem_ker.1 G.property,
      Divisor.degree_principal, sub_zero]
  have hz : W.divisorSum ⟨Divisor.principal W.isFunctionField z,
      AddMonoidHom.mem_ker.2 (Divisor.degree_principal _ z)⟩ = 0 :=
    W.divisorSum_eq_zero_iff.2 ⟨z, rfl⟩
  rcases mul_eq_zero.1 hdeg with rfl | hdeg
  · refine ⟨0, (smul_zero _).trans (hz.symm.trans (congrArg _ (Subtype.ext ?_)))⟩
    exact (sub_eq_zero.1 (by rw [← hE, zero_smul])).symm
  · refine ⟨W.divisorSum ⟨E, AddMonoidHom.mem_ker.2 hdeg⟩, ?_⟩
    rw [← map_zsmul, ← sub_zero (W.divisorSum G), ← hz, ← map_sub]
    exact congrArg _ (Subtype.ext (by rw [AddSubgroup.coe_zsmul, hE, AddSubgroup.coe_sub]))

/-- **`(P + Q) - (P) - ((Q) - (O))` is the divisor of a function**, its sum being
`(P + Q) - P - Q = O` (Silverman III.3.5). Such a function is the reciprocal `v / ℓ` of Miller's
addition function `ℓ / v`, for `ℓ` the line through `P` and `Q` (the tangent line if `P = Q`) and
`v` the vertical line through `P + Q`. -/
theorem exists_principal_eq_ofPoint_add_sub (P Q : W.Point) :
    ∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace (P + Q)).val -
        WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace P).val -
        (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace Q).val -
          WeilDivisor.ofPoint (Place.infinity W)) := by
  rw [← coe_pointEquivDegreeOnePlace_zero]
  exact W.divisorSum_eq_zero_iff (D := ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree (P + Q) P⟩ -
    ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree Q .zero⟩) |>.1
    (by rw [map_sub, divisorSum_ofPoint_sub_ofPoint, divisorSum_ofPoint_sub_ofPoint,
      ← Point.zero_def, sub_zero, add_sub_cancel_left, sub_self])

end Dictionary

end WeierstrassCurve.Affine

end
