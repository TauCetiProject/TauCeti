/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic

/-!
# Twisting the surface intersection pairing by a Cartier curve

Twisting the second argument of the intersection pairing by a Cartier curve adds its degree
against the first argument. The formula uses only the exact sequence of the curve and the
additivity of degree on it. It applies without factoriality of the ambient scheme.

The Cartier-twist formula follows [QPainleve](https://github.com/q-painleve-lean/QPainleve)
(Apache-2.0), `QPainleve/AlgebraicGeometry/Chow/SurfaceIntersection.lean`.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Chow

open LineBundleClass

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] {I : X.IdealSheafData} [IsIntegral I.subscheme]
  (hI : I.IsEffectiveCartier) (hdim : topologicalKrullDim I.subscheme ≤ 1)

local notation "c[" h "]" => LineBundleClass.mk
  (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf h)

include hdim

private theorem classIntersectionNumber_mul_inv_mk_toInvertibleSheaf (a b : LineBundleClass X) :
    classIntersectionNumber k X a (b * c[hI]⁻¹) =
      classIntersectionNumber k X a b + LineBundleClass.intersectionNumber k I.subschemeι a := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_subsingleton _).mpr hdim
  have hd : topologicalKrullDim I.subscheme < (2 : ℕ) := hdim.trans_lt (by decide)
  have h₁ := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hd b⁻¹
  have h₂ := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hd (a⁻¹ * b⁻¹)
  have hdeg := intersectionNumber_mul_of_isIntegral k I.subschemeι a⁻¹ b⁻¹
  rw [intersectionNumber_inv_of_isIntegral k I.subschemeι a] at hdeg
  simp only [LineBundleClass.intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub] at hdeg ⊢
  simp only [classIntersectionNumber_eq, mul_inv_rev, inv_inv,
    mul_comm c[hI] b⁻¹, ← mul_assoc]
  linarith

/-- Twisting the second argument by `𝒪_X(nD)` adds `n` times the degree of the first
argument on the integral Cartier curve `D`. -/
theorem classIntersectionNumber_mul_zpow_inv_mk_toInvertibleSheaf
    (a b : LineBundleClass X) (n : ℤ) :
    classIntersectionNumber k X a (b * (c[hI]⁻¹) ^ n) =
      classIntersectionNumber k X a b +
        n * LineBundleClass.intersectionNumber k I.subschemeι a := by
  have hstep (i : ℤ) :
      classIntersectionNumber k X a (b * (c[hI]⁻¹) ^ (i + 1)) =
        classIntersectionNumber k X a (b * (c[hI]⁻¹) ^ i) +
          LineBundleClass.intersectionNumber k I.subschemeι a := by
    rw [zpow_add_one, ← mul_assoc, classIntersectionNumber_mul_inv_mk_toInvertibleSheaf k hI hdim]
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [hstep, ih]
    ring
  | pred i ih =>
    have h := hstep (-i - 1)
    rw [sub_add_cancel, ih] at h
    linarith

end TauCeti.AlgebraicGeometry.Chow
