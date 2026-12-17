/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# Rank twists at the determinant of an isotropic frame

In the mixed model of a pair, let `d` be the determinant of the action on a frame of rank
`r` in `V`, and `u` the determinant of an isometry of the other space `T` of rank `m`.
The induced frame determinant in `Hom(T, V)` is `d^m / u^r`. The factor `υ(u)⁻ʳ` in the
character of the pair cancels the contribution of `u` to the inverse of `υ |·|^{-s}` at
this determinant, since the norm of `u` is one. This leaves the rank twist
`ν_m(d) = ν(d / conj d) · υ(d)⁻ᵐ` times `|d|^{sm}`.

For `Hom(V, T)` the frame determinant is `(conj d)^m · u^r`. Conjugation inverts the
rank twist when it inverts `υ^m` at `d`, and preserves the norm factor. Taking `s = 1/2`
gives the scalars of the two zero-term transformation laws.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The rank twist times the norm factor at `d` is the product of the character factors
for the frame on the target side. The factor from the norm-one determinant `u` cancels. -/
theorem ofNormOneHom_mul_inv_pow_apply_mul_normPow_pow (υ : HeckeCharacter E)
    (ν : normOneAutomorphicCharacters E) (s : ℂ) (d : IdeleGroup (𝓞 E) E)
    (u : normOneIdeles (maximalRealSubfield E) E) (m r : ℕ) :
    (ofNormOneHom ν * υ⁻¹ ^ m) (QuotientGroup.mk d) * normPow E s d ^ m =
      ν.val (ideleDivConj d) * ((normOneAutomorphicRestriction υ).val u ^ r)⁻¹ *
        ((υ * normPow E (-s)) ((d : IdeleClassGroup (𝓞 E) E) ^ m *
          ((u.val : IdeleClassGroup (𝓞 E) E) ^ r)⁻¹))⁻¹ := by
  -- The relative norm of the second determinant is one, so its absolute norm is one.
  have hu : (υ * normPow E (-s)) (u.val : IdeleClassGroup (𝓞 E) E) =
      (normOneAutomorphicRestriction υ).val u := by
    rw [mul_apply, normOneAutomorphicRestriction_apply, mul_eq_left]
    refine normPow_apply_normOne (K := E) (-s) ⟨u.val, IdeleClassGroup.mk_mem_normOne_iff.mpr ?_⟩
    rw [← ideleNorm_ideleNormMap (K := maximalRealSubfield E) u.val,
      mem_normOneIdeles_iff.mp u.property, map_one]
  symm
  rw [map_mul, map_inv, map_pow, map_pow, hu, mul_inv_rev, inv_inv,
    ← mul_assoc, inv_mul_cancel_right]
  simp only [normPow_neg, mul_apply, inv_apply, pow_apply, ofNormOneHom_apply_mk, mul_pow,
    inv_pow, mul_inv, inv_inv, mul_assoc]

/-- On the source side the rank twist is inverted and the norm factor stays the same.
It suffices that conjugation invert `υ^m` at the single idele `d`. -/
theorem inv_ofNormOneHom_mul_inv_pow_apply_mul_normPow_pow (υ : HeckeCharacter E)
    (ν : normOneAutomorphicCharacters E) (s : ℂ) (d : IdeleGroup (𝓞 E) E)
    (u : normOneIdeles (maximalRealSubfield E) E) (m r : ℕ)
    (hυ : υ (QuotientGroup.mk (complexConj E • d)) ^ m = (υ d ^ m)⁻¹) :
    ((ofNormOneHom ν * υ⁻¹ ^ m) (QuotientGroup.mk d))⁻¹ * normPow E s d ^ m =
      (ν.val (ideleDivConj d))⁻¹ * (normOneAutomorphicRestriction υ).val u ^ r *
        ((υ * normPow E (-s)) (QuotientGroup.mk (complexConj E • d) ^ m *
          (u.val : IdeleClassGroup (𝓞 E) E) ^ r))⁻¹ := by
  have hn : normPow E s (QuotientGroup.mk (complexConj E • d)) = normPow E s d := by
    apply Units.ext
    rw [normPow_apply, normPow_apply, ideleClassNorm_mk, ideleClassNorm_mk, ideleNorm_smul]
  have h := ofNormOneHom_mul_inv_pow_apply_mul_normPow_pow υ ν s (complexConj E • d) u⁻¹ m r
  have hu : (((u⁻¹).val : IdeleClassGroup (𝓞 E) E) ^ r)⁻¹ =
      (u.val : IdeleClassGroup (𝓞 E) E) ^ r := by
    rw [Subgroup.coe_inv, QuotientGroup.mk_inv, inv_pow]
    exact inv_inv ((u.val : IdeleClassGroup (𝓞 E) E) ^ r)
  rw [hn, hu] at h
  simpa only [mul_apply, inv_apply, pow_apply, ofNormOneHom_apply_mk,
    IdeleGroup.ideleDivConj_complexConj_smul, map_inv,
    hυ, inv_pow, inv_inv, mul_inv] using h

end TauCeti.GlobalNumberFields.HeckeCharacter
