/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter

/-!
# Positive real parts in a diagonalizable group

On complex points of a diagonalizable group, taking the positive part of the polar
decomposition amounts to applying the norm to every character value. This gives a group
homomorphism and agrees with the exponential of the logarithmic real part.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over
  function fields*, arXiv:2311.15300, §6.
-/

public section

open WithConv

namespace TauCeti.DiagonalizableGroup

variable {X : Type*} [Group X]

/-- The positive real part of a complex point of a diagonalizable group. Every character
takes the absolute value of its original value, regarded as a positive complex scalar. -/
noncomputable def positiveRealPart :
    WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ) →* WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ) where
  toFun t := toConv <| point <|
    (normCpowCharacter ℂ 1).toMonoidHom.comp (charOfPoint t.ofConv)
  map_one' := pointsMulEquiv.injective (by ext x; simp [charOfPoint_point])
  map_mul' t u := pointsMulEquiv.injective (by ext x; simp [charOfPoint_point])

/-- A character takes the absolute value of its original value at the positive real part. -/
@[simp]
theorem positiveRealPart_apply_single_one
    (t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)) (x : X) :
    (positiveRealPart t).ofConv (MonoidAlgebra.single x 1) =
      (‖t.ofConv (MonoidAlgebra.single x 1)‖ : ℝ) := by
  simp [positiveRealPart, coe_normCpowCharacter_apply]

/-- Taking the positive real part commutes with the point map induced by a character group
homomorphism. -/
-- Apply this before `BialgHom.mapDomain_apply` rewrites the argument.
@[simp↓]
theorem positiveRealPart_mapDomain {Y : Type*} [Group Y] (φ : Y →* X)
    (t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)) :
    positiveRealPart (BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom ℂ φ) t) =
      BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom ℂ φ) (positiveRealPart t) := by
  apply (pointsMulEquiv (R := ℂ) (A := ℂ)).injective
  ext y
  simp only [pointsMulEquiv_apply, charOfPoint_apply_coe, positiveRealPart_apply_single_one,
    BialgHom.mapDomain_apply_apply, MonoidAlgebra.mapDomainBialgHom_single]

/-- The positive real part is the identity exactly when every character value has norm one. -/
theorem positiveRealPart_eq_one_iff (t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)) :
    positiveRealPart t = 1 ↔ ∀ x, ‖t.ofConv (MonoidAlgebra.single x 1)‖ = 1 := by
  have h (x : X) :
      (1 : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)).ofConv (MonoidAlgebra.single x 1) = 1 := by
    rw [← charOfPoint_apply_coe, charOfPoint_convOne, one_apply, Units.val_one]
  constructor
  · intro ht x
    exact Complex.ofReal_injective (by rw [← positiveRealPart_apply_single_one, ht, h,
      Complex.ofReal_one])
  · intro ht
    apply (pointsMulEquiv (R := ℂ) (A := ℂ)).injective
    ext x
    rw [pointsMulEquiv_apply, pointsMulEquiv_apply, charOfPoint_apply_coe,
      charOfPoint_apply_coe, positiveRealPart_apply_single_one, ht, h, Complex.ofReal_one]

/-- In logarithmic coordinates of any positive base other than one, exponentiating
the real part recovers the positive real part of the point. -/
theorem charOfPoint_positiveRealPart_eq_realPoint {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1)
    (t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)) :
    charOfPoint (positiveRealPart t).ofConv =
      realPoint q (realPart (.id ℂ) q (charOfPoint t.ofConv)) := by
  ext x
  rw [charOfPoint_apply_coe, positiveRealPart_apply_single_one, coe_realPoint_apply hq₀]
  exact congrArg Complex.ofReal (by
    simpa only [RingHom.id_apply, charOfPoint_apply_coe] using
      norm_apply_eq_rpow_realPart (.id ℂ) hq₀ hq₁ (charOfPoint t.ofConv) x)

end TauCeti.DiagonalizableGroup
