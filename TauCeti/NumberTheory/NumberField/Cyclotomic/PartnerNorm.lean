/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.InertCongruence
public import TauCeti.NumberTheory.Padics.FrobeniusNorm
import TauCeti.NumberTheory.NumberField.AutomorphismAction

/-!
# The inert-prime bound for conjugate partner coefficients

For an odd Frobenius exponent at an inert prime, the partner to an embedding `f` is
`f ∘ σ`, where `σ` sends the cyclotomic generator to its `−p ^ n`th power. The
`p ^ n`th power at `f` and the conjugated value at its partner agree modulo `p`.
The norm estimate also applies to coefficients with a rational denominator prime to `p`,
as used in resolutions of the identity.

The coefficient comparison is the inert case of `New.Parameters.norm_pow_sub_conj_partner_le`
in `New/Derivatives/FormalGroup/ThetaProducts.lean` of lsernau/grh-lean (commit `72fead1`).
-/

public section

open NumberField NumberField.IsCMField

namespace IsPrimitiveRoot

/-- At an inert prime and for an odd exponent index `n`, the conjugate partner value differs
from the `p ^ n`th power by an element of norm at most `1 / p` in any ultrametric normed
extension of `ℚ_[p]`. The coefficient `x` may have a rational denominator prime to `p`. -/
theorem norm_pow_sub_complexConj_of_inert {K E F : Type*}
    [Field K] [CharZero K] [IsCMField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [Algebra K E] [IsScalarTower ℚ K E]
    {m p : ℕ} [NeZero m] [IsCyclotomicExtension {m} K E] [Fact p.Prime]
    [NormedField F] [NormedAlgebra ℚ_[p] F]
    {ζ : E} (hζ : IsPrimitiveRoot ζ m) (hf : (Ideal.span {(p : 𝓞 K)}).inertiaDeg ℤ = 2)
    {n : ℕ} (hn : Odd n) (σ : E ≃ₐ[K] E) (hσ : σ ζ = (ζ ^ (p ^ n))⁻¹)
    (f : E →+* F) {x : E} {c : ℕ} {a : 𝓞 E} (ha : (c : E) * x = (a : E))
    (hc : p.Coprime c) :
    ‖f x ^ (p ^ n) - f (σ (complexConj E x))‖ ≤ (p : ℝ)⁻¹ := by
  let τ := σ.restrictScalars ℚ * (complexConj E).restrictScalars ℚ
  have hmap : RingOfIntegers.mapRingEquiv τ.toRingEquiv a = τ • a := by
    apply RingOfIntegers.coe_injective
    calc
      _ = τ (a : E) := RingOfIntegers.mapRingEquiv_apply _ _
      _ = _ := (algebraMap_smul_eq_apply τ a).symm
  have h := f.norm_pow_sub_apply_le_of_natCast_dvd τ.toRingEquiv ha hc
    (hmap ▸ hζ.natCast_dvd_pow_sub_smul_complexConj_of_inert hf hn σ hσ a)
  simpa only [τ, AlgEquiv.coe_toRingEquiv, AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply]
    using h

end IsPrimitiveRoot
