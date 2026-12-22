/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.CoefficientRing

/-!
# Specializations that factor through the fraction field

The coefficient ring `R = ℤ[v, v⁻¹, (vⁿ - 1)⁻¹ : n > 0]` of the localized Serre presentation
specializes at every generic parameter `q` of a field `K`
(`TauCeti.SerreCoefficientRing.specialize`): `q` need only be nonzero and not a root of unity. This
file shows that the specialization extends to the fraction field `ℚ(v)` of `R` exactly when `q` is
transcendental over `ℤ`. In particular it never does in positive characteristic, nor at an algebraic
number. So `R → 𝔽_p(t)`, `v ↦ t`, for a prime `p`, and `R → ℚ`, `v ↦ 2`, are specializations of
`R` which do not come from a map of fields `ℚ(v) → K`: statements about the Serre presentation at
such `q` need the ring `R` and do not follow from statements over `ℚ(v)` by base change.

That `t` and `2` are generic parameters is `TauCeti.isGenericQuantumParameter_ratFunc_X` and
`TauCeti.isGenericQuantumParameter_two`; that there are no such maps of fields is
`TauCeti.isEmpty_ringHom_ratFunc_zmod` and `TauCeti.not_exists_ratFunc_ringHom_apply_X_eq_two`.

## Main results

* `TauCeti.SerreCoefficientRing.exists_comp_algebraMap_eq_specialize_iff`: the specialization at `q`
  extends to the fraction field exactly when `q` is transcendental over `ℤ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33 (the parameter `v` transcendental or not a root of unity).
-/

public section

namespace TauCeti.SerreCoefficientRing

/-- **The specialization at `q` extends to the fraction field of the coefficient ring exactly when
`q` is transcendental over `ℤ`.** -/
theorem exists_comp_algebraMap_eq_specialize_iff (F : Type*) [Field F]
    [Algebra SerreCoefficientRing F] [IsFractionRing SerreCoefficientRing F]
    {K : Type*} [Field K] {q : K} (hq : IsGenericQuantumParameter q) :
    (∃ g : F →+* K, g.comp (algebraMap SerreCoefficientRing F) = (specialize hq).toRingHom) ↔
      Transcendental ℤ q := by
  rw [← specialize_injective_iff hq]
  constructor
  · rintro ⟨g, hg⟩
    have h := g.injective.comp (IsFractionRing.injective SerreCoefficientRing F)
    rw [← RingHom.coe_comp, hg] at h
    exact h
  · intro h
    exact ⟨IsFractionRing.lift (A := SerreCoefficientRing) (g := (specialize hq).toRingHom) h,
      RingHom.ext fun x => IsFractionRing.lift_algebraMap (g := (specialize hq).toRingHom) h x⟩

end TauCeti.SerreCoefficientRing
