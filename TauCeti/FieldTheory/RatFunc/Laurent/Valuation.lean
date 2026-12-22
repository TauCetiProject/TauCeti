/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.FieldTheory.RatFunc.Laurent.Regular
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.RingTheory.Valuation.ValuationSubring.ResidueFieldMap

/-!
# The valuation at infinity on a fraction field of integral Laurent polynomials

Every fraction field `K` of `ℤ[T;T⁻¹]` has a valuation with formally real residue field for which
the Laurent polynomials with value at most `1` are those with no positive exponents. It is the
valuation at infinity of `ℚ(T)`, whose residue field is `ℚ`. This is the valuation used for
canonical bases of quantum groups, whose integral forms are defined over an arbitrary field `K`.

## Main results

* `Valuation.isFormallyReal_residueField_comap`: the residue field of the restriction of a valuation
  to a smaller field is formally real if the residue field is.
* `TauCeti.exists_valuation_laurentPolynomial_le_one_iff`: the valuation on `K`.
-/

public section

open LaurentPolynomial

/-- The residue field of the restriction of a valuation along a homomorphism of fields is formally
real if the residue field of the valuation is. -/
theorem Valuation.isFormallyReal_residueField_comap {K L Γ₀ : Type*} [Field K] [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) (φ : K →+* L)
    [IsFormallyReal (IsLocalRing.ResidueField v.valuationSubring)] :
    IsFormallyReal (IsLocalRing.ResidueField (v.comap φ).valuationSubring) :=
  .of_injective (v.valuationSubring.residueFieldMapComap φ) (RingHom.injective _)

namespace TauCeti

/-- The valuation at infinity of `k(T)`, for a formally real field `k`, restricted to a fraction
field of `ℤ[T;T⁻¹]`. -/
private theorem exists_valuation_laurentPolynomial_le_one_iff_of_field (k K : Type*) [Field k]
    [CharZero k] [IsFormallyReal k] [Field K] [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K] :
    ∃ w : Valuation K (WithZero (Multiplicative ℤ)),
      IsFormallyReal (IsLocalRing.ResidueField w.valuationSubring) ∧
        ∀ p : ℤ[T;T⁻¹], w (algebraMap _ K p) ≤ 1 ↔ ∀ n, 0 < n → p.coeff n = 0 := by
  let c : ℤ[T;T⁻¹] →+* k[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom k)
  have hc (p : ℤ[T;T⁻¹]) (n : ℤ) : (c p).coeff n = p.coeff n := by simp [c]
  let g : ℤ[T;T⁻¹] →+* RatFunc k := (laurentToRatFunc k).toRingHom.comp c
  have hg : Function.Injective g := (laurentToRatFunc_injective k).comp
    (AddMonoidAlgebra.mapRingHom_injective Int.cast_injective)
  let P := Place.infty k
  have : IsFormallyReal (IsLocalRing.ResidueField P.valuation.valuationSubring) := by
    rw [← P.integers_def]
    exact .of_injective (Place.inftyResidueFieldEquiv k).symm
      (Place.inftyResidueFieldEquiv k).symm.injective
  refine ⟨P.valuation.comap (IsFractionRing.lift hg),
    P.valuation.isFormallyReal_residueField_comap _, fun p ↦ ?_⟩
  rw [Valuation.comap_apply, IsFractionRing.lift_algebraMap, ← P.mem_integers_iff]
  refine laurentToRatFunc_mem_integers_infty_iff.trans (forall₂_congr fun n _ ↦ ?_)
  rw [hc, Int.cast_eq_zero]

/-- **The valuation at infinity.** A fraction field of `ℤ[T;T⁻¹]` has a valuation with formally real
residue field such that the Laurent polynomials of value at most `1` are those with no positive
exponents. -/
theorem exists_valuation_laurentPolynomial_le_one_iff (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]
    [IsFractionRing ℤ[T;T⁻¹] K] : ∃ w : Valuation K (WithZero (Multiplicative ℤ)),
      IsFormallyReal (IsLocalRing.ResidueField w.valuationSubring) ∧
        ∀ p : ℤ[T;T⁻¹], w (algebraMap _ K p) ≤ 1 ↔ ∀ n, 0 < n → p.coeff n = 0 :=
  exists_valuation_laurentPolynomial_le_one_iff_of_field ℚ K

end TauCeti
