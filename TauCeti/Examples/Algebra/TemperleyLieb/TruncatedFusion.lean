/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.TruncatedFusion
public import TauCeti.QuantumGroups.QuantumInteger.LucasSequence
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.FinTwo

/-!
# Examples of truncated fusion rules

The truncated fusion rules of the root-of-unity quotient of the Temperley–Lieb category at two
values of the loop parameter, over every commutative ring.

* At `δ = 1`, where `[3] = 0`, the Jones–Wenzl objects of the quotient are `X_0` and `X_1`, and
  `X_1 ⊗ X_1 ≅ X_0`.
* At a root `δ` of `δ ^ 2 = δ + 1`, for example the golden ratio, where `[5] = 0`, they are
  `X_0, …, X_3`, and `X_2 ⊗ X_2 ≅ X_0 ⊞ X_2`.

Over a field these objects represent the isomorphism classes of simple objects, and every object of
the quotient is a finite biproduct of them.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti.TLCat.TruncatedFusionExamples

universe u

variable {R : Type u} [CommRing R]

/-- At `δ = 1` the quotient has the fusion rule `X_1 ⊗ X_1 ≅ X_0`. -/
theorem nonempty_tensor_iso_loop_one :
    Nonempty (quotientJonesWenzl (isUnit_qInt_one_left (R := R)) 1 ⊗
      quotientJonesWenzl (isUnit_qInt_one_left (R := R)) 1 ≅
        quotientJonesWenzl (isUnit_qInt_one_left (R := R)) 0) := by
  have e := nonempty_quotientJonesWenzl_last_tensor_iso (n := 1) (isUnit_qInt_one_left (R := R))
    (by simp [qInt_add_two, qInt_one]) 1
  rwa [show Fin.last 1 = 1 by decide, show Fin.rev (1 : Fin (1 + 1)) = 0 by decide] at e

/-- If `δ ^ 2 = δ + 1`, for example if `δ` is the golden ratio, the quotient has the fusion rule
`X_2 ⊗ X_2 ≅ X_0 ⊞ X_2`. -/
theorem nonempty_tensor_iso_golden {δ : R} (hδ : δ ^ 2 = δ + 1) :
    Nonempty (quotientJonesWenzl (isUnit_qInt_of_sq_eq_add_one hδ) 2 ⊗
      quotientJonesWenzl (isUnit_qInt_of_sq_eq_add_one hδ) 2 ≅
        quotientJonesWenzl (isUnit_qInt_of_sq_eq_add_one hδ) 0 ⊞
          quotientJonesWenzl (isUnit_qInt_of_sq_eq_add_one hδ) 2) := by
  obtain ⟨e⟩ := nonempty_quotientJonesWenzl_tensor_iso_biproduct (isUnit_qInt_of_sq_eq_add_one hδ)
    (qInt_five_of_sq_eq_add_one hδ) 2 2
  -- The number of summands is the closed numeral `min (min 2 2) (4 - 1 - max 2 2) + 1`, which
  -- evaluates to `2`. The equalities of indices `2 - 2 + 2 * k`, for `k = 0, 1`, with `0` and `2`
  -- are proved by `decide`.
  let X := quotientJonesWenzl (isUnit_qInt_of_sq_eq_add_one hδ)
  exact ⟨e ≪≫ biproductFinTwoIso _ ≪≫
    biprod.mapIso (eqToIso (congrArg X (by decide))) (eqToIso (congrArg X (by decide)))⟩

end TauCeti.TLCat.TruncatedFusionExamples
