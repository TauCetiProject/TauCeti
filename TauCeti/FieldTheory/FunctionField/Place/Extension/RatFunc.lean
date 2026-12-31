/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Polynomials in `x` at the places of an extension of `k(x)`

Let `F` be a finite extension of the rational function field `k(x)`. At a place `P` of `F` lying
over the finite place of `k(x)` given by an irreducible polynomial `q`, the order of a
polynomial in `x` is the ramification index of `P` over `k(x)` times the multiplicity of `q` in the
polynomial.

The places of `F` at which `x` is regular are those not above the place at infinity of `k(x)`.
These are also the places at which every element of a `k[x]`-algebra `A` integral over `k[x]`
is regular, for any `A` mapping to `F` compatibly: the finite chart of such an affine model is
the complement of the places above infinity.

## Main results

* `TauCeti.Place.ord_algebraMap_eq_of_restrict_eq`: the order of a polynomial in `x` at a
  place over the finite place `q`.
* `TauCeti.Place.ord_algebraMap_pos_of_restrict_eq`: a nonzero such polynomial has positive order
  when it is divisible by `q`.
* `TauCeti.Place.algebraMap_X_mem_integers_iff`: `x` is regular at a place exactly when the place
  does not lie above infinity.
* `TauCeti.Place.algebraMap_mem_integers_of_X_notMem`: at a pole of `x`, every rational function
  regular at infinity is regular.
* `TauCeti.Place.forall_algebraMap_mem_integers_iff_restrict_ne_infty`: every element of a
  `k[x]`-algebra integral over `k[x]` is regular at a place exactly when the place does not lie
  above infinity.
-/

public section

open Polynomial

namespace TauCeti

namespace Place

variable {k F : Type*} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] [Algebra.IsIntegral (RatFunc k) F]

/-- At a place over a finite place `q` of `k(x)`, a polynomial in `x` has order `e` times
its multiplicity at `q`, where `e` is the ramification index over `k(x)`. -/
theorem ord_algebraMap_eq_of_restrict_eq {q : k[X]} (hq : Irreducible q) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = adicOfIrreducible hq) {p : k[X]} :
    P.ord (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) =
      ramificationIdx (RatFunc k) P * multiplicity q p := by
  rw [ord_algebraMap_restrict k (RatFunc k) P, hP, ord_adicOfIrreducible_algebraMap _]

/-- A nonzero polynomial in `x` divisible by `q` has positive order at a place over the finite
place `q` of `k(x)`. -/
theorem ord_algebraMap_pos_of_restrict_eq {q : k[X]} (hq : Irreducible q) {P : Place k F}
    (hP : P.restrict k (RatFunc k) = adicOfIrreducible hq) {p : k[X]} (hp : p ≠ 0)
    (hdvd : q ∣ p) : 0 < P.ord (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) := by
  rw [ord_algebraMap_eq_of_restrict_eq hq hP]
  exact mul_pos (by exact_mod_cast ramificationIdx_pos (RatFunc k) P)
    (by exact_mod_cast (multiplicity_pos_of_dvd hdvd (.of_not_isUnit hq.not_isUnit hp)))

/-- **`x` is regular exactly at the places not above infinity**: the image of `x` in a finite
extension of `k(x)` lies in the valuation ring of a place exactly when the place does not lie
above the place at infinity of `k(x)`. -/
theorem algebraMap_X_mem_integers_iff (P : Place k F) :
    algebraMap (RatFunc k) F RatFunc.X ∈ P.integers ↔ P.restrict k (RatFunc k) ≠ infty k := by
  rw [ne_eq, ← X_notMem_integers_iff_eq_infty, not_not, mem_integers_restrict_iff]

omit [Algebra.IsIntegral (RatFunc k) F] in
/-- **Rational functions regular at infinity are regular at the poles of `x`**: at a place where
`x` has a pole, the valuation of `k(x)` it induces is greater than one on `x`, so its valuation
ring is that of the place at infinity of `k(x)`. No finiteness of `F / k(x)` is needed. -/
theorem algebraMap_mem_integers_of_X_notMem {P : Place k F}
    (hP : algebraMap (RatFunc k) F RatFunc.X ∉ P.integers) (c : (infty k).integers) :
    algebraMap (RatFunc k) F c ∈ P.integers := by
  let w := P.valuation.comap (algebraMap (RatFunc k) F)
  have : w.IsTrivialOn k := ⟨fun a ha ↦ by
    rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
    exact P.isTrivialOn.eq_one a ha⟩
  have hw : w.valuationSubring = (infty k).integers :=
    valuationSubring_eq_integers_infty_of_one_lt_valuation_X
      (not_le.mp fun h ↦ hP (P.mem_integers_iff.mpr h))
  have hc : (c : RatFunc k) ∈ w.valuationSubring := by
    rw [hw]
    exact c.property
  exact P.mem_integers_iff.mpr hc

/-- **The finite chart of a model integral over `k[x]`**: if `A` is a `k[x]`-algebra integral over
`k[x]` mapping compatibly to a finite extension `F` of `k(x)`, every element of `A` is regular at a
place of `F` exactly when the place does not lie above the place at infinity of `k(x)`. -/
theorem forall_algebraMap_mem_integers_iff_restrict_ne_infty {A : Type*} [CommRing A]
    [Algebra k[X] A] [Algebra A F] [Algebra k[X] F] [IsScalarTower k[X] A F]
    [IsScalarTower k[X] (RatFunc k) F] [Algebra.IsIntegral k[X] A] (P : Place k F) :
    (∀ a : A, algebraMap A F a ∈ P.integers) ↔ P.restrict k (RatFunc k) ≠ infty k := by
  rw [ne_eq, ← exists_algebraMap_notMem_integers_iff_eq_infty]
  simp only [not_exists, not_not, mem_integers_restrict_iff, ← IsScalarTower.algebraMap_apply]
  -- Regularity on `A` restricts to `k[x]`, and extends from `k[x]` to its integral extension `A`.
  refine ⟨fun h q ↦ ?_, fun h a ↦ ?_⟩
  · rw [IsScalarTower.algebraMap_apply k[X] A]
    exact h _
  · exact P.mem_integers_of_isIntegral h
      ((Algebra.IsIntegral.isIntegral (R := k[X]) a).map (IsScalarTower.toAlgHom k[X] A F))

end Place

end TauCeti
