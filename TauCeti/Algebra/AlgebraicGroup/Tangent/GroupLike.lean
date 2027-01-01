/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Invariant vector fields on group-like elements

A group-like element `g` of a commutative bialgebra `H` is a morphism `G → 𝔸¹` from the
corresponding affine monoid to the multiplicative monoid of the affine line; it lands in `𝔾ₘ`
when `g` is a unit, in particular when `H` is a Hopf algebra. The left-invariant derivation `D`
attached to a tangent vector `d` at the identity differentiates `g` into a multiple of itself:

```text
D g = d(g) • g,     Dⁿ g = d(g)ⁿ • g.
```

The scalar `d(g)` is the differential of this morphism at the identity. Consequently some iterate
of `D` kills `g` exactly when this scalar is nilpotent. For the determinant of `GLₙ`, `d(det)` is
the trace of the tangent matrix.

## Main results

* `TauCeti.Bialgebra.leftInvariantDerivation_apply_of_isGroupLikeElem`: `D g = d(g) • g`.
* `TauCeti.Bialgebra.iterate_leftInvariantDerivation_apply_of_isGroupLikeElem`:
  `Dⁿ g = d(g)ⁿ • g`.
* `TauCeti.Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_iff_of_isGroupLikeElem`: an
  iterate of `D` kills `g` exactly when `d(g)` is nilpotent.
* `Derivation.apply_pow_of_isGroupLikeElem`: `d(g ^ n) = n • d(g)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

open TensorProduct LinearMap

namespace TauCeti.Bialgebra

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.Bialgebra R H]

/-- **An invariant vector field multiplies a group-like element by its differential at the
identity**: `D g = d(g) • g`. -/
theorem leftInvariantDerivation_apply_of_isGroupLikeElem
    (d : Derivation R H (CounitAlgebra R H R)) {g : H} (hg : IsGroupLikeElem R g) :
    leftInvariantDerivation d g = CounitAlgebra.algEquivSelf R H R (d g) • g := by
  rw [leftInvariantDerivation_apply, hg.comul_eq_tmul_self, tensorComponent_tmul,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe]

/-- Iterating an invariant vector field on a group-like element multiplies it by the
corresponding power of its differential at the identity: `Dⁿ g = d(g)ⁿ • g`. -/
theorem iterate_leftInvariantDerivation_apply_of_isGroupLikeElem
    (d : Derivation R H (CounitAlgebra R H R)) {g : H} (hg : IsGroupLikeElem R g) (n : ℕ) :
    (leftInvariantDerivation d)^[n] g = CounitAlgebra.algEquivSelf R H R (d g) ^ n • g := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul,
      leftInvariantDerivation_apply_of_isGroupLikeElem d hg, smul_smul, pow_succ]

/-- Some iterate of the invariant vector field kills a group-like element exactly when the
differential of that element at the identity is nilpotent. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_iff_of_isGroupLikeElem
    (d : Derivation R H (CounitAlgebra R H R)) {g : H} (hg : IsGroupLikeElem R g) :
    (∃ n, (leftInvariantDerivation d)^[n] g = 0) ↔
      IsNilpotent (CounitAlgebra.algEquivSelf R H R (d g)) := by
  refine exists_congr fun n ↦ ?_
  rw [iterate_leftInvariantDerivation_apply_of_isGroupLikeElem d hg]
  refine ⟨fun hn ↦ ?_, fun hn ↦ by rw [hn, zero_smul]⟩
  -- The counit of `g` is `1`, so the counit of `c • g` is `c`.
  simpa [hg.counit_eq_one] using congrArg (Coalgebra.counit (R := R)) hn

end TauCeti.Bialgebra

namespace Derivation

open TauCeti

/-- **The differential of a power of a character** at the identity: `d(g ^ n) = n • d(g)` for a
group-like element `g`, whose counit is `1`. -/
theorem apply_pow_of_isGroupLikeElem {R H B : Type*} [CommSemiring R] [CommSemiring H]
    [Bialgebra R H] [CommSemiring B] [Algebra R B]
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) {g : H} (hg : IsGroupLikeElem R g)
    (n : ℕ) : d (g ^ n) = n • d g := by
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  rw [d.leibniz_pow, map_nsmul, Bialgebra.CounitAlgebra.algEquivSelf_smul,
    Bialgebra.counit_pow, hg.counit_eq_one, one_pow, map_one, one_mul, map_nsmul]

end Derivation
