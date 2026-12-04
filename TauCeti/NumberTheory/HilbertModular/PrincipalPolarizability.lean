/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
public import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Principal polarizability of Hilbert modular components

Using `NarrowClassGroup.mk` and the trace dual `FractionalIdeal.dualEquiv` of the unit ideal,
`IsPrincipallyPolarizable` singles out the narrow class of the inverse different.
This condition depends only on the narrow class and is invariant under multiplication by an
ideal of trivial narrow class, in particular a totally positive principal ideal. For the
moduli interpretation, see Assaf et al., §2.2.

## References

* E. Assaf, A. Babei, B. Breen, E. Costa, J. Duque-Rosero, A. Horawa, J. Kieffer, A. Kulkarni,
  G. Molnar, S. Schiavone, J. Voight, *A database of basic numerical invariants of Hilbert
  modular surfaces*, Contemp. Math. 796 (2024), 285–312, [arXiv:2301.10302v2], §2.2.

[arXiv:2301.10302v2]: https://arxiv.org/abs/2301.10302v2
-/

public section

open NumberField FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti.HilbertModular

variable {K : Type*} [Field K] [NumberField K]

/-- An invertible fractional ideal `b` labels a principally polarizable component if its
`NarrowClassGroup.mk` class is that of the inverse different, the trace dual of the unit ideal. -/
def IsPrincipallyPolarizable (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Prop :=
  NarrowClassGroup.mk b = NarrowClassGroup.mk (dualEquiv ℤ ℚ 1)

/-- The narrow-class criterion for `IsPrincipallyPolarizable`: the class of `b` must be the class
of the inverse different. This is not a simp lemma because `NarrowClassGroup.mk_eq_mk_iff`
would then expand the predicate into an existential over the narrow principal subgroup. -/
theorem isPrincipallyPolarizable_iff (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsPrincipallyPolarizable b ↔
      NarrowClassGroup.mk b = NarrowClassGroup.mk (dualEquiv ℤ ℚ 1) :=
  Iff.rfl

/-- Ideals in the same narrow class satisfy `IsPrincipallyPolarizable` simultaneously. -/
theorem isPrincipallyPolarizable_congr {b c : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : NarrowClassGroup.mk b = NarrowClassGroup.mk c) :
    IsPrincipallyPolarizable b ↔ IsPrincipallyPolarizable c := by
  simp only [isPrincipallyPolarizable_iff, h]

/-- Multiplication by an ideal of trivial narrow class preserves `IsPrincipallyPolarizable`. -/
theorem isPrincipallyPolarizable_mul_iff_of_mk_eq_one
    (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {c : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hc : NarrowClassGroup.mk c = 1) :
    IsPrincipallyPolarizable (b * c) ↔ IsPrincipallyPolarizable b :=
  isPrincipallyPolarizable_congr (by rw [map_mul, hc, mul_one])

/-- Multiplication by the principal fractional ideal of `x` preserves
`IsPrincipallyPolarizable` if `NarrowClassGroup.mkPrincipal x` is trivial. -/
theorem isPrincipallyPolarizable_mul_iff_of_mkPrincipal_eq_one
    (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : Kˣ} (hx : NarrowClassGroup.mkPrincipal x = 1) :
    IsPrincipallyPolarizable (b * toPrincipalIdeal (𝓞 K) K x) ↔ IsPrincipallyPolarizable b :=
  isPrincipallyPolarizable_mul_iff_of_mk_eq_one b (NarrowClassGroup.mkPrincipal_apply x ▸ hx)

/-- Multiplication by the principal fractional ideal of a totally positive `x` preserves
`IsPrincipallyPolarizable`. -/
theorem isPrincipallyPolarizable_mul_iff_of_isTotallyPositive
    (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : Kˣ} (hx : IsTotallyPositive (x : K)) :
    IsPrincipallyPolarizable (b * toPrincipalIdeal (𝓞 K) K x) ↔
      IsPrincipallyPolarizable b :=
  isPrincipallyPolarizable_mul_iff_of_mkPrincipal_eq_one b
    (NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive hx)

end TauCeti.HilbertModular
