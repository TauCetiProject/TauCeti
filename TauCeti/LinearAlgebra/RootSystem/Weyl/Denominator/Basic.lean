/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TauCeti.LinearAlgebra.RootSystem.Positive
import Mathlib.Algebra.Regular.Pow
import TauCeti.Algebra.MonoidAlgebra.Eigenvector
import TauCeti.LinearAlgebra.RootSystem.Basic

/-!
# The Weyl denominator

The **Weyl denominator** of a base of a root pairing is the element `Δ = ∏_{α > 0} (1 - e^{-α})`
of the integral group algebra `ℤ[M]` of the weight space. It is one of the two universal elements
that the Weyl character formula compares, the other being the Weyl numerator
`TauCeti.weylNumerator`; the formula is the identity `ch L(λ) · Δ = N(λ)` in `ℤ[M]`.

This normalization is the one all of whose exponents lie in the weight lattice `M`. The symmetric
form `∏_{α>0} (e^{α/2} - e^{-α/2})` is `e^{ρ}` times this one and needs the half-roots `α/2`,
which need not belong to `M` — nothing in the hypotheses below makes a root divisible by two.

Only the positive roots of the base enter, so the denominator asks for far less than the numerator
does: neither the crystallographic nor the reduced hypothesis, nor an invertible `2`, only what
`TauCeti.posRootsFinset` needs. That is why it lives in this file rather than beside the numerator,
whose Weyl-group combinatorics is a much later dependency.

## Main definitions

* `TauCeti.weylDenominator`: `Δ = ∏_{α > 0} (1 - e^{-α})`, an element of `ℤ[M]`.

## Main results

* `TauCeti.weylDenominator_eq_sum_powerset`: expanding the product, `Δ` is the signed sum
  `∑_{T ⊆ Φ⁺} (-1)^{|T|} e^{-∑_{α ∈ T} α}` over the subsets of the positive roots; hence
* `TauCeti.coeff_weylDenominator_eq_zero`: `Δ` is supported on the negatives of the sums of sets of
  positive roots, which is the statement that it lives in the negative cone, and
  `TauCeti.neg_mem_posRootCone_of_coeff_weylDenominator_ne_zero`, that statement read against
  `TauCeti.posRootCone`; and
* `TauCeti.coeff_weylDenominator_zero`: the constant term of `Δ` is `1`, the empty set being the
  only set of positive roots summing to `0`.
* `RootPairing.isRegular_one_sub_single_neg_root`: each factor `1 - e^{-α}` is regular, because a
  root has infinite additive order; hence
* `TauCeti.isRegular_weylDenominator`: `Δ` is a regular element of `ℤ[M]`. So a character identity
  `f · Δ = g · Δ` can be cancelled to `f = g`.
* `RootPairing.Hom.mapDomain_weylDenominator`: the weight map of a morphism of finite root pairings
  in characteristic zero sending simple roots to simple roots carries `Δ` to `Δ`.

## References

For a semisimple Lie algebra the Weyl denominator lives on `Module.Dual K H`, for the root system
of a Cartan subalgebra `H`. As with `TauCeti.weylVector`, the combinatorics lives at the level of
an abstract root pairing, so the Lie-algebra version is a specialization rather than a rebuild.

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Ch. VI, §24.
* J.-P. Serre, *Complex Semisimple Lie Algebras*, Ch. VII.
-/

public section

namespace RootPairing

/-- **A root factor `1 - e^{-α}` is regular** in `ℤ[M]`, in characteristic zero: `-α` has infinite
additive order, so `e^{-α} - 1` is regular, and `1 - e^{-α}` is its negative. -/
theorem isRegular_one_sub_single_neg_root {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [CharZero R] (P : RootPairing ι R M N) (i : ι) :
    IsRegular (1 - AddMonoidAlgebra.single (-P.root i) 1 : AddMonoidAlgebra ℤ M) := by
  have h := (isUnit_one.neg.isRegular).mul (TauCeti.isRegular_single_sub_one_of_not_isOfFinAddOrder
    (R := ℤ) (isOfFinAddOrder_neg_iff.not.mpr (P.not_isOfFinAddOrder_root i)))
  rwa [neg_one_mul, neg_sub] at h

end RootPairing

namespace TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : _root_.RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)

/-- **The Weyl denominator** `Δ = ∏_{α > 0} (1 - e^{-α})` of a base, an element of the integral
group algebra of the weight space.

This is the normalization all of whose exponents lie in the weight lattice; the symmetric form
`∏_{α>0} (e^{α/2} - e^{-α/2})` is `e^{ρ}` times this one and needs the half-roots `α/2`, which
need not lie in `M`. -/
noncomputable def weylDenominator : AddMonoidAlgebra ℤ M :=
  ∏ i ∈ posRootsFinset P b, (1 - AddMonoidAlgebra.single (-P.root i) 1)

/-- `Δ` is the product of `1 - e^{-α}` over the positive roots, by definition. -/
lemma weylDenominator_def : weylDenominator P b =
    ∏ i ∈ posRootsFinset P b, (1 - AddMonoidAlgebra.single (-P.root i) 1) := by
  rw [weylDenominator]

/-- **The Weyl denominator, expanded.** Multiplying out `∏_{α>0} (1 - e^{-α})` indexes the terms by
the subsets `T` of the positive roots, the term of `T` being `(-1)^{|T|} e^{-∑_{α ∈ T} α}`.

Every exponent occurring is therefore minus a sum of positive roots, which is the statement that
`Δ` lives in the negative cone; `TauCeti.coeff_weylDenominator_eq_zero` reads that off. -/
theorem weylDenominator_eq_sum_powerset :
    weylDenominator P b =
      ∑ T ∈ (posRootsFinset P b).powerset,
        AddMonoidAlgebra.single (-∑ i ∈ T, P.root i) ((-1) ^ T.card) := by
  classical
  rw [weylDenominator_def, Finset.prod_sub]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hpow : (-1 : AddMonoidAlgebra ℤ M) ^ T.card
      = AddMonoidAlgebra.single 0 ((-1) ^ T.card) := by
    rw [AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_neg, AddMonoidAlgebra.single_pow,
      smul_zero]
  simp [hpow, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single]

/-- **The Weyl denominator is supported on the negative cone**: a coefficient of `Δ` at a weight
that is not minus the sum of a set of positive roots vanishes. -/
theorem coeff_weylDenominator_eq_zero {x : M}
    (hx : ∀ T ⊆ posRootsFinset P b, x ≠ -∑ i ∈ T, P.root i) :
    (weylDenominator P b).coeff x = 0 := by
  simp only [weylDenominator_eq_sum_powerset, AddMonoidAlgebra.coeff_sum, sum_apply,
    AddMonoidAlgebra.coeff_single]
  exact Finset.sum_eq_zero fun T hT ↦ Finsupp.single_apply_eq_zero.mpr fun h ↦
    absurd h (hx T (Finset.mem_powerset.mp hT))

/-- **The constant term of the Weyl denominator is `1`.** Expanding `∏_{α>0}(1 - e^{-α})` indexes
the terms by the sets of positive roots, and the empty set is the only one whose sum vanishes. -/
@[simp]
theorem coeff_weylDenominator_zero : (weylDenominator P b).coeff 0 = 1 := by
  classical
  simp only [weylDenominator_eq_sum_powerset, AddMonoidAlgebra.coeff_sum, sum_apply,
    AddMonoidAlgebra.coeff_single]
  refine (Finset.sum_eq_single_of_mem (∅ : Finset ι) (Finset.empty_mem_powerset _) ?_).trans ?_
  · intro T hT hTne
    have hsum : ∑ i ∈ T, P.root i ≠ 0 :=
      (sum_root_eq_zero_iff_of_subset P b (Finset.mem_powerset.mp hT)).not.mpr hTne
    exact Finsupp.single_eq_of_ne (Ne.symm (neg_ne_zero.mpr hsum))
  · simp

/-- **The Weyl denominator is supported on the negative of the positive root cone**: a weight
carrying a nonzero coefficient of `Δ` is minus a nonnegative integer combination of the simple
roots. This is `TauCeti.coeff_weylDenominator_eq_zero` read against `TauCeti.posRootCone`, in the
form the weight-cone arguments of the highest weight theory consume. -/
theorem neg_mem_posRootCone_of_coeff_weylDenominator_ne_zero {x : M}
    (hx : (weylDenominator P b).coeff x ≠ 0) : -x ∈ posRootCone P b := by
  by_contra hcone
  refine hx (coeff_weylDenominator_eq_zero P b fun T hT hxT ↦ hcone ?_)
  rw [hxT, neg_neg]
  exact sum_root_mem_posRootCone_of_subset P b hT

/-- **The Weyl denominator is regular**: multiplication by `Δ = ∏_{α>0} (1 - e^{-α})` is
injective on `ℤ[M]`, each factor being regular because a root has infinite additive order. -/
theorem isRegular_weylDenominator : IsRegular (weylDenominator P b) := by
  rw [weylDenominator_def]
  exact IsRegular.prod fun i _ ↦ P.isRegular_one_sub_single_neg_root i

end TauCeti

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι ι₂ R M N M₂ N₂ : Type*} [Finite ι] [Finite ι₂] [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} {b : P.Base} {b' : Q.Base}

/-- **A morphism of root pairings carries the Weyl denominator to the Weyl denominator**, if it
sends simple roots to simple roots and both root pairings are finite, over a commutative ring of
characteristic zero. -/
theorem Hom.mapDomain_weylDenominator (f : P.Hom Q)
    (hb : ∀ i ∈ b.support, f.indexEquiv i ∈ b'.support) :
    mapDomain f.weightMap (weylDenominator P b) = weylDenominator Q b' := by
  rw [← LinearMap.toAddMonoidHom_coe, ← mapDomainRingHom_apply ℤ f.weightMap.toAddMonoidHom,
    weylDenominator_def, weylDenominator_def, map_prod]
  refine Finset.prod_equiv f.indexEquiv (fun i ↦ ?_) fun i _ ↦ ?_
  · simp only [mem_posRootsFinset, mem_posRoots, f.isPos_indexEquiv_iff hb]
  · rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, LinearMap.toAddMonoidHom_coe,
      map_neg, f.root_weightMap_apply]

end RootPairing
